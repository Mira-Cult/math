import StockProvability.InternalInstantiation


/-! Substitute arbitrary-model numeral codes into a fixed source
syntax tree while preserving the literal raw checker encoding.
The interpretation leaves set variables unchanged and shifts only
numerical variables under number binders. -/
namespace StockProvability.FormulaTemplate
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Finite.Checker Aperture.PRA.Finite.Printer
open Aperture.Graded.PrimitiveDescent
open Z3Source (NumTm Tm Fm SortTy)
open StockProvability.Numerals StockProvability.CanonicalInstantiation
open Exec (eqvHit eqvMiss small large ltLit leOrLt)
variable {M : Type} [Ops M] [Model M]

inductive Atom (M : Type) where
  | value : M → Atom M
  | var : Nat → Atom M

def atomCode : Atom M → M
  | .value n => quote n
  | .var i => pairN Z (lit i)

def raiseAtom : Atom M → Atom M
  | .value n => .value n
  | .var i => .var (i+1)

def substituteAtom (k : Nat) (n : M) : Atom M → Atom M
  | .value m => .value m
  | .var i => if i=k then .value n else if k<i then .var (i-1) else .var i

def up (env : Nat → Atom M) : Nat → Atom M
  | 0 => .var 0
  | i+1 => raiseAtom (env i)

def sub (k : Nat) (n : M) (env : Nat → Atom M) : Nat→Atom M :=
  fun i => substituteAtom k n (env i)

omit [Ops M] [Model M] in
theorem upSub (k : Nat) (n : M) (env : Nat→Atom M) : up (sub k n env)=sub (k+1) n (up env) := by
  funext i
  cases i with
  | zero => simp [up,sub,substituteAtom]
  | succ i =>
    cases e : env i with
    | value m => simp [up,sub,substituteAtom,raiseAtom,e]
    | var j =>
      simp only [up,sub,e,raiseAtom,substituteAtom]
      by_cases h : j=k
      · subst j; simp
      · have ne : j+1≠k+1 := by omega
        rw [ite_eq_right h,ite_eq_right ne]
        by_cases h' : k<j
        · rw [ite_eq_left h',ite_eq_left (by omega : k+1<j+1)]
          change Atom.var (j-1+1) = Atom.var (j+1-1)
          congr 1; omega
        · rw [ite_eq_right h',ite_eq_right (by omega : ¬k+1<j+1)]

theorem atomSub (k : Nat) (n : M) (a : Atom M) :
    nSub (lit k) (quote n) (atomCode a)=atomCode (substituteAtom k n a) := by
  cases a with
  | value m => exact quoteSub _ _ _
  | var i =>
    simp only [atomCode,substituteAtom,subVar]
    by_cases h : i=k
    · rw [ite_eq_left h,eqvHit _ _ (congrArg lit h)]
    · rw [ite_eq_right h,eqvMiss _ _ (fun eq => h (Exec.litEq.mp eq))]
      by_cases e : k<i
      · rw [ite_eq_left e,small (ltLit e)]
        have hi : i=i-1+1 := by omega
        change pairN Z (P (lit i : M)) = pairN Z (lit (i-1))
        have e0 : P (lit i : M) = lit (i-1) := by
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
          rw [lit,predS]
          rfl
        rw [e0]
      · rw [ite_eq_right e,large (leLiteral (Nat.le_of_not_gt e))]

def numCode (env : Nat→Atom M) : NumTm → M
  | .var i => atomCode (env i)
  | .zero => pairN O Z
  | .succ a => pairN (lit 2) (numCode env a)
  | .add a b => pairN (lit 3) (pairN (numCode env a) (numCode env b))
  | .mul a b => pairN (lit 4) (pairN (numCode env a) (numCode env b))

def termCode (env : Nat→Atom M) : Tm → M
  | .num a => pairN Z (numCode env a)
  | .setVar s i => pairN (lit (s.level+1)) (lit i)

def binderEnv (s : SortTy) (env : Nat→Atom M) :=
  if s=.nat then up env else env

def formCode (env : Nat→Atom M) : Fm → M
  | .bot => Z
  | .eq s x y => pairN O (pairN (lit s.level) (pairN (termCode env x) (termCode env y)))
  | .mem s x y => pairN (lit 2) (pairN (lit s.level) (pairN (termCode env x) (termCode env y)))
  | .neg a => pairN (lit 3) (formCode env a)
  | .imp a b => bin 4 (formCode env a) (formCode env b)
  | .and a b => bin 5 (formCode env a) (formCode env b)
  | .or a b => bin 6 (formCode env a) (formCode env b)
  | .all s a => bin 7 (lit s.level) (formCode (binderEnv s env) a)
  | .ex s a => bin 8 (lit s.level) (formCode (binderEnv s env) a)

theorem numSub (k : Nat) (n : M) (env : Nat→Atom M) (x : NumTm) :
    nSub (lit k) (quote n) (numCode env x)=numCode (sub k n env) x := by
  induction x with
  | var i => exact atomSub _ _ _
  | zero => rw [numCode,numCode,subZeroN]
  | succ x ih => rw [numCode,numCode,subSucc,ih]
  | add x y ih jh =>
    rw [numCode,numCode,subOp (ltLit (show 2<3 by decide)),ih,jh]
  | mul x y ih jh =>
    rw [numCode,numCode,subOp (ltLit (show 2<4 by decide)),ih,jh]

theorem termSubNum (k : Nat) (n : M) (env : Nat→Atom M) (t : Tm) :
    termSub Z (lit k) (pairN Z (quote n)) (termCode env t)=termCode (sub k n env) t := by
  cases t with
  | num x =>
    simp only [termCode,termSub,fstPair,sndPair,condZ,numSub]
  | setVar s i =>
    simp only [termCode,termSub,fstPair,sndPair]
    have h : (lit (s.level+1):M) ≠ Z := by rw [lit]; exact Equations.nz _
    rw [condNZ h,eqvMiss _ _ (Ne.symm h)]

theorem formSub (k : Nat) (n : M) (env : Nat→Atom M) (f : Fm) :
    substM Z (lit k) (pairN Z (quote n)) (formCode env f)=formCode (sub k n env) f := by
  induction f generalizing k env with
  | bot =>
    change substM Z (lit k) (pairN Z (quote n)) Z=Z
    rw [←zeroPair,subFalseM]
  | eq s x y =>
    rw [formCode,formCode,subAtomM (t:=O) (ltLit (show 1<3 by decide)) (Equations.nz _),termSubNum,termSubNum]
  | mem s x y =>
    rw [formCode,formCode,subAtomM (t:=lit 2) (ltLit (show 2<3 by decide)) (rootPositive (show 1≤2 by decide)),termSubNum,termSubNum]
  | neg x ih => rw [formCode,formCode,subNegM,ih]
  | imp x y ih jh =>
    unfold formCode bin
    rw [subPairM (ltLit (show 3<4 by decide)) (ltLit (show 4<7 by decide)),ih,jh]
  | and x y ih jh =>
    unfold formCode bin
    rw [subPairM (ltLit (show 3<5 by decide)) (ltLit (show 5<7 by decide)),ih,jh]
  | or x y ih jh =>
    unfold formCode bin
    rw [subPairM (ltLit (show 3<6 by decide)) (ltLit (show 6<7 by decide)),ih,jh]
  | all s x ih =>
    unfold formCode bin
    rw [subQuantM (leR _),termLiftQuote]
    by_cases h : s=.nat
    · subst s
      simp only [binderEnv,ite_true,SortTy.level]
      rw [show (lit 0:M)=Z from rfl,underM,eqvHit _ _ rfl,←show (lit (k+1):M)=S (lit k) from rfl,ih,upSub]
    · have ne : (lit s.level:M) ≠ Z := by
        intro e
        apply h
        exact SortTy.level_injective (Exec.litEq.mp (e.trans (show (Z:M)=lit 0 from rfl)))
      simp only [binderEnv,ite_eq_right h]
      rw [underM,eqvMiss _ _ (Ne.symm ne),ih]
  | ex s x ih =>
    unfold formCode bin
    rw [subQuantM (leLiteral (show 7≤8 by decide)),termLiftQuote]
    by_cases h : s=.nat
    · subst s
      simp only [binderEnv,ite_true,SortTy.level]
      rw [show (lit 0:M)=Z from rfl,underM,eqvHit _ _ rfl,←show (lit (k+1):M)=S (lit k) from rfl,ih,upSub]
    · have ne : (lit s.level:M) ≠ Z := by
        intro e
        apply h
        exact SortTy.level_injective (Exec.litEq.mp (e.trans (show (Z:M)=lit 0 from rfl)))
      simp only [binderEnv,ite_eq_right h]
      rw [underM,eqvMiss _ _ (Ne.symm ne),ih]

omit [Ops M] [Model M] in
theorem idUp : up (Atom.var : Nat→Atom M)=Atom.var := by
  funext i
  cases i <;> rfl

theorem numIdentity (n : NumTm) : numCode (Atom.var : Nat→Atom M) n=lit (Walk.num n) := by
  induction n <;> simp only [numCode,atomCode,Walk.num,litPair, *] <;> rfl

theorem termIdentity (t : Tm) : termCode (Atom.var : Nat→Atom M) t=lit (Walk.term t) := by
  cases t <;> simp only [termCode,Walk.term,numIdentity,litPair] <;> rfl

omit [Ops M] [Model M] in
theorem binderId (s : SortTy) : binderEnv s (Atom.var : Nat→Atom M)=Atom.var := by
  unfold binderEnv
  rw [idUp,ite_self]

theorem formIdentity (f : Fm) : formCode (Atom.var : Nat→Atom M) f=lit (Walk.form f) := by
  induction f <;> simp only [formCode,Walk.form,termIdentity,litPair,bin,binderId, *] <;> try rfl
  exact zeroPair.symm

#print axioms numSub
#print axioms formSub
#print axioms formIdentity
end StockProvability.FormulaTemplate

