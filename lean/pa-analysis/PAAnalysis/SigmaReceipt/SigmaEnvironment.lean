import ArithmeticCoding.BoundedReceiptGuard
import PALogic.NumericCheck.PATermPR
import PALogic.NumericCheck.PAVarsPR
import PAAnalysis.SigmaReceipt.SigmaWitness

/-! A finite PR guard for exact pointwise update of the original
PALogic packed numeral environment. No finite environment length is
assumed in advance and padded zeroes are harmless. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open Aperture.Code Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code.BoundedReceiptGuard
abbrev G := BoundedReceiptGuard
abbrev E := PR 1

def F (p : E) : E := one first p
def T (p : E) : E := one second p
def C (n : Nat) : E := constant n
def I : E := .proj 0
def P (a b : E) : E := Aperture.Code.pair a b
def addE (a b : E) : E := Aperture.Code.add a b
def incE (a : E) : E := inc a
def up (a : E) : E := one a second

def len (e : E) : E := one wordLengthPR e
def get (i e : E) : E := two wordGetDPR i e

def both : List G → G
  | [] => .yes
  | g::gs => .both g (both gs)

def either : List G → G
  | [] => .no
  | g::gs => .either g (either gs)

@[simp] theorem runF (p : E) (n : Nat) : unary (F p) n=(decode (unary p n)).1 := by
  unfold F unary;rw [runOne]; exact runFirst _
@[simp] theorem runT (p : E) (n : Nat) : unary (T p) n=(decode (unary p n)).2 := by
  unfold T unary;rw [runOne]; exact runSecond _
@[simp] theorem runC (k n : Nat) : unary (C k) n=k := runConstant _ _
@[simp] theorem runI (n : Nat) : unary I n=n := rfl
@[simp] theorem runP (a b : E) (n : Nat) : unary (P a b) n=encode (unary a n) (unary b n) := runPair _ _ _
@[simp] theorem runAddE (a b : E) (n : Nat) : unary (addE a b) n=unary a n+unary b n := runAdd _ _ _
@[simp] theorem runIncE (a : E) (n : Nat) : unary (incE a) n=unary a n+1 := runInc _ _
@[simp] theorem runUp (a : E) (i n : Nat) : unary (up a) (encode i n)=unary a n := by
  unfold up unary;rw [runOne];change unary a (unary second (encode i n)) = _;rw [runSecond,decoded];rfl
@[simp] theorem runLen (e : E) (n : Nat) : unary (len e) n=(unpack (unary e n)).length := by
  unfold len unary;rw [runOne];change unary wordLengthPR (unary e n)=_;rw [←pack_unpack (unary e n),wordLengthExact];rfl
@[simp] theorem runGet (i e : E) (n : Nat) : unary (get i e) n=termEnv (unpack (unary e n)) (unary i n) := by
  unfold get unary;rw [runTwo];change test wordGetDPR (unary i n) (unary e n)=_;rw [←pack_unpack (unary e n),wordGetDExact];rfl

def envCheck (x v e f : E) : G :=
  .all (incE (addE x (addE (len e) (len f))))
    (.equal (get (F I) (up f))
      (eqIf (F I) (up x) (up v) (get (F I) (up e))))

theorem envCheckExact (S : Nat→Prop) (owner x v e f : E) (n : Nat) :
    (envCheck x v e f).holds S owner n ↔
      termEnv (unpack (unary f n)) = (termEnv (unpack (unary e n))).update (unary x n) (unary v n) := by
  let a := unary x n
  let b := unary v n
  let w := unpack (unary e n)
  let u := unpack (unary f n)
  have eq (i : Nat) : unary (eqIf (F I) (up x) (up v) (get (F I) (up e))) (encode i n)=
      if i=a then b else termEnv w i := by
    unfold unary;rw [runEq]
    change (if unary (F I) (encode i n)=unary (up x) (encode i n) then unary (up v) (encode i n) else unary (get (F I) (up e)) (encode i n))=_
    simp only [runF,runI,decoded,runUp,runGet,a,b,w]
  simp only [envCheck,holds,runIncE,runAddE,runLen,runGet,runF,runI,decoded,runUp,eq]
  change (∀ i<a+(w.length+u.length)+1,termEnv u i=if i=a then b else termEnv w i) ↔ termEnv u=(termEnv w).update a b
  constructor
  · intro h
    funext i
    by_cases hi : i<a+(w.length+u.length)+1
    · exact h i hi
    · have ha : i≠a := by omega
      have hw : w.length≤i := by omega
      have hu : u.length≤i := by omega
      simp [termEnv,Env.update,ha,List.getElem?_eq_none hw,List.getElem?_eq_none hu]
  · intro h i _
    exact congrFun h i

/-- Every finite packed environment admits a finite packed update,
including updates beyond its original length. -/
def setAt : Word→Nat→Nat→Word
  | [],0,v => [v]
  | _::w,0,v => v::w
  | [],i+1,v => 0::setAt [] i v
  | a::w,i+1,v => a::setAt w i v

theorem setAtExact (w : Word) (i v : Nat) : termEnv (setAt w i v)=(termEnv w).update i v := by
  induction i generalizing w with
  | zero =>
    funext j
    cases w <;> cases j <;> simp [setAt,termEnv,Env.update]
  | succ i ih =>
    funext j
    cases w with
    | nil =>
      cases j with
      | zero => rfl
      | succ j => simpa [setAt,termEnv,Env.update] using congrFun (ih []) j
    | cons a w =>
      cases j with
      | zero => rfl
      | succ j => simpa [setAt,termEnv,Env.update] using congrFun (ih w) j

#print axioms envCheckExact
#print axioms setAtExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
