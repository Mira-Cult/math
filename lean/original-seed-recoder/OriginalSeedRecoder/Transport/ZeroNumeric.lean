import OriginalSeedRecoder.Transport.ZeroCalc
import OriginalSeedRecoder.Arithmetic.PRARows

/-! Arithmetic syntax in a mixed number/name context, checked by one
bottom-up PR traversal. The zero context has no free number slots. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code BoolCode
open Exec (eqv eqvHit eqvMiss litInjective)
variable {M : Type} [Ops M] [Model M]

def mathTag (t : M) := t = tagAt 6 Z ∨ t = tagAt 7 Z ∨ t = tagAt 8 Z
def literal (x : M) := x = number (data x)
def mathTagCode (t : M) := either (test t (tagAt 6 Z))
  (either (test t (tagAt 7 Z)) (test t (tagAt 8 Z)))
def atomicCode (x d : M) := either (test x (number (data x)))
  (both (test x (variableN (data x))) (test (Rows.slot (data x) d) O))
def branchCode (x l r : M) := both (mathTagCode (head x))
  (both (test x (machine.smart (head x) (lo x) (hi x))) (both l r))
def numericJoin (u : M) := either (atomicCode (F (F u)) (G (F u)))
    (branchCode (F (F u)) (F (G u)) (G (G u)))

theorem numJoinE (u : M) :
    at1 (numericJoin (.proj 0 : PR 1)) u = numericJoin u := by
  change Tracks u (numericJoin u) (numericJoin _)
  unfold numericJoin atomicCode branchCode mathTagCode either both BoolCode.test tagAt
    number variableN data Rows.slot Exec.getAt Printer.smart Printer.evalLit O
  quote_model

def numericTR : Recursor :=
  { base := .zero, leftEnv := second, rightEnv := second,
    join := numericJoin (.proj 0 : PR 1) }
def Numeric (d x : M) := numericTR.go x d = O

theorem notNumZ (d : M) : ¬Numeric d Z := by
  rw [Numeric,Recursor.leaf]
  change ¬ at1 .zero (pairN Z d) = O
  unfold at1;rw [Equations.zero];exact Ne.symm (Equations.nz _)

theorem numTree (t x y d : M) :
    Numeric d (tree t x y) ↔
    literal (tree t x y) ∨
    (tree t x y = variableN (G t) ∧ Rows.slot (G t) d = O) ∨
    mathTag t ∧ tree t x y = machine.smart t x y ∧ Numeric d x ∧ Numeric d y := by
  rw [Numeric,Recursor.fork]
  change at1 (numericJoin (.proj 0 : PR 1))
    (pairN (pairN (tree t x y) d)
      (pairN (numericTR.go x (G (pairN (tree t x y) d)))
        (numericTR.go y (G (pairN (tree t x y) d))))) = O ↔ _
  rw [numJoinE]
  simp only [numericJoin,atomicCode,branchCode,mathTagCode,literal,data,tagTree,loTree,hiTree,
    fstPair,sndPair,either_iff,both_iff,test_iff,Numeric,mathTag]
  exact or_assoc

theorem numLit (d x : M) : Numeric d (number x) :=
  (numTree _ _ _ _).mpr (.inl (show literal (number x) by rw [literal,dataNumber]))

theorem numVar {d i : M} (e : Rows.slot i d = O) : Numeric d (variableN i) := by
  rw [variableN,numTree,sndPair]
  exact .inr (.inl ⟨rfl,e⟩)

theorem litNum (x : M) : literal (number x) := by rw [literal,dataNumber]

theorem litPos {x : M} (h : literal x) : x ≠ Z := by
  rw [h];exact treeNZ _ _ _

theorem litNeVar (i : M) : ¬literal (variableN i) := by
  intro e
  have q := congrArg (fun z => F (head z)) e
  simp only [variableN,number,tagTree,fstPair] at q
  exact Equations.nz _ q.symm

theorem mathNZ {t : M} (n : mathTag t) : F t ≠ Z := by
  rcases n with rfl|rfl|rfl <;> exact tagGreater (by decide) _

theorem mathAdvance {t : M} (n : mathTag t) (i : M) : advance t i = i := by
  rcases n with rfl|rfl|rfl <;> exact advanceAt (by decide) _ _

theorem nonLitMath {t : M} (h : mathTag t) (x y : M) : ¬literal (tree t x y) := by
  intro e
  have q := congrArg (fun z => F (head z)) e
  rcases h with rfl|rfl|rfl <;>
    simp only [number,tagAt,tagTree,fstPair] at q
  · exact (by decide : 6 ≠ 2) (litInjective 6 2 q)
  · exact (by decide : 7 ≠ 2) (litInjective 7 2 q)
  · exact (by decide : 8 ≠ 2) (litInjective 8 2 q)

theorem smartLit {t x y : M} (h : mathTag t) (a : literal x) (b : literal y) :
    literal (machine.smart t x y) := by
  rw [a,b]
  rcases h with rfl|rfl|rfl
  · change literal (sum _ _);rw [sumNN];exact litNum _
  · change literal (times _ _);rw [timesNN];exact litNum _
  · change literal (op 8 _ _)
    rw [opLiterals,tagAt,evalMachine,ite_eq_right (by decide : 8 ≠ 6),
      ite_eq_right (by decide : 8 ≠ 7),ite_eq_left (rfl : 8=8),condS]
    exact litNum _

theorem numSmart {t x y d : M} (h : mathTag t) (a : Numeric d x) (b : Numeric d y) :
    Numeric d (machine.smart t x y) := by
  have j (q : machine.smart t x y = tree t x y) : Numeric d (machine.smart t x y) := by
    rw [q,numTree];exact .inr (.inr ⟨h,q.symm,a,b⟩)
  by_cases e : literal x
  · by_cases f : literal y
    · rw [smartLit h e f];exact numLit _ _
    · apply j;unfold literal at *
      simp only [Printer.smart,eqvHit _ _ e,eqvMiss _ _ f]
  · apply j;unfold literal at e
    simp only [Printer.smart,eqvMiss _ _ e]

theorem Numeric.closed {x : M} (h : Numeric Z x) : literal x := by
  suffices aux : ∀ x (_ : M), Numeric Z x → literal x from aux x Z h
  apply byNodes (fun x _ => Numeric Z x → literal x)
    (by unfold Numeric literal number data;cert_matrix) (fun _ e => e) (fun _ e => e)
    (by cert_matrix) (by cert_matrix)
  · intro _ z; exact False.elim (notNumZ _ z)
  · intro t l r _ il ir e
    rcases (numTree _ _ _ _).mp e with f|⟨_,f⟩|⟨n,v,a,b⟩
    · exact f
    · rw [Rows.slotNil] at f;exact False.elim (Equations.nz _ f.symm)
    · rw [v];exact smartLit n (il a) (ir b)

theorem Numeric.normal {d x : M} (h : Numeric d x) : machine.normal x := by
  revert h;revert d x
  intro d x
  refine byNodes (fun x d => Numeric d x → machine.normal x)
    (by unfold Numeric Printer.normal Printer.shift Printer.act;cert_matrix)
    (fun _ e => e) (fun _ e => e) (by cert_matrix) (by cert_matrix) ?_ ?_ x d
  · intro _ _;exact machine.shiftZ _ _
  · intro t l r d il ir e
    rcases (numTree _ _ _ _).mp e with f|⟨f,_⟩|⟨n,v,a,b⟩
    · rw [f];exact machine.normalNum _
    · rw [f];exact machine.normalVar _
    · rw [Printer.normal,Printer.shiftNode _ (mathNZ n),mathAdvance n]
      rw [show machine.shift l Z Z = l from il a,show machine.shift r Z Z = r from ir b]
      exact v.symm

#print axioms Numeric.closed
end Aperture.PRA.Finite.Expr
