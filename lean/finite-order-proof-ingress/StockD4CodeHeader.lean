import StockSponsorPRACells
import StockPRAActualTable

/-! Concrete d4cf Code record ABI. The type frame directions and exact
serialized Plan are stored; no source or authorization may be recovered
from a comparison of their erased printed expressions. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeHeader
open Bridge Code
open StockSponsor.PRA
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedUnifiedPRScaffold (valuePR)
open StockActualTable (rows result result_at)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

abbrev codeTag : Nat := 201
def mk (f p i : M) : M := node3M codeTag f p i
def mkPR {k : Nat} (f p i : PR k) : PR k := pNode3 codeTag f p i
def frame (c : M) := fieldM c 1
def plan (c : M) := fieldM c 2
def instr (c : M) := fieldM c 3
def planPR : PR 1 := field (.proj 0) 2
def expandPR : PR 2 := field (.proj 0) 3

theorem packed {k : Nat} (f p i : PR k) (v : Fin k → M) :
    eval (mkPR f p i) v = mk (eval f v) (eval p v) (eval i v) := pNode3E _ _ _ _ _

theorem frame_mk (f p i : M) : frame (mk f p i) = f := fieldM_node3_1 .. 
theorem plan_mk (f p i : M) : plan (mk f p i) = p := fieldM_node3_2 ..
theorem instr_mk (f p i : M) : instr (mk f p i) = i := fieldM_node3_3 ..
theorem tag_mk (f p i : M) : fieldM (mk f p i) 0 = lit codeTag := fieldM_node3_0 ..

theorem plan_eval (c : M) : at1 planPR c = plan c := by
  unfold at1 planPR plan
  rw [fieldE,Equations.proj]
  rfl

theorem expand_eval (c F : M) : at2 expandPR c F = instr c := by
  unfold at2 expandPR instr
  rw [fieldE,Equations.proj]
  rfl

def yes {k : Nat} : PR k := inc .zero

theorem yes_eval {k : Nat} (v : Fin k → M) : eval (yes : PR k) v = O := by
  rw [yes,incE,Equations.zero]
  rfl

def lt {k : Nat} (a b : PR k) : PR k := chooseZero (sub (inc a) b) yes .zero
def nz {k : Nat} (p : PR k) : PR k := chooseZero p .zero yes

theorem lt_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (lt a b) v = O ↔ eval a v <ₚ eval b v := by
  rw [lt,chooseE,subE,incE,yes_eval,Equations.zero]
  by_cases h : eval a v <ₚ eval b v
  · rw [show S (eval a v) ⊖ₚ eval b v = Z from h,condZ]
    simp [h]
  · rw [condNZ h]
    exact ⟨fun bad => False.elim (zeroNeOne bad),fun bad => False.elim (h bad)⟩

theorem nz_eval {k : Nat} (p : PR k) (v : Fin k → M) :
    eval (nz p) v = O ↔ eval p v ≠ Z := by
  rw [nz,chooseE,yes_eval,Equations.zero]
  by_cases h : eval p v = Z
  · rw [h,condZ]
    exact ⟨fun bad => False.elim (zeroNeOne bad),fun bad => False.elim (bad rfl)⟩
  · rw [condNZ h]
    exact ⟨fun _ => h,fun _ => rfl⟩

theorem and_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (pAnd a b) v = O ↔ eval a v = O ∧ eval b v = O := by
  rw [pAndE,ite_one_iff]

theorem eq_eval {k : Nat} (a b : PR k) (v : Fin k → M) :
    eval (pEq a b) v = O ↔ eval a v = eval b v := by
  rw [pEqE]
  by_cases h : eval a v = eval b v
  · rw [ite_eq_left h]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun bad => False.elim (zeroNeOne bad),fun bad => False.elim (h bad)⟩

def readCheck {k : Nat} (i F expected : PR k) : PR k :=
  pAnd (lt i (one lenPR F)) (pEq (valuePR i F) expected)

theorem read_eval {k : Nat} (i F expected : PR k) (v : Fin k → M) :
    eval (readCheck i F expected) v = O ↔
      eval i v <ₚ at1 lenPR (eval F v) ∧ valAtM (eval i v) (eval F v) = eval expected v := by
  rw [readCheck,and_eval,lt_eval,eq_eval,oneE,StockRawAppend.value_model]
  rfl

def childCheck (c F : PR 2) : PR 2 :=
  pAnd (lt c (.proj 0)) (pAnd (pEq (field c 1) F) (priorPR (.proj 0) c (.proj 1)))

theorem child_eval (step : PR 2) (c F : PR 2) (w : M) :
    let v := push w (push (rows step w) Fin.elim0)
    eval (childCheck c F) v = O ↔
      eval c v <ₚ w ∧ frame (eval c v) = eval F v ∧ result step (eval c v) = O := by
  intro v
  have v0 : v 0 = w := rfl
  have v1 : v 1 = rows step w := rfl
  rw [childCheck,and_eval,and_eval,lt_eval,eq_eval,fieldE,Equations.proj,v0]
  constructor
  · rintro ⟨low,roof,done⟩
    have stepEq : eval (.proj 1 : PR 2) v = rows step (eval (.proj 0) v) := by
      rw [Equations.proj,Equations.proj,v0,v1]
    have le : S (eval c v) ≤ₚ eval (.proj 0 : PR 2) v := by
      rwa [Equations.proj,v0]
    have hit := StockActualTable.prior_exact step (.proj 0) c (.proj 1) v stepEq le
    rw [hit] at done
    exact ⟨low,roof,done⟩
  · rintro ⟨low,roof,done⟩
    have stepEq : eval (.proj 1 : PR 2) v = rows step (eval (.proj 0) v) := by
      rw [Equations.proj,Equations.proj,v0,v1]
    have le : S (eval c v) ≤ₚ eval (.proj 0 : PR 2) v := by
      rwa [Equations.proj,v0]
    have hit := StockActualTable.prior_exact step (.proj 0) c (.proj 1) v stepEq le
    exact ⟨low,roof,hit.trans done⟩

def okPR (step : PR 2) : PR 2 :=
  pAnd (pEq (field (.proj 0) 1) (.proj 1))
    (one (StockIndexedUnifiedPRTable.appendPR step) (.proj 0))

theorem ok_eval (step : PR 2) (c F : M) :
    at2 (okPR step) c F = O ↔ frame c = F ∧ result step c = O := by
  let v := push c (push F Fin.elim0)
  have v0 : v 0 = c := rfl
  have v1 : v 1 = F := rfl
  change eval (okPR step) v = O ↔ _
  rw [okPR,and_eval,eq_eval,fieldE,oneE,Equations.proj,Equations.proj,v0,v1]
  rfl

#print axioms plan_eval
#print axioms child_eval
#print axioms ok_eval
end Aperture.PRA.StockD4CodeHeader
