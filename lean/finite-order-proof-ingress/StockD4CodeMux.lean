import StockD4CodeQuant
import StockD4CodeThin
import StockD4Fresh
import StockD4CodePlanNonzero

/-! One literal PR dispatcher for thirteen nonarithmetic d4 Code201 paths.
The two anchored arithmetic shell check expressions are explicit inputs,
so the default is fail closed until their independently verified join. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CodeMux
open Bridge Code
open StockSponsor.PRA
open StockD4CodeHeader (frame plan instr and_eval eq_eval okPR ok_eval)
open StockD4CodeSigned (vals fields)
open StockIndexedUnifiedPRArithmetic (matchTag)
open StockActualTable (rows result result_at)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def mux : List (Nat × PR 2) → PR 2
  | [] => .zero
  | (tag,bs)::tail => matchTag StockD4CodeBasic.i tag bs (mux tail)

noncomputable def select (tag : M) : List (Nat × PR 2) → Option (PR 2)
  | [] => none
  | (n,p)::tail => if tag = lit n then some p else select tag tail

theorem chosen (cs : List (Nat × PR 2)) (step : PR 2) (w : M) :
    eval (mux cs) (vals step w) =
      match select (fieldM (instr w) 0) cs with
      | none => Z
      | some op => eval op (vals step w) := by
  induction cs with
  | nil => rw [mux,select,Equations.zero]
  | cons x xs ih =>
    rcases x with ⟨n,op⟩
    rw [mux,select,pMatchIte,(fields step w).2.2.2,ih]
    by_cases h : fieldM (instr w) 0 = lit n
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]

def branches (term clash impossible : PR 2) : List (Nat × PR 2) := [
  (0,StockD4CodeThin.thin), (1,StockD4CodeBasic.cutCheck), (2,StockD4CodeSigned.split),
  (3,StockD4CodeSigned.offer), (4,StockD4CodeQuant.family StockD4Fresh.freshOk),
  (5,StockD4CodeSigned.negate 17 18 StockD4CodeSigned.negateP),
  (6,StockD4CodeSigned.negate 18 17 StockD4CodeSigned.negateN),
  (7,StockD4CodeQuant.allT term), (8,StockD4CodeQuant.alias 17), (9,StockD4CodeQuant.alias 18),
  (10,StockD4CodeBasic.botCheck), (11,StockD4CodeBasic.linkCheck), (12,clash),
  (13,impossible), (14,StockD4CodeBasic.reserveCheck)]

def step (term clash impossible : PR 2) : PR 2 :=
  pAnd StockD4CodeBasic.header (mux (branches term clash impossible))
def codeOk (term clash impossible : PR 2) : PR 2 := okPR (step term clash impossible)

theorem local_pass (term clash impossible : PR 2) (w F : M) :
    at2 (codeOk term clash impossible) w F = O ↔
      frame w = F ∧ eval StockD4CodeBasic.header (vals (step term clash impossible) w) = O ∧
      eval (mux (branches term clash impossible)) (vals (step term clash impossible) w) = O := by
  rw [codeOk,ok_eval,result_at]
  change _ ∧ eval (step term clash impossible) (vals (step term clash impossible) w) = O ↔ _
  rw [step,and_eval]

theorem relay (term clash impossible : PR 2) (w F : M)
    (h : at2 (codeOk term clash impossible) w F = O) :
    ∃ b : PR 2, select (fieldM (instr w) 0) (branches term clash impossible) = some b ∧
      eval b (vals (step term clash impossible) w) = O := by
  have e := ((local_pass term clash impossible w F).mp h).2.2
  rw [chosen] at e
  cases q : select (fieldM (instr w) 0) (branches term clash impossible) with
  | none =>
    rw [q] at e
    exact False.elim (zeroNeOne e)
  | some b =>
    rw [q] at e
    exact ⟨b,rfl,e⟩

theorem unknown (term clash impossible : PR 2) (w F : M)
    (h : at2 (codeOk term clash impossible) w F = O) :
    ∃ n : Nat, n ≤ 14 ∧ fieldM (instr w) 0 = lit n := by
  obtain ⟨b,q,_⟩ := relay term clash impossible w F h
  have find (cs : List (Nat × PR 2)) :
      select (fieldM (instr w) 0) cs = some b → ∃ n, (n,b) ∈ cs ∧ fieldM (instr w) 0 = lit n := by
    induction cs with
    | nil => intro e; cases e
    | cons x xs ih =>
      rcases x with ⟨n,p⟩
      unfold select
      by_cases e : fieldM (instr w) 0 = lit n
      · rw [ite_eq_left e]
        intro q'
        cases q'
        exact ⟨n,.head _,e⟩
      · rw [ite_eq_right e]
        intro x
        obtain ⟨j,t,z⟩ := ih x
        exact ⟨j,.tail _ t,z⟩
  obtain ⟨n,mem,e⟩ := find _ q
  refine ⟨n,?_,e⟩
  simp only [branches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  omega

theorem thin (term clash impossible : PR 2) (w F : M)
    (h : at2 (codeOk term clash impossible) w F = O) (tag : fieldM (instr w) 0 = lit 0) :
    let is := fieldM (instr w) 1
    let D := fieldM (instr w) 2
    let c := fieldM (instr w) 3
    (∀ j : M, j <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR is → valAtM j is <ₚ at1 StockIndexedUnifiedPRRawRoles.lenPR F) ∧
      selectRowsM is F = D ∧ at2 (codeOk term clash impossible) c D = O ∧ plan w = thinM is (plan c) := by
  obtain ⟨F',_,b⟩ := (local_pass term clash impossible w F).mp h
  rw [chosen,tag] at b
  rw [branches,select,ite_eq_left rfl] at b
  have x := (StockD4CodeThin.thin_eval (step term clash impossible) w).mp b
  rw [← F']
  exact ⟨x.1,x.2.1,x.2.2.1.2,x.2.2.2⟩

#print axioms chosen
#print axioms unknown
#print axioms thin
end Aperture.PRA.StockD4CodeMux
