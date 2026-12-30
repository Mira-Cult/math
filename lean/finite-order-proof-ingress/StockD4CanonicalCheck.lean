import StockD4CodeMux
import StockD4CodeArithmetic

/-! Exact canonical local instruction spelling on the shared code201 frame.
This is the anchored arithmetic checker, not the first-match d4 runtime.
Its child calls are in the same earlier-row table as the signed clauses. -/
set_option autoImplicit false
set_option warningAsError true

namespace Aperture.PRA.StockD4CanonicalCheck
open Bridge Code StockSponsor.PRA
open StockD4CodeHeader (frame plan instr ok_eval eq_eval and_eval)
open StockD4CodeMux (mux chosen select)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeBasic (i sel header)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def arity : Nat → Nat
  | 0 | 1 | 5 | 6 | 11 => 3
  | 2 => 4
  | 3 | 4 | 7 | 8 | 9 => 5
  | 10 | 14 => 1
  | 12 | 13 => 2
  | _ => 0

def args : List Nat → PR 2
  | [] => .zero
  | j::js => StockIndexedUnifiedPRPaint.pushPR (sel j) (args js)

def collect (a : M) : List Nat → M
  | [] => Z
  | j::js => consN (fieldM a j) (collect a js)

def spelling (n : Nat) (a : M) : M :=
  consN (lit n) (collect a (List.range' 1 (arity n)))

def shape (n : Nat) : PR 2 :=
  pEq i (StockIndexedUnifiedPRPaint.pushPR (constant n) (args (List.range' 1 (arity n))))

theorem args_eval (js : List Nat) (d : PR 2) (w : M) :
    eval (args js) (vals d w) = collect (instr w) js := by
  induction js with
  | nil => rw [args,collect,Equations.zero]
  | cons j js ih => rw [args,collect,StockSponsor.PRA.pushE,sel_eval,ih]

theorem shape_eval (n : Nat) (d : PR 2) (w : M) :
    eval (shape n) (vals d w) = O ↔ instr w = spelling n (instr w) := by
  rw [shape,eq_eval,StockSponsor.PRA.pushE,args_eval,(fields d w).2.2.2,constE]
  rfl

def clauses (term : PR 2) : List (Nat × PR 2) :=
  (StockD4CodeMux.branches term StockD4CodeArithmetic.clash StockD4CodeArithmetic.impossible).map
    (fun z => (z.1,pAnd (shape z.1) z.2))

def step (term : PR 2) : PR 2 := pAnd header (mux (clauses term))
def codeOk (term : PR 2) : PR 2 := StockD4CodeHeader.okPR (step term)

omit [Model M] in
theorem select_pair (m : M) (cs : List (Nat × PR 2)) (b : PR 2)
    (h : select m (cs.map (fun z => (z.1,pAnd (shape z.1) z.2))) = some b) :
    ∃ n op, (n,op) ∈ cs ∧ m = lit n ∧ b = pAnd (shape n) op := by
  induction cs with
  | nil => cases h
  | cons z zs ih =>
    rcases z with ⟨n,op⟩
    unfold List.map select at h
    by_cases q : m = (lit n : M)
    · rw [ite_eq_left q] at h
      exact ⟨n,op,.head _,q,(Option.some.inj h).symm⟩
    · rw [ite_eq_right q] at h
      obtain ⟨j,v,t,e,u⟩ := ih h
      exact ⟨j,v,.tail _ t,e,u⟩

theorem local_pass (term : PR 2) (w F : M) :
    at2 (codeOk term) w F = O ↔
      frame w = F ∧ eval header (vals (step term) w) = O ∧
      eval (mux (clauses term)) (vals (step term) w) = O := by
  rw [codeOk,ok_eval,StockActualTable.result_at]
  change _ ∧ eval (step term) (vals (step term) w) = O ↔ _
  rw [step,and_eval]

theorem accepted (term : PR 2) (w F : M) (h : at2 (codeOk term) w F = O) :
    frame w = F ∧ ∃ n op,
      (n,op) ∈ StockD4CodeMux.branches term StockD4CodeArithmetic.clash StockD4CodeArithmetic.impossible ∧
      fieldM (instr w) 0 = lit n ∧ instr w = spelling n (instr w) ∧ eval op (vals (step term) w) = O := by
  obtain ⟨f,_,e⟩ := (local_pass term w F).mp h
  rw [chosen] at e
  cases h' : select (fieldM (instr w) 0) (clauses term) with
  | none =>
    rw [h'] at e
    exact False.elim (zeroNeOne e)
  | some b =>
    rw [h'] at e
    obtain ⟨n,op,t,tag,b⟩ := select_pair _ _ _ h'
    rw [b,and_eval,shape_eval] at e
    exact ⟨f,n,op,t,tag,e.1,e.2⟩

theorem tag_bound (term : PR 2) (w F : M) (h : at2 (codeOk term) w F = O) :
    ∃ n : Nat, n ≤ 14 ∧ fieldM (instr w) 0 = lit n ∧ instr w = spelling n (instr w) := by
  obtain ⟨_,n,b,mem,tag,spell,_⟩ := accepted term w F h
  refine ⟨n,?_,tag,spell⟩
  simp only [StockD4CodeMux.branches,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
  omega

theorem collect_length (js : List Nat) (a : M) :
    at1 StockIndexedUnifiedPRRawRoles.lenPR (collect a js) = lit js.length := by
  induction js with
  | nil => rw [collect,StockSponsor.PRA.lenPR_Z]; rfl
  | cons j js ih =>
    rw [collect,StockSponsor.PRA.lenPR_cons,ih,List.length_cons,StockSponsor.PRA.lit_succ]

theorem exact_arity (term : PR 2) (w F : M) (h : at2 (codeOk term) w F = O) :
    ∃ n : Nat, n ≤ 14 ∧ fieldM (instr w) 0 = lit n ∧
      at1 StockIndexedUnifiedPRRawRoles.lenPR (instr w) = lit (arity n + 1) := by
  obtain ⟨n,hn,t,s⟩ := tag_bound term w F h
  refine ⟨n,hn,t,?_⟩
  calc
    at1 StockIndexedUnifiedPRRawRoles.lenPR (instr w) =
        at1 StockIndexedUnifiedPRRawRoles.lenPR (spelling n (instr w)) :=
      congrArg (at1 StockIndexedUnifiedPRRawRoles.lenPR) s
    _ = _ := by
      rw [spelling,StockSponsor.PRA.lenPR_cons,collect_length,List.length_range',
        StockSponsor.PRA.lit_succ]

theorem child_ok (term : PR 2) (w F c : M)
    (h : c <ₚ w ∧ frame c = F ∧ StockActualTable.result (step term) c = O) :
    at2 (codeOk term) c F = O :=
  (ok_eval (step term) c F).mpr h.2

#print axioms tag_bound
#print axioms exact_arity
#print axioms accepted
#print axioms child_ok
end Aperture.PRA.StockD4CanonicalCheck
