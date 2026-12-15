
import BeeperPA.PATrace
import StairCore.ObjectCon

namespace StairCore.ObjectCon
open BeeperPA.Spec.PA BeeperPA.PATrace

set_option autoImplicit false

def remainder (e : Env) (j i : Nat) : Nat :=
  e (1+2*j) % (1+(i+1)*e (2+2*j))

theorem slot_exact (e : Env) (j : Nat) (hj : j < 5) (i a : Term)
    (hi : 21 ∉ i.vars) (ha : 21 ∉ a.vars) :
    (slot j i a).holds e ↔ a.eval e = remainder e j (i.eval e) := by
  unfold slot
  have hrB : 21 ∉ (railB j).vars := by
    simp [railB,Term.vars]; omega
  have hm : 21 ∉ (Term.succ (.mul (.succ i) (railC j))).vars := by
    have hC : 21 ≠ 2+2*j := by omega
    simp [Term.vars,railC,hi,hC]
  rw [and_holds,bEx_holds _ _ _ _ (by simpa [Term.vars] using hrB)]
  change (a.eval e < (Term.succ (.mul (.succ i) (railC j))).eval e ∧
    ∃ q : Nat, q < (Term.succ (railB j)).eval e ∧
      (railB j).eval (e.update 21 q) =
        q * (Term.succ (.mul (.succ i) (railC j))).eval (e.update 21 q) +
        a.eval (e.update 21 q)) ↔ _
  let m := 1+(i.eval e+1)*e (2+2*j)
  have hm_eq : (Term.succ (.mul (.succ i) (railC j))).eval e = m := by
    simp [m,Term.eval,railC,Nat.add_comm]
  have hmp : 0<m := by dsimp [m]; omega
  have eq : ∀ q : Nat,
      (railB j).eval (e.update 21 q) =
        q * (Term.succ (.mul (.succ i) (railC j))).eval (e.update 21 q) +
        a.eval (e.update 21 q) ↔ e (1+2*j) = q*m + a.eval e := by
    intro q
    rw [eval_update_of_not_mem _ _ _ _ hrB,eval_update_of_not_mem _ _ _ _ hm,
        eval_update_of_not_mem _ _ _ _ ha,hm_eq]
    rfl
  simp only [hm_eq,eq]
  simp only [remainder,railB,Term.eval]
  change (a.eval e < m ∧ (∃ q : Nat, q < e (1+2*j)+1 ∧
    e (1+2*j) = q*m + a.eval e)) ↔ a.eval e = e (1+2*j) % m
  constructor
  · rintro ⟨hA,q,_,h⟩
    rw [h,Nat.mul_comm q m,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hA]
  · intro h
    have h1 := Nat.mod_lt (e (1+2*j)) hmp
    refine ⟨by rwa [h],e (1+2*j)/m,?_,?_⟩
    · have h2 := Nat.div_le_self (e (1+2*j)) m
      omega
    · rw [h]
      calc
        e (1+2*j) = e (1+2*j) % m + m*(e (1+2*j)/m) := (Nat.mod_add_div _ _).symm
        _ = _ := by ac_rfl

theorem pair_mem (a b : Term) (j : Nat) :
    j ∈ (pair a b).vars ↔ j ∈ a.vars ∨ j ∈ b.vars := by
  simp [pair,Term.vars,List.mem_append,or_left_comm,or_comm]

theorem shift_mem (k : Nat) (t : CExpr) {j : Nat} :
    j ∈ (shift k t).vars ↔ ∃ i ∈ t.vars, j=k+i := by
  induction t with
  | var i => simp [shift,CExpr.term,Term.vars,CExpr.vars,eq_comm]
  | num i => simp [shift,CExpr.term,CExpr.vars,vars_num]
  | pack a b ha hb =>
    simp only [shift,CExpr.term,pair_mem,CExpr.vars,List.mem_append,ha,hb]
    constructor
    · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
      · exact ⟨i,.inl hi,h⟩
      · exact ⟨i,.inr hi,h⟩
    · rintro ⟨i,hi,h⟩
      cases hi with
      | inl hi => exact .inl ⟨i,hi,h⟩
      | inr hi => exact .inr ⟨i,hi,h⟩

theorem argument_fresh (a : CExpr) (h : ∀ i ∈ a.vars, i < 8) :
    21 ∉ (shift 12 a).vars := by
  intro he
  obtain ⟨i,hi,he⟩ := (shift_mem 12 a).1 he
  have hh := h i hi
  omega

def paddedArgs (g : Goal) : List CExpr := (g.args ++ List.replicate 4 (CExpr.num 0)).take 4

theorem row_exact (e : Env) (i : Term) (hi : 21 ∉ i.vars) (g : Goal)
    (bound : ∀ a ∈ paddedArgs g, ∀ k ∈ a.vars, k < 8) :
    (row i g).holds e ↔ remainder e 0 (i.eval e) = g.tag ∧
      ∀ ai ∈ (paddedArgs g).zipIdx,
        remainder e (ai.2+1) (i.eval e) = (shift 12 ai.1).eval e := by
  unfold row
  rw [conjList_holds]
  have ex (ai : CExpr × Nat) (h : ai ∈ (paddedArgs g).zipIdx) :
      (slot (ai.2+1) i (shift 12 ai.1)).holds e ↔
        remainder e (ai.2+1) (i.eval e) = (shift 12 ai.1).eval e := by
    have ha := List.mem_zipIdx h
    have hl : (paddedArgs g).length ≤ 4 := by simp [paddedArgs,List.length_take]
    have hcol : ai.2+1 < 5 := by omega
    have hm : ai.1 ∈ paddedArgs g := by
      have hv : ai.2 < (paddedArgs g).length := by omega
      have hm0 := List.getElem_mem (l:=paddedArgs g) hv
      have hx : ai.1 = (paddedArgs g)[ai.2] := by simpa using ha.2.2
      rwa [← hx] at hm0
    rw [slot_exact e _ hcol i _ hi (argument_fresh _ (bound _ hm)),eq_comm]
  have et :
      (slot 0 i (.num g.tag)).holds e ↔ remainder e 0 (i.eval e) = g.tag := by
    rw [slot_exact e 0 (by decide) i _ hi (by simp [vars_num]),eval_num,eq_comm]
  constructor
  · intro h
    refine ⟨et.mp (h _ (by simp)),?_⟩
    intro ai hm
    apply (ex ai hm).mp
    apply h
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨ai,hm,rfl⟩
  · rintro ⟨h0,h⟩ f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact et.mpr h0
    · obtain ⟨ai,hm,rfl⟩ := List.mem_map.mp hf
      exact (ex ai hm).mpr (h _ hm)

#print axioms slot_exact
#print axioms row_exact

end StairCore.ObjectCon
