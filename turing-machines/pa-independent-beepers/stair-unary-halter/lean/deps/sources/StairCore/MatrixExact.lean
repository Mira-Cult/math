
import StairCore.FormScope

namespace StairCore.ObjectCon
open BeeperPA.Spec.PA BeeperPA.PATrace
set_option autoImplicit false

def Matches (e : Env) (i : Nat) (g : Goal) : Prop :=
  remainder e 0 i = g.tag ∧
  ∀ ai ∈ (paddedArgs g).zipIdx, remainder e (ai.2+1) i = (shift 12 ai.1).eval e

def TestOKAt (e : Env) : Test → Prop
  | .neq a b => (shift 12 a).eval e ≠ (shift 12 b).eval e

def Earlier (e : Env) (g : Goal) : Prop := ∃ j < e 11, Matches e j g

def ClauseBody (e : Env) (c : Clause) : Prop :=
  Matches e (e 11) c.head ∧
    (∀ a ∈ c.tests, TestOKAt e a) ∧
    (∀ g ∈ c.premises, Earlier e g)

def Bind (offset : Nat) : List Nat → Env → (Env → Prop) → Prop
  | [], e, Q => Q e
  | x::xs, e, Q => ∃ n, Bind offset xs (e.update (offset+x) n) Q

def ClauseMatches (e : Env) (c : Clause) : Prop :=
  Bind 12 (List.range 8) e (fun e' => ClauseBody e' c)

def CheckedRows (e : Env) : Prop :=
  ∀ i ≤ e 0, ∃ c ∈ clauses, ClauseMatches (e.update 11 i) c

theorem term_subgoal_ok {g : Goal} (hg : goalOK g = true) :
    ∀ a ∈ paddedArgs g, ∀ k ∈ a.vars, k<8 := by
  intro a ha
  rcases List.mem_append.mp (List.mem_of_mem_take ha) with h|h
  · exact termOK_exact ((List.all_eq_true.mp hg) a h)
  · have he := List.eq_of_mem_replicate h
    subst a
    simp [CExpr.vars]

theorem row_matches (e : Env) {i : Term} (hi : 21 ∉ i.vars) {g : Goal}
    (hg : goalOK g = true) : (row i g).holds e ↔ Matches e (i.eval e) g :=
  row_exact e i hi g (term_subgoal_ok hg)

theorem test_matches (e : Env) (a : Test) :
    (shiftTest a).holds e ↔ TestOKAt e a := by cases a; rfl

theorem matches_update20 (e : Env) (j t : Nat) {g : Goal} (hg : goalOK g = true) :
    Matches (e.update 20 t) j g ↔ Matches e j g := by
  have rem (c : Nat) (hc : c<5) : remainder (e.update 20 t) c j = remainder e c j := by
    have a : 1+2*c ≠ 20 := by omega
    have b : 2+2*c ≠ 20 := by omega
    simp [remainder,Env.update,a,b]
  have num (ai : CExpr×Nat) (hi : ai ∈ (paddedArgs g).zipIdx) :
      remainder (e.update 20 t) (ai.2+1) j = (shift 12 ai.1).eval (e.update 20 t) ↔
      remainder e (ai.2+1) j = (shift 12 ai.1).eval e := by
    have ⟨_,hb,he⟩ := List.mem_zipIdx hi
    have hl : ai.2 < (paddedArgs g).length := by omega
    have hm : (paddedArgs g).length ≤ 4 := by simp [paddedArgs,List.length_take]
    have hlt : ai.2+1 < 5 := by omega
    have hy : ai.1 ∈ paddedArgs g := by
      have h := List.getElem_mem (l:=paddedArgs g) hl
      have eq : ai.1 = (paddedArgs g)[ai.2] := by simpa using he
      rwa [← eq] at h
    have hf : 20 ∉ (shift 12 ai.1).vars := by
      intro hs
      obtain ⟨k,hk,hh⟩ := (shift_mem 12 ai.1).1 hs
      have ht := term_subgoal_ok hg ai.1 hy k hk
      omega
    rw [rem _ hlt,eval_update_of_not_mem _ _ _ _ hf]
  unfold Matches
  rw [rem 0 (by decide)]
  constructor
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun ai hm => (num ai hm).1 (h ai hm)⟩
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun ai hm => (num ai hm).2 (h ai hm)⟩

theorem premise_exact (e : Env) {g : Goal} (hg : goalOK g = true) :
    (premise g).holds e ↔ Earlier e g := by
  unfold premise Earlier
  rw [bEx_holds _ _ _ _ (by simp [Term.vars])]
  simp only [Term.eval]
  constructor
  · rintro ⟨j,h,hp⟩
    refine ⟨j,h,(matches_update20 e j j hg).1 ?_⟩
    have hh := (row_matches (e.update 20 j) (i:=.var 20) (by simp [Term.vars]) hg).1 hp
    simpa [Term.eval,Env.update] using hh
  · rintro ⟨j,h,hp⟩
    refine ⟨j,h,(row_matches (e.update 20 j) (i:=.var 20) (by simp [Term.vars]) hg).2 ?_⟩
    have hh := (matches_update20 e j j hg).2 hp
    simpa [Term.eval,Env.update] using hh

theorem exlist_exact (offset : Nat) (l : List Nat) (e : Env) (f : Form) :
    (l.foldr (fun j acc => Form.ex (offset+j) acc) f).holds e ↔
      Bind offset l e (fun e' => f.holds e') := by
  induction l generalizing e with
  | nil => rfl
  | cons x xs ih =>
    change (Form.ex (offset+x) (xs.foldr (fun j acc => Form.ex (offset+j) acc) f)).holds e ↔
      ∃ n, Bind offset xs (e.update (offset+x) n) (fun e' => f.holds e')
    simp only [ex_holds,ih]

theorem binder_congr (offset : Nat) (l : List Nat) (e : Env) {P Q : Env → Prop}
    (h : ∀ e', P e' ↔ Q e') : Bind offset l e P ↔ Bind offset l e Q := by
  induction l generalizing e with
  | nil => exact h e
  | cons x xs ih => simp only [Bind,ih]

theorem clause_body (e : Env) {c : Clause} (hc : clauseOK c=true) :
    (BeeperPA.Spec.TraceEncoding.conjList
      (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))).holds e ↔
      ClauseBody e c := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨gh,gp⟩ := Bool.and_eq_true_iff.mp h0
  have head : (row (.var 11) c.head).holds e ↔ Matches e (e 11) c.head :=
    row_matches e (by simp [Term.vars]) gh
  rw [conjList_holds]
  constructor
  · intro h
    refine ⟨head.mp (h _ (by simp)),?_,?_⟩
    · intro a ha; exact (test_matches e a).mp (h _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩))))
    · intro g hg
      exact (premise_exact e ((List.all_eq_true.mp gp) _ hg)).mp
        (h _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩))))
  · rintro ⟨hh,ht,hp⟩ f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact head.mpr hh
    · rcases List.mem_append.mp hf with hf|hf
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
        exact (test_matches e a).mpr (ht _ ha)
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
        exact (premise_exact e ((List.all_eq_true.mp gp) _ hg)).mpr (hp _ hg)

theorem clause_exact (e : Env) {c : Clause} (hc : clauseOK c = true) :
    (clauseAt c).holds e ↔ ClauseMatches e c := by
  unfold clauseAt ClauseMatches
  rw [exlist_exact]
  exact binder_congr _ _ _ (fun e => clause_body e hc)

theorem all_rows_exact (e : Env) : allRows.holds e ↔ CheckedRows e := by
  unfold allRows CheckedRows
  rw [bAll_holds _ _ _ _ (by simp [Term.vars])]
  simp only [Term.eval,Nat.lt_succ_iff]
  constructor
  · intro h i hi
    obtain ⟨_,hc,hh⟩ := (disjList_holds _ _).mp (h i hi)
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hc
    exact ⟨c,mem,(clause_exact _ ((List.all_eq_true.mp clause_table_ok) _ mem)).mp hh⟩
  · intro h i hi
    obtain ⟨c,mem,hm⟩ := h i hi
    exact (disjList_holds _ _).mpr
      ⟨_,List.mem_map.mpr ⟨c,mem,rfl⟩,(clause_exact _ ((List.all_eq_true.mp clause_table_ok) _ mem)).mpr hm⟩

theorem premise_bottom_exact (e : Env) :
    hasProofOfBottom.holds e ↔
      Bind 0 (List.range 11) e (fun e' => CheckedRows e' ∧ Matches e' (e' 0) (gP bottom)) := by
  unfold hasProofOfBottom
  have hb : goalOK (gP bottom) = true := by decide
  have he (u : Env) :
      (Form.and allRows (row (.var 0) (gP bottom))).holds u ↔
        CheckedRows u ∧ Matches u (u 0) (gP bottom) := by
    rw [and_holds, all_rows_exact,row_matches u (by simp [Term.vars]) hb]
    rfl
  have hh := exlist_exact 0 (List.range 11) e (Form.and allRows (row (.var 0) (gP bottom)))
  exact (by simpa only [Nat.zero_add] using hh.trans (binder_congr _ _ _ he))

theorem ConPA_matrix_exact (e : Env) :
    ConPA.holds e ↔
      ¬Bind 0 (List.range 11) e (fun e' => CheckedRows e' ∧ Matches e' (e' 0) (gP bottom)) := by
  unfold ConPA
  exact not_congr (premise_bottom_exact e)

#print axioms ConPA_matrix_exact

end StairCore.ObjectCon
