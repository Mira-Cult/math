
import StairCore.MatrixSemantics

namespace StairCore.ObjectCon
open BeeperPA.Spec.PA
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def InTerm (P : Nat → Prop) (t : Term) := ∀ i ∈ t.vars, P i
def InForm (P : Nat → Prop) (f : Form) := ∀ i ∈ f.freeVars, P i

theorem varIn {P : Nat → Prop} {i : Nat} (h : P i) : InTerm P (.var i) := by
  simpa [InTerm,Term.vars] using h

theorem numIn {P : Nat → Prop} (i : Nat) : InTerm P (.num i) := by
  intro j hj
  rw [BeeperPA.PATrace.vars_num] at hj
  exact False.elim (by simpa using hj)

theorem addIn {P : Nat → Prop} {a b : Term} (ha : InTerm P a) (hb : InTerm P b) :
    InTerm P (.add a b) := by
  intro i h
  rcases List.mem_append.mp h with h|h
  · exact ha _ h
  · exact hb _ h

theorem mulIn {P : Nat → Prop} {a b : Term} (ha : InTerm P a) (hb : InTerm P b) :
    InTerm P (.mul a b) := addIn ha hb

theorem succIn {P : Nat → Prop} {a : Term} (ha : InTerm P a) :
    InTerm P (.succ a) := ha

theorem termLift {P Q : Nat → Prop} {a : Term} (ha : InTerm P a) (h : ∀ i, P i → Q i) :
    InTerm Q a := fun i hi => h i (ha i hi)

theorem formLift {P Q : Nat → Prop} {a : Form} (ha : InForm P a) (h : ∀ i, P i → Q i) :
    InForm Q a := fun i hi => h i (ha i hi)

theorem eqIn {P : Nat → Prop} {a b : Term} (ha : InTerm P a) (hb : InTerm P b) :
    InForm P (.eq a b) := addIn ha hb

theorem ltIn {P : Nat → Prop} {a b : Term} (ha : InTerm P a) (hb : InTerm P b) :
    InForm P (.lt a b) := addIn ha hb

theorem notIn {P : Nat → Prop} {a : Form} (h : InForm P a) : InForm P (.neg a) := h

theorem impIn {P : Nat → Prop} {a b : Form} (ha : InForm P a) (hb : InForm P b) :
    InForm P (.imp a b) := by
  intro i h
  rcases List.mem_append.mp h with h|h
  · exact ha _ h
  · exact hb _ h

theorem andIn {P : Nat → Prop} {a b : Form} (ha : InForm P a) (hb : InForm P b) :
    InForm P (Form.and a b) := notIn (impIn ha (notIn hb))

theorem orIn {P : Nat → Prop} {a b : Form} (ha : InForm P a) (hb : InForm P b) :
    InForm P (Form.or a b) := impIn (notIn ha) hb

theorem conjIn {P : Nat → Prop} {l : List Form} (h : ∀ f ∈ l, InForm P f) :
    InForm P (BeeperPA.Spec.TraceEncoding.conjList l) := by
  induction l with
  | nil => exact eqIn (numIn 0) (numIn 0)
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons b bs =>
      exact andIn (h a (by simp)) (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

theorem disjIn {P : Nat → Prop} {l : List Form} (h : ∀ f ∈ l, InForm P f) :
    InForm P (BeeperPA.Spec.TraceEncoding.disjList l) := by
  induction l with
  | nil => exact notIn (eqIn (numIn 0) (numIn 0))
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons b bs =>
      exact orIn (h a (by simp)) (ih (fun f hf => h f (List.mem_cons_of_mem _ hf)))

theorem allIn {P : Nat → Prop} {f : Form} {y : Nat} (h : InForm (fun x => P x ∨ x=y) f) :
    InForm P (.all y f) := by
  intro i hi
  have hh : i ∈ f.freeVars ∧ i ≠ y := by simpa [Form.freeVars] using hi
  exact (h i hh.1).resolve_right hh.2

theorem exIn {P : Nat → Prop} {f : Form} {y : Nat} (h : InForm (fun x => P x ∨ x=y) f) :
    InForm P (Form.ex y f) := notIn (allIn (notIn h))

theorem bAllIn {P : Nat → Prop} {f : Form} {b : Term} {y : Nat}
    (hb : InTerm P b) (hf : InForm (fun x => P x ∨ x=y) f) :
    InForm P (Form.bAll y b f) := allIn
      (impIn (ltIn (varIn (Or.inr rfl)) (termLift hb (fun _ h => Or.inl h))) hf)

theorem bExIn {P : Nat → Prop} {f : Form} {b : Term} {y : Nat}
    (hb : InTerm P b) (hf : InForm (fun x => P x ∨ x=y) f) :
    InForm P (Form.bEx y b f) := exIn
      (andIn (ltIn (varIn (Or.inr rfl)) (termLift hb (fun _ h => Or.inl h))) hf)

theorem slotIn {P : Nat → Prop} {j : Nat} {i a : Term} (hj : j < 5)
    (hp : ∀ k, 0<k → k≤10 → P k) (hi : InTerm P i) (ha : InTerm P a) :
    InForm P (slot j i a) := by
  have hb : InTerm P (railB j) := varIn (hp _ (by omega) (by omega))
  have hc : InTerm P (railC j) := varIn (hp _ (by omega) (by omega))
  have hm := succIn (mulIn (succIn hi) hc)
  exact andIn (ltIn ha hm) <|
    bExIn (succIn hb)
      (eqIn (termLift hb (fun _ h => Or.inl h))
        (addIn (mulIn (varIn (Or.inr rfl)) (termLift hm (fun _ h => Or.inl h)))
          (termLift ha (fun _ h => Or.inl h))))

theorem shiftIn {a : CExpr} {P : Nat → Prop} (h : ∀ n ∈ a.vars, P (12+n)) :
    InTerm P (shift 12 a) := by
  intro k hk
  obtain ⟨n,hn,eq⟩ := (shift_mem 12 a).1 hk
  rw [eq]
  exact h n hn

def termOK (t : CExpr) : Bool := t.vars.all (fun i => i < 8)
def goalOK (g : Goal) : Bool := g.args.all termOK
def testOK : Test → Bool
  | .neq a b => termOK a && termOK b
def clauseOK (c : Clause) : Bool :=
  goalOK c.head && c.premises.all goalOK && c.tests.all testOK

theorem termOK_exact {a : CExpr} (h : termOK a = true) : ∀ k ∈ a.vars, k<8 := by
  intro k hk
  have hh := (List.all_eq_true.mp h) k hk
  simpa using hh

theorem clause_table_ok : clauses.all clauseOK = true := by decide

theorem within_row_core {P : Nat → Prop} {g : Goal} {i : Term}
    (hg : ∀ a ∈ g.args, InTerm P (shift 12 a)) (hp : ∀ k, 0<k → k≤10 → P k)
    (hi : InTerm P i) :
    InForm P (row i g) := by
  unfold row
  apply conjIn
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hf
  · exact slotIn (by decide) hp hi (numIn _)
  · obtain ⟨⟨a,j⟩,ha,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,hj,he⟩ := List.mem_zipIdx ha
    have hs : j < ((g.args ++ List.replicate 4 (CExpr.num 0)).take 4).length := by omega
    have h4 : ((g.args ++ List.replicate 4 (CExpr.num 0)).take 4).length ≤ 4 := by
      simp [List.length_take]
    have haL := List.getElem_mem (l:=(g.args ++ List.replicate 4 (CExpr.num 0)).take 4) hs
    have haL' : a ∈ (g.args ++ List.replicate 4 (CExpr.num 0)).take 4 := by
      have he' : a = ((g.args ++ List.replicate 4 (CExpr.num 0)).take 4)[j] := by simpa using he
      simpa [he'] using haL
    have ht : InTerm P (shift 12 a) := by
      rcases List.mem_append.mp (List.mem_of_mem_take haL') with h|h
      · exact hg a h
      · have eq := List.eq_of_mem_replicate h
        subst a
        exact numIn 0
    exact slotIn (by omega) hp hi ht

theorem within_row {P : Nat → Prop} {g : Goal} {i : Term}
    (hg : goalOK g = true) (hp : ∀ k, 0<k → k≤10 → P k)
    (hpl : ∀ k, k<8 → P (12+k)) (hi : InTerm P i) :
    InForm P (row i g) :=
  within_row_core
    (fun a h => shiftIn (fun k hk => hpl k (termOK_exact ((List.all_eq_true.mp hg) a h) k hk)))
    hp hi

theorem within_test {a : Test} (ha : testOK a = true) :
    InForm (fun k => k<20) (shiftTest a) := by
  have hg {t : CExpr} (h : termOK t = true) :
      InTerm (fun k => k<20) (shift 12 t) :=
    shiftIn (fun k hk => Nat.add_lt_add_left (termOK_exact h k hk) 12)
  cases a with
  | neq a b =>
    exact notIn (eqIn (hg ((Bool.and_eq_true_iff.mp ha).1)) (hg ((Bool.and_eq_true_iff.mp ha).2)))

theorem within_premise {g : Goal} (hg : goalOK g = true) :
    InForm (fun k => k<20) (premise g) := by
  exact bExIn (varIn (by decide))
    (within_row hg (fun _ _ _ => Or.inl (by omega))
      (fun _ _ => Or.inl (by omega)) (varIn (Or.inr rfl)))

theorem pluck_locals {ls : List Nat} {f : Form} (hf : InForm (fun k => k<20) f)
    {i : Nat} (hi : i ∈ (ls.foldr (fun j acc => Form.ex (12+j) acc) f).freeVars) :
    i < 20 ∧ ∀ j ∈ ls, i ≠ 12+j := by
  induction ls with
  | nil => exact ⟨hf i hi,by simp⟩
  | cons j js ih =>
    have hh : i ∈ (js.foldr (fun j acc => Form.ex (12+j) acc) f).freeVars ∧ i ≠ 12+j :=
      by simpa [Form.ex,Form.freeVars] using hi
    obtain ⟨k, h⟩ := ih hh.1
    refine ⟨k,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hh.2
    · exact h _ hm

theorem within_clause {c : Clause} (hc : clauseOK c = true) :
    InForm (fun k => k<12) (clauseAt c) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨gh,gp⟩ := Bool.and_eq_true_iff.mp h1
  have body :
      InForm (fun k => k<20) (BeeperPA.Spec.TraceEncoding.conjList
        (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) := by
    apply conjIn
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact within_row gh (fun _ _ _ => by omega) (fun _ _ => by omega) (varIn (by decide))
    · rcases List.mem_append.mp hf with hf|hf
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
        exact within_test ((List.all_eq_true.mp h2) _ ha)
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
        exact within_premise ((List.all_eq_true.mp gp) _ ha)
  intro i hi
  obtain ⟨hi20,hn⟩ := pluck_locals body hi
  apply Classical.byContradiction
  intro h
  have hs : i-12 ∈ List.range 8 := List.mem_range.mpr (by omega)
  exact hn _ hs (by omega)

theorem within_all_rows : InForm (fun k => k<11) allRows := by
  unfold allRows
  apply bAllIn (P:=fun k => k<11) (y:=11) (succIn (varIn (i:=0) (by decide)))
  apply disjIn
  intro f hf
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
  exact formLift (Q:=fun k => k<11 ∨ k=11)
    (within_clause ((List.all_eq_true.mp clause_table_ok) _ hc)) (fun k hk => by omega)

theorem close_locals {ls : List Nat} {f : Form} (bound : Nat)
    (hf : InForm (fun k => k<bound) f)
    {i : Nat} (hi : i ∈ (ls.foldr Form.ex f).freeVars) :
    i < bound ∧ i ∉ ls := by
  induction ls with
  | nil => exact ⟨hf i hi, by simp⟩
  | cons j js ih =>
    have hh : i ∈ (js.foldr Form.ex f).freeVars ∧ i ≠ j :=
      by simpa [Form.ex,Form.freeVars] using hi
    obtain ⟨k, h⟩ := ih hh.1
    exact ⟨k,by simp [hh.2,h]⟩

theorem ConPA_closed : ConPA.freeVars = [] := by
  have hg : ∀ a ∈ (gP bottom).args, InTerm (fun k => k<11) (shift 12 a) := by
    intro a ha
    obtain rfl : a = bottom := List.mem_singleton.mp ha
    apply shiftIn
    intro k hk
    have he : bottom.vars = [] := rfl
    rw [he] at hk
    exact False.elim (by simpa using hk)
  have hf : InForm (fun k => k<11) (Form.and allRows (row (.var 0) (gP bottom))) :=
    andIn within_all_rows (within_row_core hg (fun _ _ _ => by omega) (varIn (by decide)))
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨lt, hn⟩ := close_locals 11 hf hi
  exact hn (List.mem_range.mpr lt)

#print axioms ConPA_closed

end StairCore.ObjectCon
