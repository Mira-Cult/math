import PAPullback
/-! Standard arithmetic semantics of the guarded pullback. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Pull
open Aperture.Bridge Aperture.Code PALogic.PATrace
open Remap Code
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

def testAt (f : PR 1) : PR 3 := eqIf (.proj 0) (one f (.proj 2)) (inc .zero) .zero

theorem decodes (f : PR 1) (i j k : Nat) :
    tri (testAt f) i j k ≠ 0 ↔ i = unary f k := by
  unfold testAt tri
  rw [runEq,runOne,runInc]
  change (if i = unary f k then 1 else 0) ≠ 0 ↔ _
  split <;> simp_all

abbrev TrueForm : PA.Form := .eq .zero .zero

variable (f : PR 1) (e : PA.Form) (hf : ∀ i ∈ e.freeVars, i=64 ∨ i=65)
  (hg : ∀ n t, (∀ i ∈ t.vars, i < 64) → PA.SafeSubst n t e)

def frame : Ports where
  rel j := match j with
    | .axis => e
    | .cone => shift (eval3 (testAt f))
    | _ => TrueForm
  ordinary := false
  fresh n l j s := by
    cases j
    · have := hf n s; omega
    · contradiction
    · obtain ⟨i,_,w⟩ := shift_support _ _ s
      omega
    · contradiction
  clean n t h j := by
    cases j
    · exact hg n t h
    · trivial
    · exact shift_safe _ n t h
    · trivial

theorem frameFree (j : Pin) (i : Nat) (v : i ∈ ((frame f e hf hg).rel j).freeVars) :
    i = 64 ∨ i = 65 ∨ i = 66 := by
  cases j
  · exact (hf i v).imp_right Or.inl
  · contradiction
  · obtain ⟨j,u,w⟩ := shift_support (eval3 (testAt f)) i v
    have := eval3_free u; omega
  · contradiction

private theorem replPin {u v w i} (j : Pin)
    (h : i ∈ (base (frame f e hf hg) j u v w).freeVars) :
    i ∈ u.vars ∨ i ∈ v.vars ∨ i ∈ w.vars := by
  unfold base at h
  split at h
  · simp only [PA.Form.freeVars,List.mem_append] at h
    exact h.imp_right Or.inl
  simp [Port,PA.Form.ex,PA.Form.and,PA.Form.freeVars,Term.vars] at h
  by_cases a : i ∈ ((frame f e hf hg).rel j).freeVars
  · have := frameFree f e hf hg j i a; grind
  grind

private theorem replUses {i} (p : F)
    (h : i ∈ (forget (p.read (frame f e hf hg))).freeVars) : p.uses i = true := by
  induction p with
  | pin j t u v =>
    simp only [F.read,forget_lift] at h
    simpa [F.uses,or_assoc] using replPin f e hf hg j h
  | probe | eq | lt =>
    simp [F.read,forget,PA.Form.freeVars,Term.vars] at h
    simp [F.uses,h]
  | arr p q a b =>
    simp only [F.read,forget,PA.Form.freeVars,List.mem_append] at h
    simpa only [F.uses,Bool.or_eq_true] using h.imp a b
  | no p a => exact a h
  | all x p a =>
    simp [F.read,forget,PA.Form.freeVars] at h
    simp [F.uses,Ne.symm h.2]; exact a (by simpa using h.1)

theorem frameClosed (i : Nat)
    (h : i ∈ (edge (frame f e hf hg)).freeVars) : i=0 ∨ i=1 := by
  have v := replUses f e hf hg (Link (V 0) (V 1)) h
  by_cases u : i < 10
  · have aux : ∀ k : Fin 10, (Link (V 0) (V 1)).uses k.val = true → k.val = 0 ∨ k.val = 1 := by decide
    exact aux ⟨i,u⟩ v
  · have b (j : Nat) (h : j≤9) : i ≠ j := by omega
    simp [Link,Echo,Push,Landing,Drop,C,B,Axis,F.some,F.yes,F.uses,V,Term.vars,
      b 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),b 6 (by decide),
      b 9 (by decide)] at v


def here (ρ : Env) (p : F) :=
  (forget (p.read (frame f e hf hg))).holds ρ

theorem readsC (ρ : Env) (i j k : Nat) (l : i < 64) (m : j < 64) (n : k < 64) :
    here f e hf hg ρ (C (V i) (V j) (V k)) ↔ ρ i = unary f (ρ k) := by
  rw [here,F.read,forget_lift]
  change (Port (V i) (V j) (V k) (shift (eval3 (testAt f)))).holds ρ ↔ _
  rw [at_port,decodes]
  all_goals simp [F.low,Term.vars,Term.eval,l,m,n]

theorem readsA (r : PR 2) (h : ∀ η, e.holds η ↔ Old r (η 64) (η 65))
    (ρ : Env) (i j : Nat) (l : i < 64) (m : j < 64) :
    here f e hf hg ρ (Axis (V i) (V j)) ↔ Old r (ρ i) (ρ j) := by
  change (forget (lift (Port (V i) (V j) .zero e))).holds ρ ↔ _
  rw [forget_lift]
  have eq : (Port (V i) (V j) .zero e).holds ρ ↔
      (Port (V i) (V j) .zero (shift (eval3 (table r)))).holds ρ := by
    simp only [Port,ex_holds,and_holds,h,shift_ok,eval3_ok,evalTable]
    rfl
  rw [eq,at_port,evalTable]
  all_goals simp [F.low,Term.vars,Term.eval,l,m,Old]

theorem readsB (ρ : Env) (i : Nat) (l : i < 64) :
    here f e hf hg ρ (B (V i) (V i)) := by
  change (forget (lift (Port (V i) (V i) .zero TrueForm))).holds ρ
  rw [forget_lift]
  have b : F.low (V i) = true := by simp [F.low,Term.vars,l]
  simp only [Port,ex_holds,and_holds,TrueForm,PA.Form.holds,low_eval _ b]
  exact ⟨ρ i,ρ i,0,rfl,rfl,rfl,trivial⟩

theorem check (r : PR 2) (h : ∀ η, e.holds η ↔ Old r (η 64) (η 65)) (ρ : Env) :
    (edge (frame f e hf hg)).holds ρ ↔ Old r (unary f (ρ 0)) (unary f (ρ 1)) := by
  let A := frame f e hf hg
  let u := here f e hf hg
  have all (σ : Env) i p : u σ (.all i p) ↔ ∀ n, u (σ.update i n) p := Iff.rfl
  have ex (σ : Env) i p : u σ (.some i p) ↔ ∃ n, u (σ.update i n) p := ex_holds _ _ _
  have yes (σ : Env) p q : u σ (.yes p q) ↔ u σ p ∧ u σ q := and_holds _ _ _
  have arr (σ : Env) p q : u σ (.arr p q) ↔ (u σ p → u σ q) := Iff.rfl
  change u ρ (Link (V 0) (V 1)) ↔ _
  simp only [Link,Echo,Landing,Push,Drop,yes,all,ex,arr]
  simp only [u,readsB _ _ _ _ _ 9 (by decide),
    readsC _ _ _ _ _ 6 0 0 (by decide) (by decide) (by decide),
    readsC _ _ _ _ _ 2 3 1 (by decide) (by decide) (by decide),
    readsA _ _ _ _ r h _ 6 2 (by decide) (by decide)]
  simp [Env.update]

abbrev empty (f : PR 1) : Ports :=
  frame f TrueForm (by intro i h; contradiction) (fun _ _ _ => trivial)

def slack (f : PR 1) :=
  67 + max (scope (box (empty f) 20)) (scope (box (empty f) 21))

theorem spare : 66 < slack f := Nat.le_add_right _ _

def connect (s : Record) : Ports :=
  frame f (peg (slack f) s.e) (pegClean _ s.named) (pegSafe s.lifted (spare f))

theorem good (s : Record) : Ready (connect f s) (slack f) s.e where
  lo := spare f
  mem := s.lifted
  free := s.named
  room := by
    change scope (box (empty f) 20) ≤ 67 + max _ _
    exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_add_left ..)
  next := by
    change scope (box (empty f) 21) ≤ 67 + max _ _
    exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_add_left ..)
  tap _ := rfl

def certificateFor (s : Record) : Cert (TI (edge (connect f s))) :=
  pull (good f s) s.proof

def compare (r : PR 2) : PR 2 := two r (one f (.proj 0)) (one f (.proj 1))

theorem runs (r : PR 2) (i j : Nat) :
    test (compare f r) i j = test r (unary f i) (unary f j) := by
  unfold test compare
  rw [runTwo,runOne,runOne]
  rfl

theorem relate (r : PR 2) (i j : Nat) :
    Old (compare f r) i j ↔ Old r (unary f i) (unary f j) := by
  unfold Old;rw [runs]

theorem named (s : Record) : Clean (edge (connect f s)) := frameClosed _ _ _ _

theorem equivalent (s : Record) (ρ : Env) :
    (edge (connect f s)).holds ρ ↔ Old (compare f s.r) (ρ 0) (ρ 1) := by
  rw [relate]
  exact check _ _ _ _ _ (fun η => (pegEval (spare f) η s.e).trans (s.agree _)) _

theorem raised (s : Record) : above 2 (edge (connect f s)) := by
  apply keepSorted _ _ _ (by decide)
  intro j
  cases j
  · have h (p : PA.Form) (e : above (slack f+2) p) : above 2 p := by
      induction p with
      | all _ _ i => exact ⟨Nat.le_trans (Nat.le_add_left ..) e.1,i e.2⟩
      | imp _ _ i j => exact ⟨i e.1,j e.2⟩
      | neg _ i => exact i e
      | _ => trivial
    exact h _ (highWire (slack f) 64 65 s.lifted)
  · trivial
  · exact chartSorted (eval3 (testAt f))
  · trivial

def inverse (s : Record) (inj : ∀ i j, unary f i = unary f j → i=j) : Record where
  r := compare f s.r
  law := {
    ne := fun i b => s.law.ne _ ((relate ..).mp b)
    trans := fun _ _ _ a b => (relate ..).mpr (s.law.trans ((relate ..).mp a) ((relate ..).mp b))
    order := by
      intro i j
      rw [relate,relate]
      exact (s.law.order _ _).imp_right (Or.imp_left (inj i j))
  }
  e := edge (connect f s)
  named := named f s
  lifted := raised f s
  agree := equivalent f s
  proof := certificateFor f s

#print axioms certificateFor
#print axioms equivalent
#print axioms inverse

end PALogic.Spec.PA.Unary.Fib.Pull
