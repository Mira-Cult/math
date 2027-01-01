import OrdinalAnalysis.FiniteConflictDeadline

/-! Countdown extensions preserve the finite conflict well-foundedness
obligations but change the exact unit of measured prefix length. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.FiniteConflict

/-- Insert k-1 successful idle tests between each original test.
The counted step unit changes, even though finite failure existence does not. -/
def delayedTest (k : Nat) (test : Nat → Nat → Bool) (e i : Nat) : Bool :=
  if (i+1)%k=0 then test e ((i+1)/k-1) else true

theorem delayedFailure (k : Nat) (hk : 0<k) (test : Nat → Nat → Bool) (e n : Nat) :
    (∃ i, i<n ∧ delayedTest k test e i=false) ↔
      ∃ j, j<n/k ∧ test e j=false := by
  constructor
  · rintro ⟨i,hi,hf⟩
    unfold delayedTest at hf
    split at hf
    next hm =>
      have eq : k*((i+1)/k)=i+1 := by
        have h := Nat.mod_add_div (i+1) k
        simpa [hm] using h
      have pos : 0<(i+1)/k := by
        by_cases hn : (i+1)/k=0
        · simp [hn] at eq
        · exact Nat.pos_of_ne_zero hn
      have le : (i+1)/k ≤ n/k := by
        apply (Nat.le_div_iff_mul_le hk).mpr
        rw [Nat.mul_comm,eq]
        omega
      exact ⟨(i+1)/k-1,by omega,hf⟩
    next => contradiction
  · rintro ⟨j,hj,hf⟩
    have pos : 0<k*(j+1) := Nat.mul_pos hk (by omega)
    have le : k*(j+1)≤n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hk).mp (by omega)
    let i:=k*(j+1)-1
    have eq : i+1=k*(j+1) := by dsimp [i]; omega
    refine ⟨i,by omega,?_⟩
    unfold delayedTest
    rw [eq,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hk]
    simpa using hf

def scaleDeadline (k : Nat) (t : Deadline) : Deadline :=
  t.map (fun n => k*n)

theorem ready_scale (k : Nat) (hk : 0<k) (t : Deadline) (n : Nat) :
    readyAt (scaleDeadline k t) n ↔ readyAt t (n/k) := by
  cases t with
  | none => simp [scaleDeadline,readyAt]
  | some j =>
    simp [scaleDeadline,readyAt]
    rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm j k]

theorem delayPreservesSettled (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (k : Nat) (hk : 0<k) (n : Nat) :
    settledCheck edges (delayedTest k test) n=true ↔
      settledCheck edges test (n/k)=true := by
  rw [settledCheck_exact,settledCheck_exact]
  simp only [delayedFailure k hk]

/-- Exact prefix length multiplies by k, including nontermination and
zero-edge settlement. This is a metric obstruction, not a change of
logical strength. -/
theorem delayScalesPrefix (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (k : Nat) (hk : 0<k) :
    leastPrefix edges (delayedTest k test) = scaleDeadline k (leastPrefix edges test) := by
  apply deadline_ext
  intro n
  rw [ready_scale k hk,leastPrefix_exact,leastPrefix_exact,delayPreservesSettled edges test k hk]

universe u

/-- Genuine countdown extension. The countdown has k+1 stages, and
each original edge is replaced by exactly k+1 edges. -/
def delayRelation {A : Type u} (k : Nat) (R : A → A → Prop)
    (x y : A × Fin (k+1)) : Prop :=
  (x.1=y.1 ∧ x.2.val+1=y.2.val) ∨
  (x.2.val=k ∧ y.2.val=0 ∧ R x.1 y.1)

theorem delayRelation_wf {A : Type u} (k : Nat) (R : A → A → Prop)
    (wf : WellFounded R) : WellFounded (delayRelation k R) := by
  have countWF : WellFounded (fun a b : Fin (k+1) => a.val<b.val) :=
    InvImage.wf Fin.val Nat.lt_wfRel.wf
  have lexWF : WellFounded (Prod.Lex R (fun a b : Fin (k+1) => a.val<b.val)) :=
    (Prod.lex ⟨R,wf⟩ ⟨_,countWF⟩).wf
  apply Subrelation.wf (r:=Prod.Lex R _) _ lexWF
  intro x y h
  rw [Prod.lex_def]
  rcases h with ⟨he,hc⟩|⟨_,_,hr⟩
  · exact Or.inr ⟨he,by omega⟩
  · exact Or.inl hr

theorem zeroPath {A : Type u} (k : Nat) (R : A → A → Prop) (a : A)
    (i : Fin (k+1)) :
    i.val=0 ∨ Relation.TransGen (delayRelation k R) (a,⟨0,by omega⟩) (a,i) := by
  have aux : ∀ n (j : Fin (k+1)), j.val=n →
      j.val=0 ∨ Relation.TransGen (delayRelation k R) (a,⟨0,by omega⟩) (a,j) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j he
      by_cases h0 : j.val=0
      · exact Or.inl h0
      · let p : Fin (k+1) := ⟨j.val-1,by have := j.isLt; omega⟩
        have hl : p.val<n := by dsimp [p]; omega
        have edge : delayRelation k R (a,p) (a,j) := Or.inl ⟨rfl,by dsimp [p]; omega⟩
        apply Or.inr
        rcases ih p.val hl p rfl with hz|hp
        · have eq : p=⟨0,by omega⟩ := Fin.ext hz
          rw [eq] at edge
          exact Relation.TransGen.single edge
        · exact Relation.TransGen.trans hp (Relation.TransGen.single edge)
  exact aux i.val i rfl

theorem delayRelation_wf_iff {A : Type u} (k : Nat) (R : A → A → Prop) :
    WellFounded (delayRelation k R) ↔ WellFounded R := by
  constructor
  · intro wf
    let top : A → A × Fin (k+1) := fun a => (a,Fin.last k)
    apply Subrelation.wf (r:=InvImage (Relation.TransGen (delayRelation k R)) top) _
      (InvImage.wf top wf.transGen)
    intro a b hr
    change Relation.TransGen (delayRelation k R) (top a) (top b)
    have paid : delayRelation k R (top a) (b,⟨0,by omega⟩) :=
      Or.inr ⟨rfl,rfl,hr⟩
    rcases zeroPath k R b (Fin.last k) with hz|hp
    · have eq : (Fin.last k)=⟨0,by omega⟩ := Fin.ext hz
      change Relation.TransGen (delayRelation k R) (top a) (b,Fin.last k)
      rw [eq]
      exact Relation.TransGen.single paid
    · exact Relation.TransGen.trans (Relation.TransGen.single paid) hp
  · exact delayRelation_wf k R

/-- Every nonempty intersection receives exactly the same countdown
extension. This preserves the actual finite conflict WF obligations. -/
theorem delayIntersection {A : Type u} (k : Nat) (R : Nat → A → A → Prop)
    (H : List Nat) (hne : H ≠ []) (x y : A × Fin (k+1)) :
    (∀ e, e∈H → delayRelation k (R e) x y) ↔
      delayRelation k (fun a b => ∀ e,e∈H → R e a b) x y := by
  constructor
  · intro all
    by_cases idle : x.1=y.1 ∧ x.2.val+1=y.2.val
    · exact Or.inl idle
    · apply Or.inr
      obtain ⟨e,he⟩ : ∃ e,e∈H := by
        cases H with
        | nil => exact False.elim (hne rfl)
        | cons e H => exact ⟨e,by simp⟩
      have h := (all e he).resolve_left idle
      exact ⟨h.1,h.2.1,fun j hj => ((all j hj).resolve_left idle).2.2⟩
  · rintro (idle|⟨hx,hy,all⟩) e he
    · exact Or.inl idle
    · exact Or.inr ⟨hx,hy,all e he⟩

/-- The actual stretched stream, starting at the full countdown. -/
def delayStream {A : Type u} (k : Nat) (f : Nat → A) (n : Nat) : A × Fin (k+1) :=
  (f (n/(k+1)),⟨k-n%(k+1),by omega⟩)

theorem delayedStreamEdge {A : Type u} (k : Nat) (R : A → A → Prop)
    (f : Nat → A) (n : Nat) :
    delayRelation k R (delayStream k f (n+1)) (delayStream k f n) ↔
      (n+1)%(k+1) ≠ 0 ∨
        R (f ((n+1)/(k+1))) (f ((n+1)/(k+1)-1)) := by
  cases k with
  | zero => simp [delayRelation,delayStream,Nat.mod_one]
  | succ k =>
    let p:=k+2
    have hp : 0<p := by dsimp [p]; omega
    have h1 : 1<p := by dsimp [p]; omega
    have modlt : n%p<p := Nat.mod_lt n hp
    have mod1 : 1%p=1 := Nat.mod_eq_of_lt h1
    have div1 : 1/p=0 := Nat.div_eq_of_lt h1
    have addMod := Nat.add_mod n 1 p
    rw [mod1] at addMod
    have addDiv := Nat.add_div (a:=n) (b:=1) (c:=p) hp
    rw [mod1,div1,Nat.add_zero] at addDiv
    change ((f ((n+1)/p)=f (n/p) ∧ (k+1-(n+1)%p)+1=k+1-n%p) ∨
        (k+1-(n+1)%p=k+1 ∧ k+1-n%p=0 ∧ R (f ((n+1)/p)) (f (n/p)))) ↔
      (n+1)%p≠0 ∨ R (f ((n+1)/p)) (f ((n+1)/p-1))
    by_cases h : n%p+1=p
    · have em : (n+1)%p=0 := by rw [addMod,h,Nat.mod_self]
      have ed : (n+1)/p=n/p+1 := by rw [addDiv,h]; simp
      have old : k+1-n%p=0 := by dsimp [p] at h ⊢; omega
      rw [em,ed,old]
      simp
    · have lt : n%p+1<p := by omega
      have em : (n+1)%p=n%p+1 := by rw [addMod,Nat.mod_eq_of_lt lt]
      have ed : (n+1)/p=n/p := by rw [addDiv]; simp [show ¬ p≤n%p+1 from by omega]
      have c : k+1-(n%p+1)+1=k+1-n%p := by dsimp [p] at lt; omega
      rw [em,ed,c]
      simp

theorem delayedTestRelation {A : Type u} (k : Nat) (R : Nat → A → A → Prop)
    (f : Nat → A) (test : Nat → Nat → Bool)
    (exact : ∀ e n, test e n=true ↔ R e (f (n+1)) (f n))
    (e n : Nat) :
    delayedTest (k+1) test e n=true ↔
      delayRelation k (R e) (delayStream k f (n+1)) (delayStream k f n) := by
  rw [delayedStreamEdge]
  unfold delayedTest
  split
  next h =>
    have pos : 0<(n+1)/(k+1) := by
      have en := Nat.mod_add_div (n+1) (k+1)
      rw [h,Nat.zero_add] at en
      by_cases hz : (n+1)/(k+1)=0
      · rw [hz,Nat.mul_zero] at en
        omega
      · exact Nat.pos_of_ne_zero hz
    rw [exact]
    have eq : (n+1)/(k+1)-1+1=(n+1)/(k+1) := by omega
    rw [eq]
    simp [h]
  next h => simp [h]

private theorem notWFOfLoop {A : Type u} (R : A → A → Prop) (a : A)
    (ha : R a a) : ¬ WellFounded R := by
  intro wf
  have bad : ∀ a, Acc R a → R a a → False := by
    intro a acc
    induction acc with
    | intro x _ ih =>
      intro h
      exact ih x h h
  exact bad a (wf.apply a) ha

/-- Complete WF equivalence even for an empty hitting list, as long
as the original carrier is inhabited (as in numerical streams). -/
theorem delayIntersectionWF {A : Type u} [Nonempty A] (k : Nat)
    (R : Nat → A → A → Prop) (H : List Nat) :
    WellFounded (fun x y : A × Fin (k+1) => ∀ e, e∈H → delayRelation k (R e) x y) ↔
      WellFounded (fun x y : A => ∀ e, e∈H → R e x y) := by
  cases H with
  | nil =>
    obtain ⟨a⟩ := ‹Nonempty A›
    have hn : ¬ WellFounded (fun x y : A × Fin (k+1) => ∀ e, e∈([] : List Nat) →
        delayRelation k (R e) x y) :=
      notWFOfLoop _ (a,Fin.last k) (by simp)
    have ho : ¬ WellFounded (fun x y : A => ∀ e, e∈([] : List Nat) → R e x y) :=
      notWFOfLoop _ a (by simp)
    exact ⟨fun h=>False.elim (hn h),fun h=>False.elim (ho h)⟩
  | cons a H =>
    have eq : (fun x y : A × Fin (k+1) => ∀ e, e∈a::H → delayRelation k (R e) x y) =
        delayRelation k (fun x y : A => ∀ e, e∈a::H → R e x y) := by
      funext x y
      exact propext (delayIntersection k R (a::H) (by simp) x y)
    rw [eq,delayRelation_wf_iff]

theorem delayAllIntersectionsWF {A : Type u} [Nonempty A] (k : Nat)
    (R : Nat → A → A → Prop) (edges : List (List Nat)) :
    (∀ H, H∈hittingLists edges →
      WellFounded (fun x y : A × Fin (k+1) => ∀ e, e∈H → delayRelation k (R e) x y)) ↔
    (∀ H, H∈hittingLists edges →
      WellFounded (fun x y : A => ∀ e, e∈H → R e x y)) := by
  constructor
  · intro h H hH; exact (delayIntersectionWF k R H).mp (h H hH)
  · intro h H hH; exact (delayIntersectionWF k R H).mpr (h H hH)

end OrdinalAnalysis.FiniteConflict

#print axioms OrdinalAnalysis.FiniteConflict.delayScalesPrefix
#print axioms OrdinalAnalysis.FiniteConflict.delayRelation_wf_iff
#print axioms OrdinalAnalysis.FiniteConflict.delayIntersection
#print axioms OrdinalAnalysis.FiniteConflict.delayedTestRelation

#print axioms OrdinalAnalysis.FiniteConflict.delayAllIntersectionsWF
