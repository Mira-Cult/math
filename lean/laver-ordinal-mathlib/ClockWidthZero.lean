import ClockFiniteLower
set_option autoImplicit false
namespace NativeQuery.ClockFiniteLower
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.TreeOrdinalInterpretation
noncomputable section
abbrev S := State Nat Nat

def HeightLe (R : Rules Nat Nat) : Nat → S → Prop
 | _, .blocked => True
 | _, .run _ [] => True
 | 0, .run _ (_::_) => False
 | n+1, .run x (o::k) => ∀ a, HeightLe R n (step R x k a o)

def FiniteStops (R : Rules Nat Nat) (s : S) : Prop := ∃ n, HeightLe R n s

theorem heightSucc {R : Rules Nat Nat} {n : Nat} {s : S} (h : HeightLe R n s) :
    HeightLe R (n+1) s := by
  induction n generalizing s with
  | zero => cases s with
    | blocked => trivial
    | run x k =>
      cases k
      · trivial
      · exact False.elim h
  | succ n ih =>
    cases s with
    | blocked => trivial
    | run x k =>
      cases k with
      | nil => trivial
      | cons o k => exact fun a => ih (h a)

theorem heightMono {R : Rules Nat Nat} {n m : Nat} {s : S}
    (h : HeightLe R n s) (hm : n ≤ m) : HeightLe R m s := by
  induction hm with
  | refl => exact h
  | step _ ih => exact heightSucc ih

theorem finiteBlocked (R : Rules Nat Nat) : FiniteStops R .blocked := ⟨0,trivial⟩
theorem finiteDone (R : Rules Nat Nat) (x : Box Nat Nat) : FiniteStops R (.run x []) := ⟨0,trivial⟩

theorem finiteFamily {R : Rules Nat Nat} (f : Nat → S) (n : Nat)
    (h : ∀ i<n, FiniteStops R (f i)) : ∃ k, ∀ i<n, HeightLe R k (f i) := by
  induction n with
  | zero => exact ⟨0,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨b,hb⟩ := h n (Nat.lt_succ_self _)
    refine ⟨max a b,fun i hi => ?_⟩
    by_cases ei : i=n
    · subst i; exact heightMono hb (le_max_right _ _)
    · exact heightMono (ha i (by omega)) (le_max_left _ _)

theorem finiteNext {R : Rules Nat Nat} (x : Box Nat Nat) (k : List (Op Nat Nat))
    (o : Op Nat Nat) (n : Nat)
    (hreps : ∀ a, ∃ b<n, step R x k a o = step R x k b o)
    (h : ∀ a, FiniteStops R (step R x k a o)) :
    FiniteStops R (.run x (o::k)) := by
  obtain ⟨m,hm⟩ := finiteFamily (fun a=>step R x k a o) n (fun a _=>h a)
  refine ⟨m+1,fun a=>?_⟩
  obtain ⟨b,hb,e⟩ := hreps a
  rw [e]; exact hm b hb

theorem finitePrivate {R : Rules Nat Nat} (x : Box Nat Nat) (k : List (Op Nat Nat))
    (o : Op Nat Nat) (he : ∀ a, step R x k a o = step R x k 0 o)
    (h : FiniteStops R (step R x k 0 o)) : FiniteStops R (.run x (o::k)) := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+1,fun a => he a ▸ hm⟩

theorem rankBound {g d : Nat} (full : Bool) (s : S)
    (h : Acc (Edge (clock g d)) s) (n : Nat) (hn : HeightLe (clock g d) n s) :
    stateRank g d full s h ≤ (n : Ordinal.{0}) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | blocked => cases h; exact le_refl _
    | run x k =>
      cases k with
      | nil => cases h; exact le_refl _
      | cons o k => exact False.elim hn
  | succ n ih =>
    cases s with
    | blocked => cases h; exact bot_le
    | run x k =>
      cases k with
      | nil => cases h; exact bot_le
      | cons o k =>
        unfold stateRank
        rw [unfoldBranch]
        split
        · apply Ordinal.iSup_le
          intro a
          exact_mod_cast add_le_add (ih _ (h.inv (.move x k o a)) (hn a)) (le_refl (1 : Ordinal.{0}))
        · exact (ih _ (h.inv (.move x k o 0)) (hn 0)).trans (by exact_mod_cast Nat.le_succ n)

theorem rankFinite {g d : Nat} (full : Bool) (s : S)
    (h : Acc (Edge (clock g d)) s) (hf : FiniteStops (clock g d) s) :
    stateRank g d full s h < Ordinal.omega0 := by
  obtain ⟨n,hn⟩ := hf
  exact (rankBound full s h n hn).trans_lt (Ordinal.natCast_lt_omega0 n)

theorem buildReps (g d p : Nat) (x : Box Nat Nat) (l : List (Box Nat Nat)) (k : List (Op Nat Nat)) :
    ∀ a, ∃ b < 5*l.length+5,
      step (clock g d) x k a (.build p l) = step (clock g d) x k b (.build p l) := by
  intro a
  cases p with
  | zero =>
    cases l with
    | nil => exact ⟨0,by decide,rfl⟩
    | cons z l =>
      refine ⟨a % (l.length+1),by have h : a % (l.length+1) < l.length+1 := Nat.mod_lt a (by omega); simp only [List.length_cons]; omega,?_⟩
      simp [step,clock]
  | succ p =>
    rcases show a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 by omega with e|e|e|e|e
    · cases l with
      | nil =>
        refine ⟨0,by decide,?_⟩
        simp [step,clock,e,pick]
      | cons z l =>
        let b := a/5 % (l.length+1)
        have hb : b < l.length+1 := Nat.mod_lt _ (by omega)
        refine ⟨5*b,by simp; omega,?_⟩
        simp [step,clock,e,Nat.mul_mod_right,b]
    · exact ⟨1,by omega,by simp [step,clock,e]⟩
    · exact ⟨2,by omega,by simp [step,clock,e]⟩
    · exact ⟨3,by omega,by simp [step,clock,e]⟩
    · exact ⟨4,by omega,by simp [step,clock,e]⟩

def NoGate (x : Box Nat Nat) : Prop :=
  ∀ c i f, atom x ≠ some (c,i,.gate f)

theorem wrapNoGate (x : Box Nat Nat) (d : Nat) (h : NoGate x) : NoGate (wrap d x) := by
  intro c i f e
  unfold wrap at e
  simp only [atom] at e
  cases ha : atom x with
  | none => simp [ha] at e
  | some z =>
    obtain ⟨b,j,u⟩ := z
    simp [ha,Link.get] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact h b j f ha

theorem observeNoGate (g d : Nat) (x : Box Nat Nat) (k : List (Op Nat Nat)) (h : NoGate x) :
    FiniteStops (clock g d) (.run x (.observe::k)) := by
  apply finitePrivate
  · intro a; rfl
  · simp only [step,clock]
    cases ha : atom (wrap d x) with
    | none => exact finiteBlocked _
    | some z =>
      obtain ⟨c,i,u⟩ := z
      cases c <;> cases i <;> try exact finiteBlocked _
      cases u <;> try exact finiteBlocked _
      · exact finiteDone _ _
      · rename_i f; exact False.elim (wrapNoGate x d h 0 0 f ha)

theorem callZero (g : Nat) (x y : Box Nat Nat) (k : List (Op Nat Nat)) :
    FiniteStops (clock g 0) (.run x (.call (wrap 0 y)::k)) := by
  exact ⟨1,fun _=>trivial⟩

theorem unsealZero (g : Nat) (x : Box Nat Nat) (k : List (Op Nat Nat)) :
    FiniteStops (clock g 0) (.run x (.unseal::k)) := by
  exact ⟨2,fun _ _=>trivial⟩

theorem buildZeroFinite (g p : Nat) (x : Box Nat Nat) (l : List (Box Nat Nat))
    (k : List (Op Nat Nat)) (hp : ∀ y∈l, NoGate y)
    (post : ∀ y, NoGate y → FiniteStops (clock g 0) (.run y k)) :
    FiniteStops (clock g 0) (.run x (.build p l::k)) := by
  induction p generalizing x k with
  | zero =>
    apply finiteNext x k (.build 0 l) (5*l.length+5) (buildReps g 0 0 x l k)
    intro a
    simp only [step,clock,pick]
    cases e : l[a%l.length]? with
    | none => exact finiteBlocked _
    | some y => exact post y (hp y (List.mem_of_getElem? e))
  | succ p ih =>
    apply finiteNext x k (.build (p+1) l) (5*l.length+5) (buildReps g 0 (p+1) x l k)
    intro a
    simp only [step,clock]
    rcases show a%5 = 0 ∨ a%5 = 1 ∨ a%5 = 2 ∨ a%5 = 3 ∨ a%5 = 4 by omega with e|e|e|e|e <;> rw [e]
    · simp only [pick]
      cases e : l[a/5%l.length]? with
      | none => exact finiteBlocked _
      | some y => exact post y (hp y (List.mem_of_getElem? e))
    · exact post _ (wrapNoGate _ _ (by intro _ _ _ h; contradiction))
    · apply ih
      intro y _
      apply finitePrivate
      · intro a; rfl
      · apply ih
        intro z _
        exact callZero g z y k
    · apply ih
      intro y _
      exact unsealZero g y _
    · apply ih
      intro y _
      exact unsealZero g y _

theorem widthZeroExact (g : Nat) (full : Bool) : rank (cap g 0 full) = Ordinal.omega0 := by
  apply le_antisymm _ (omega_le_cap g 0 full)
  let h : Acc (Edge (clock g 0)) (.run .dot [.launch]) := accessible (clockStops g 0)
  change rank (branch (fun op => full || prompt op) (.run .dot [.launch]) h) ≤ _
  rw [unfoldBranch _ _ _ _ h]
  rw [ite_eq_left (by simp [prompt])]
  apply Ordinal.iSup_le
  intro a
  have hf : FiniteStops (clock g 0) (.run .dot [.build a [wrap 0 .dot],.observe]) := by
    apply buildZeroFinite
    · intro y hy
      obtain rfl:=List.mem_singleton.mp hy
      exact wrapNoGate _ _ (by intro _ _ _ e; simp [atom] at e)
    · intro y hy
      exact observeNoGate g 0 y [] hy
  have hr := rankFinite full _ (h.inv (.move .dot [] .launch a)) hf
  exact (Order.add_one_le_iff.mpr hr)

#print axioms buildReps
#print axioms rankBound
#print axioms buildZeroFinite
#print axioms widthZeroExact
end
end NativeQuery.ClockFiniteLower
