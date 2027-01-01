import ClockSmallInvariant
set_option autoImplicit false
namespace NativeQuery.ClockSmallInvariant
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation NativeQuery.ClockNumericErase
noncomputable section

def boundedOp : I → Prop
 | .launch | .loop .. => False
 | _ => True

def boundedHead : S → Prop
 | .run _ (o::_) => boundedOp o
 | _ => True

theorem opBounded {d : Nat} {o : I} (h : OpGood d o) : boundedOp o := by cases h <;> trivial
theorem stateBounded {d : Nat} {s : S} (h : StateGood d s) : boundedHead s := by
  cases h with
  | blocked => trivial
  | run hx hk =>
    rename_i x k
    cases k with
    | nil => trivial
    | cons o k => exact opBounded (hk _ List.mem_cons_self)
  | _ => trivial

theorem boundedEraseOp (o : I) (h : boundedOp o) : boundedOp (eraseOp o) := by cases o <;> exact h
theorem boundedNonloop (o : I) (h : boundedOp o) : nonloop o := by cases o <;> trivial
theorem eraseBoundedHead (s : S) (hs : boundedHead s) : boundedHead (eraseState s) := by
  cases s with
  | blocked => trivial
  | run x k =>
    cases k with
    | nil => trivial
    | cons o k => exact boundedEraseOp o hs

theorem digitErase (o : I) (a : Nat) : canonicalDigit (eraseOp o) a=canonicalDigit o a := by
  cases o <;> rfl

theorem wireReps (g d w z : Nat) (r : Bool) (x : V) (k : List I) :
    ∀ a, ∃ b < g+4,
      step (clock g d) x k a (.wire w z r)=step (clock g d) x k b (.wire w z r) := by
  intro a
  cases w with
  | zero =>
    cases a with
    | zero => exact ⟨0,by omega,rfl⟩
    | succ u =>
      refine ⟨u%(g+1)+1,by have h : u%(g+1)<g+1:=Nat.mod_lt u (by omega); omega,?_⟩
      simp [step,clock]
  | succ w =>
    rcases a with _|_|_|u
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨1,by omega,rfl⟩
    · exact ⟨2,by omega,rfl⟩
    · refine ⟨u%(g+1)+3,by have h : u%(g+1)<g+1:=Nat.mod_lt u (by omega); omega,?_⟩
      simp [step,clock]

theorem canonicalReps (g d : Nat) (x : V) (k : List I) (o : I) (h : boundedOp o) :
    ∃ n, ∀ a, ∃ b<n, step (clock g d) x k (canonicalDigit o a) o = step (clock g d) x k b o := by
  cases o with
  | launch => exact False.elim h
  | loop => exact False.elim h
  | build p l => exact ⟨5*l.length+5,buildReps g d p x l k⟩
  | wire w z r => exact ⟨g+4,wireReps g d w z r x k⟩
  | _ => exact ⟨1,fun a => ⟨0,by decide,rfl⟩⟩

def UniformBound (g d : Nat) (t : S) (n : Nat) :=
  ∀ s, StateGood d s → eraseState s=t → HeightLe (clock g d) n s

theorem uniformMono {g d : Nat} {t : S} {n m : Nat}
    (h : UniformBound g d t n) (hm : n≤m) : UniformBound g d t m :=
  fun s hs he=> heightMono (h s hs he) hm

theorem uniformRoster (g d : Nat) (f : Nat→S) (n : Nat)
    (h : ∀ i<n,∃ k, UniformBound g d (f i) k) :
    ∃ k, ∀ i<n, UniformBound g d (f i) k := by
  induction n with
  | zero => exact ⟨0,fun i hi=>False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩:=ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))
    obtain ⟨b,hb⟩:=h n (Nat.lt_succ_self _)
    refine ⟨max a b, fun i hi=>?_⟩
    by_cases e:i=n
    · subst i; exact uniformMono hb (le_max_right _ _)
    · exact uniformMono (ha i (by omega)) (le_max_left _ _)

theorem uniformFinite (g d : Nat) (hd : 1≤d) (hd' : d≤3) (t : S)
    (ht : Acc (Edge (clock g d)) t) : ∃ n, UniformBound g d t n := by
  induction ht with
  | intro t hall ih =>
    cases t with
    | blocked =>
      refine ⟨0,fun s hs he=>?_⟩
      cases s with
      | blocked => trivial
      | run x k => contradiction
    | run x k =>
      cases k with
      | nil =>
        refine ⟨0,fun s hs he=>?_⟩
        cases s with
        | blocked => contradiction
        | run y l =>
          cases l with
          | nil => trivial
          | cons o l => simp [eraseState] at he
      | cons o k =>
        by_cases hex : ∃ s,StateGood d s ∧ eraseState s=.run x (o::k)
        · obtain ⟨s,hs,he⟩:=hex
          have hb := eraseBoundedHead s (stateBounded hs)
          rw [he] at hb
          obtain ⟨n,hn⟩ := canonicalReps g d x k o hb
          obtain ⟨m,hm⟩ := uniformRoster g d (fun a=>step (clock g d) x k a o) n
            (fun a _ => ih _ (.move x k o a))
          refine ⟨m+1,fun s hs he=>?_⟩
          cases s with
          | blocked => contradiction
          | run y l =>
            cases l with
            | nil => simp [eraseState] at he
            | cons q l =>
              simp only [eraseState,List.map_cons,State.run.injEq,List.cons.injEq] at he
              obtain ⟨rfl,rfl,rfl⟩:=he
              intro a
              obtain ⟨b,hb,eb⟩:=hn a
              apply hm b hb
              · exact stepGood g d hd hd' y l q a hs
              · rw [stepErase g d y l q a (boundedNonloop q (stateBounded hs)),←digitErase q a,eb]
        · exact ⟨0,fun s hs he=> False.elim (hex ⟨s,hs,he⟩)⟩

theorem widthSmallExact (g d : Nat) (hd : 1≤d) (hd' : d≤3) (full : Bool) :
    rank (cap g d full) = Ordinal.omega0 := by
  apply le_antisymm _ (omega_le_cap g d full)
  let h : Acc (Edge (clock g d)) (.run .dot [.launch]) := accessible (clockStops g d)
  change rank (branch (fun op => full || prompt op) (.run .dot [.launch]) h) ≤ _
  rw [unfoldBranch _ _ _ _ h,ite_eq_left (by simp [prompt])]
  apply Ordinal.iSup_le
  intro a
  let s : S := .run .dot [.build a [wrap d .dot],.observe]
  have hc : Acc (Edge (clock g d)) s := h.inv (.move .dot [] .launch a)
  have hs : StateGood d s := by
    apply normal (.dot _)
    apply stackCons
    · apply OpGood.build
      intro y hy; obtain rfl := List.mem_singleton.mp hy; exact goodWrap (.dot _)
    · apply stackCons .observe
      intro y hy; simp at hy
  have he : eraseState s=s := by simp [s,eraseState,erase,eraseOp,wrap]
  obtain ⟨n,hn⟩ := uniformFinite g d hd hd' s hc
  exact Order.add_one_le_iff.mpr (rankFinite full s hc ⟨n,hn s hs he⟩)

theorem widthAtMostThreeExact (g d : Nat) (hd : d≤3) (full : Bool) :
    rank (cap g d full) = Ordinal.omega0 := by
  cases d with
  | zero => exact widthZeroExact g full
  | succ d => exact widthSmallExact g (d+1) (by omega) hd full

#print axioms uniformFinite
#print axioms widthSmallExact
#print axioms widthAtMostThreeExact
end
end NativeQuery.ClockSmallInvariant
