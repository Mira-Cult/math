import NearWarmLink
import NearNumericParents

namespace NearPackedReassembly
open Z2LexicalBM4Shadow NearPackedCut

def Rooted (H : Nat) (A : Matrix) : Prop :=
  (∃ tail, A = List.replicate H 0 :: List.replicate H 1 :: tail) ∧
  ∀ col ∈ A, col.length  ≤  H

theorem takeRooted {H : Nat} {A : Matrix} (R : Rooted H A) {k : Nat} (hk : 2  ≤  k) :
    Rooted H (A.take k) := by
  refine ⟨?_,?_⟩
  · obtain ⟨tail,e⟩ := R.1
    obtain ⟨n,ne⟩ : ∃ n, k=n+2 := ⟨k-2,by omega⟩
    exact ⟨tail.take n,by simp [e,ne,List.take_succ_cons]⟩
  · intro col hc
    exact R.2 col (List.mem_of_mem_take hc)

theorem popEq {A : Matrix} {H : Nat} (root : Rooted H A) (above : 2 < A.length)
    (none : topAt A (A.length-1)=none) :
    expand A 1 = A.take (A.length-1) := by
  have r := takeRooted root (show 2 ≤ A.length-1 by omega)
  have ones : List.replicate H 1 ∈ A.take (A.length-1) := by
    obtain ⟨tail,e⟩ := r.1
    rw [e]; simp
  rw [expand,none]
  exact NearParent.trim_of_ones _ H r.2 ones

theorem takeParents {A : Matrix} {k i r : Nat} (ik : i < k) (ia : i < A.length) :
    parent (A.take k) r i=parent A r i := by
  rw [LegacySeed.Raw.parentEq,LegacySeed.Raw.parentEq]
  apply YesMetaZFC.BMS.parent_eq_of_entry?_eq_below
  · simp [List.length_take]; omega
  · exact ia
  · intro d di row
    unfold YesMetaZFC.BMS.entry?
    rw [List.getElem?_take_of_lt (by omega)]

theorem topNoneIfNoParent {A : Matrix} {i : Nat}
    (no : ∀ r, parent A r i=none) : topAt A i=none := by
  have zero : ∀ n : Nat, greatestBelow (fun r => (parent A r i).isSome) n=none := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [greatestBelow,no n]; exact ih
  cases col : A[i]? with
  | none => simp [topAt,col]
  | some col => simp [topAt,col,zero]

/-- At most one type of source step is hidden in cleanup: an exact suffix
    of consecutive parentless one-column pops. -/
theorem popSuffix {A : Matrix} {H : Nat} (root : Rooted H A)
    (cut : Nat) (low : 2  ≤  cut) (hi : cut  ≤  A.length)
    (no : ∀ i, cut  ≤  i → i < A.length → ∀ r, parent A r i=none) :
    DropRun A (A.length-cut) (A.take cut) := by
  induction distance : A.length-cut using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases e : A.length=cut
    · have t : A.take cut=A := List.take_of_length_le (by omega)
      rw [t,show n=0 by omega]
      exact .stay _
    have gt : cut  <  A.length := by omega
    have above : 2 < A.length := by omega
    have none : topAt A (A.length-1)=none :=
      topNoneIfNoParent (no (A.length-1) (by omega) (by omega))
    have step := popEq root above none
    let B := A.take (A.length-1)
    have bl : B.length=A.length-1 := by simp [B,List.length_take]
    have endEq : B.take cut=A.take cut := by
      simp [B,List.take_take,Nat.min_eq_left (show cut ≤ A.length-1 by omega)]
    have p : B.length-cut < n := by omega
    have rootB := takeRooted root (show 2 ≤ A.length-1 by omega)
    have next := ih (B.length-cut) p (A:=B) rootB (by omega) (by
      intro i ci il r
      rw [show B=A.take (A.length-1) by rfl,takeParents (by omega) (by omega)]
      exact no i ci (by omega) r) rfl
    rw [endEq] at next
    have final : DropRun A ((B.length-cut)+1) (A.take cut) :=
      .pop above none (step.symm ▸ next)
    rwa [show B.length-cut+1=n by omega] at final

def PackedStop (B : Matrix) : Prop :=
  B.length=2 ∨ topAt B (B.length-1)≠none

theorem dropUnique {A B D : Matrix} {n k : Nat}
    (p : DropRun A n B) (q : DropRun A k D)
    (b : PackedStop B) (d : PackedStop D) : n=k ∧ B=D := by
  induction p generalizing k D with
  | stay A =>
    cases q with
    | stay _ => exact ⟨rfl,rfl⟩
    | pop hi po _ =>
      rcases b with width | top
      · omega
      · exact (top po).elim
  | pop hi po rest ih =>
    cases q with
    | stay _ =>
      rcases d with width | top
      · omega
      · exact (top po).elim
    | pop hi' po' q =>
      obtain ⟨e1,e2⟩ := ih q b d
      exact ⟨by omega,e2⟩

/-- Data supplied by the physical last-R search, read as facts about the
    SAME retained numeric source matrix. -/
structure LastLive (A : Matrix) (i : Nat) : Prop where
  nonroot : 1 ≤ i
  existsCol : i < A.length
  active : topAt A i≠none
  suffixDead : ∀ j, i < j → j < A.length → ∀ r, parent A r j=none

theorem packedCut {A : Matrix} {H i : Nat} (root : Rooted H A) (site : LastLive A i) :
    DropRun A (A.length-(i+1)) (A.take (i+1)) ∧
    (A.take (i+1)).length=i+1 ∧
    topAt (A.take (i+1)) i≠none := by
  have hk : i+1 ≤ A.length := by have := site.existsCol; omega
  have bl : (A.take (i+1)).length=i+1 := by simp [List.length_take,Nat.min_eq_left hk]
  refine ⟨popSuffix root (i+1) (by have := site.nonroot; omega)
    (by have := site.existsCol; omega) (fun j le hj => site.suffixDead j (by omega) hj),bl,?_⟩
  have col : (A.take (i+1))[i]? = A[i]? := List.getElem?_take_of_lt (by omega)
  have e (r : Nat) : parent (A.take (i+1)) r i = parent A r i :=
    takeParents (by omega) site.existsCol
  simpa [topAt,col,e] using (show topAt A i≠none from site.active)

/-- The scanner-selected cut and the canonical arithmetic grouped-pop
    endpoint are the same object, not merely the same width. -/
theorem matchCut {A B : Matrix} {H i k : Nat} (ro : Rooted H A) (site : LastLive A i)
    (drops : DropRun A k B) (stop : PackedStop B) :
    k=A.length-(i+1) ∧ B=A.take (i+1) := by
  obtain ⟨p,len,top⟩ := packedCut ro site
  have e : (A.take (i+1)).length-1=i := by omega
  exact dropUnique drops p stop (Or.inr (by rwa [e]))

/-- A genuine nonwarm cut reassembles as a nonempty source prefix ending
    in one stock [1] expansion. -/
theorem sourceGrow {A : Matrix} {H i : Nat} (ro : Rooted H A) (site : LastLive A i)
    (ordinary : 2 ≤ i) :
    NextLeg A (A.length-(i+1)+1) (expand (A.take (i+1)) 1) := by
  obtain ⟨p,len,top⟩ := packedCut ro site
  have e : (A.take (i+1)).length-1=i := by omega
  exact .grow p (by omega) (by rwa [e])

#print axioms matchCut
#print axioms sourceGrow
#print axioms popSuffix
end NearPackedReassembly
