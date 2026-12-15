import NearPackedCut
import Z2BM4.Source.Foundation.BMS.Lemma25

namespace NearNumericParents
open YesMetaZFC.BMS

/-- Exact equality of the greatest ancestors under an order-preserving
    incidence map; no comparison of numeric digits is used here. -/
theorem parentTransport (A B : BMSArray) (r z z' : Nat) (f : Nat → Nat)
    (mono : ∀ i j, i≤j → f i≤f j)
    (forth : ∀ i, isAncestor A r i z=true → isAncestor B r (f i) z'=true)
    (back : ∀ i', parent r B z'=some i' → ∃ i, isAncestor A r i z=true ∧ f i=i') :
    parent r B z' = (parent r A z).map f := by
  cases old : parent r A z with
  | none =>
    cases new : parent r B z' with
    | none => rfl
    | some j =>
      obtain ⟨i,a,_⟩ := back j new
      rw [isAncestor_eq_false_of_parent_none old] at a
      cases a
  | some i =>
    have hit := forth i (direct_parent_isAncestor old)
    cases new : parent r B z' with
    | none =>
      rw [isAncestor_eq_false_of_parent_none new] at hit
      cases hit
    | some j =>
      have ij : f i≤j := ancestor_le_parent new hit
      obtain ⟨k,a,b⟩ := back j new
      have leKI : k ≤ i := ancestor_le_parent old a
      have ji : j≤f i := by rw [← b]; exact mono k i leKI
      simp [Nat.le_antisymm ji ij]

def liftBinder (p b x : Nat) : Nat := if x<p then x else x+b

theorem liftBinderMono (p b : Nat) (i j : Nat) (ij : i≤j) :
    liftBinder p b i≤liftBinder p b j := by
  unfold liftBinder
  split <;> split <;> omega

namespace Copy
variable {A : ValidArray} (C : ExpansionContext A)

theorem laterNonfirst (r l : Nat) (positive : 0<l) (inside : l<C.blockLength) :
    parent r (A.expand 1).raw (C.copyPosition 1 l) =
      (parent r (A.expand 1).raw (C.copyPosition 0 l)).map
        (liftBinder C.parentColumn C.blockLength) := by
  have L := C.lemma25AtRow_all 1 r
  apply parentTransport _ _ _ _ _ _ (liftBinderMono _ _)
  · intro i hit
    by_cases g : i<C.parentColumn
    · rw [show liftBinder C.parentColumn C.blockLength i=i by simp [liftBinder,g]]
      exact (L.good_to_copy g inside) ▸ hit
    · have ilt := isAncestor_lt hit
      let j := i-C.parentColumn
      have jbound : j<C.blockLength := by
        simp [ExpansionContext.copyPosition,ExpansionContext.copyStart] at ilt
        omega
      have i0 : C.copyPosition 0 j=i := by
        simp [ExpansionContext.copyPosition,ExpansionContext.copyStart,j]; omega
      have i1 : C.copyPosition 1 j=liftBinder C.parentColumn C.blockLength i := by
        simp [ExpansionContext.copyPosition,ExpansionContext.copyStart,j,liftBinder,g]; omega
      rw [← i1,← L.inside_copy jbound inside,i0]
      exact hit
  · intro i hit
    rcases L.parent_locality positive inside hit with g | inCopy
    · refine ⟨i,?_,by simp [liftBinder,g]⟩
      rw [L.good_to_copy g inside]
      exact direct_parent_isAncestor hit
    · let j := i-C.copyStart 1
      have low := inCopy.1
      have high := inCopy.2
      have jbound : j<C.blockLength := by
        simp [ExpansionContext.copyStart] at low high
        simp [j,ExpansionContext.copyStart]
        omega
      have i1 : C.copyPosition 1 j=i := by
        simp [j,ExpansionContext.copyPosition]
        omega
      refine ⟨C.copyPosition 0 j,?_,?_⟩
      · rw [L.inside_copy jbound inside,i1]
        exact direct_parent_isAncestor hit
      · simp [liftBinder,ExpansionContext.copyPosition,ExpansionContext.copyStart]
        simp [ExpansionContext.copyStart] at low
        simp [j,ExpansionContext.copyStart]
        omega

theorem firstHigh (r : Nat) (above : C.maximalRow≤r) :
    parent r (A.expand 1).raw (C.copyPosition 1 0) =
      parent r (A.expand 1).raw (C.copyPosition 0 0) := by
  have L := C.lemma25AtRow_all 1 r
  have pos := C.blockLength_pos
  have z := parentTransport (A.expand 1).raw (A.expand 1).raw r
      (C.copyPosition 0 0) (C.copyPosition 1 0) id
      (fun _ _ h => h)
      (by
        intro i a
        have ilt := isAncestor_lt a
        change isAncestor (A.expand 1).raw r i (C.copyPosition 1 0)=true
        have ok : i<C.parentColumn := by
          simpa [ExpansionContext.copyPosition,ExpansionContext.copyStart] using ilt
        rw [← L.good_to_copy ok pos]
        exact a)
      (by
        intro i a
        have ok := C.parent_first_last_of_maximalRow_le_in_good above a
        refine ⟨i,?_,rfl⟩
        rw [L.good_to_copy ok pos]
        exact direct_parent_isAncestor a)
  simpa using z

theorem firstLow (r : Nat) (below : r<C.maximalRow) :
    parent r (A.expand 1).raw (C.copyPosition 1 0) = parent r A.raw C.lastIndex := by
  have L := C.lemma25AtRow_all 1 r
  have pp : isAncestor A.raw r C.parentColumn C.lastIndex=true :=
    isAncestor_of_lt_row below (direct_parent_isAncestor C.parent_eq)
  cases old : parent r A.raw C.lastIndex with
  | none =>
    rw [isAncestor_eq_false_of_parent_none old] at pp
    cases pp
  | some i =>
    have ip := ancestor_le_parent old pp
    have il := parent_some_lt old
    have x : C.parentColumn+(i-C.parentColumn)=i := by omega
    have width : i-C.parentColumn<C.blockLength := by
      unfold ExpansionContext.blockLength
      omega
    have transport (j : Nat) (pos : C.parentColumn≤j) (lt : j<C.lastIndex) :
        isAncestor A.raw r j C.lastIndex =
          isAncestor (A.expand 1).raw r j (C.copyPosition 1 0) := by
      have jl : j-C.parentColumn<C.blockLength := by
        unfold ExpansionContext.blockLength; omega
      have e := L.previous_to_next (by decide) below jl
      simpa [ExpansionContext.copyPosition,ExpansionContext.copyStart,
        show C.parentColumn+(j-C.parentColumn)=j by omega] using e
    have hit := direct_parent_isAncestor old
    rw [transport i ip il] at hit
    cases new : parent r (A.expand 1).raw (C.copyPosition 1 0) with
    | none =>
      rw [isAncestor_eq_false_of_parent_none new] at hit
      cases hit
    | some j =>
      have ij := ancestor_le_parent new hit
      have jp : C.parentColumn≤j := by omega
      have jl : j<C.lastIndex := by
        have e := parent_some_lt new
        have p := C.parentColumn_lt_lastIndex
        simp [ExpansionContext.copyPosition,ExpansionContext.copyStart,ExpansionContext.blockLength] at e
        omega
      have back := direct_parent_isAncestor new
      rw [← transport j jp jl] at back
      have ji := ancestor_le_parent old back
      exact congrArg some (Nat.le_antisymm ji ij)

end Copy

theorem trimParents (a : BMSArray) (r i : Nat) :
    parent r (trimZeroRows a) i = parent r a i := by
  by_cases hr : r<trimHeight a
  · exact parent_trimZeroRows_of_lt a hr i
  rw [parent_trimZeroRows_eq_none_of_le a (by omega : trimHeight a≤r)]
  cases e : parent r a i with
  | none => rfl
  | some p =>
    obtain ⟨l,v,_,vr,lt⟩ := parent_some_entry_lt e
    have hh := row_lt_trimHeight_of_entry?_eq_some_of_ne_zero vr (by omega)
    omega

namespace Copy
variable {A : ValidArray} (C : ExpansionContext A)

theorem kept (r i : Nat) (h : i<C.lastIndex) :
    parent r (A.expand 1).raw i=parent r A.raw i := by
  change parent r (trimZeroRows (expandRaw A.raw 1)) i=_
  rw [trimParents]
  exact C.parent_expandRaw_eq_of_lt_lastIndex 1 r h

theorem firstIndex : C.copyPosition 1 0=C.lastIndex := by
  have lt := C.parentColumn_lt_lastIndex
  simp [ExpansionContext.copyPosition,ExpansionContext.copyStart,ExpansionContext.blockLength]
  omega

/-- The new first body is the lower-row prefix of the true last body plus
    the surviving high-row suffix of the old pivot's parent sequence. -/
theorem firstParent (r : Nat) :
    parent r (A.expand 1).raw C.lastIndex =
      if r<C.maximalRow then parent r A.raw C.lastIndex else parent r A.raw C.parentColumn := by
  rw [← (firstIndex C)]
  by_cases h : r<C.maximalRow
  · simpa [h,(firstIndex C)] using (firstLow C) r h
  · have hh := (firstHigh C) r (by omega)
    have zero : C.copyPosition 0 0=C.parentColumn := by
      simp [ExpansionContext.copyPosition,ExpansionContext.copyStart]
    rw [zero,(kept C) r C.parentColumn C.parentColumn_lt_lastIndex] at hh
    simpa [h] using hh

theorem nextParent (r l : Nat) (pos : 0<l) (lt : l<C.blockLength) :
    parent r (A.expand 1).raw (C.lastIndex+l) =
      (parent r A.raw (C.parentColumn+l)).map (liftBinder C.parentColumn C.blockLength) := by
  have old : C.copyPosition 0 l = C.parentColumn+l := by
    simp [ExpansionContext.copyPosition,ExpansionContext.copyStart]
  have new : C.copyPosition 1 l = C.lastIndex+l := by
    have e := (firstIndex C)
    simp only [ExpansionContext.copyPosition,Nat.add_zero] at e ⊢
    rw [e]
  have k := C.parentColumn_lt_lastIndex
  have kl : C.parentColumn+l<C.lastIndex := by
    unfold ExpansionContext.blockLength at lt
    omega
  have t := (laterNonfirst C) r l pos lt
  rw [old,new,(kept C) r _ kl] at t
  exact t

/-- Exact ordered parent-coordinate equations for the ordinary numeric
    source, tied to the same imported expansion, not an isomorphic model. -/
theorem atCopiedRow (r : Nat) :
    (∀ i<C.lastIndex,
      Z2LexicalBM4Shadow.parent (Z2LexicalBM4Shadow.expand A.raw 1) r i =
      Z2LexicalBM4Shadow.parent A.raw r i) ∧
    (Z2LexicalBM4Shadow.parent (Z2LexicalBM4Shadow.expand A.raw 1) r C.lastIndex =
      if r<C.maximalRow then Z2LexicalBM4Shadow.parent A.raw r C.lastIndex
        else Z2LexicalBM4Shadow.parent A.raw r C.parentColumn) ∧
    (∀ l, 0<l → l<C.blockLength →
      Z2LexicalBM4Shadow.parent (Z2LexicalBM4Shadow.expand A.raw 1) r (C.lastIndex+l) =
      (Z2LexicalBM4Shadow.parent A.raw r (C.parentColumn+l)).map
        (liftBinder C.parentColumn C.blockLength)) := by
  rw [LegacySeed.Raw.expandEq,LegacySeed.Raw.parentEq,LegacySeed.Raw.parentEq]
  exact ⟨(kept C) r,(firstParent C) r,(nextParent C) r⟩

end Copy

theorem parentsEarlier (A : BMSArray) {z r s j : Nat}
    (before : r < s) (later : parent s A z = some j) :
    ∃ i, parent r A z = some i ∧ j ≤ i := by
  have edge := isAncestor_of_lt_row before (direct_parent_isAncestor later)
  cases earlier : parent r A z with
  | none =>
    rw [isAncestor_eq_false_of_parent_none earlier] at edge
    cases edge
  | some i => exact ⟨i,rfl,ancestor_le_parent earlier edge⟩

theorem noLaterParent (A : BMSArray) {z r s : Nat}
    (i : r ≤ s) (no : parent r A z = none) : parent s A z = none := by
  by_cases e : r=s
  · simpa [e] using no
  cases h : parent s A z with
  | none => rfl
  | some j =>
    obtain ⟨_,a,_⟩ := parentsEarlier A (r:=r) (s:=s) (by omega) h
    rw [no] at a
    cases a

/-- Finite ordered parent list, not an inverse numerical decoder. Once one
    row lacks a parent, all higher rows lack one. -/
def parentsFrom (A : BMSArray) (z r : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => match parent r A z with
    | none => []
    | some i => i :: parentsFrom A z (r+1) n

theorem getParents (A : BMSArray) (z r n i : Nat) (h : i<n) :
    (parentsFrom A z r n)[i]? = parent (r+i) A z := by
  induction n generalizing r i with
  | zero => omega
  | succ n ih =>
    cases e : parent r A z with
    | none =>
      rw [parentsFrom,e,noLaterParent A (by omega) e]
      simp
    | some q =>
      cases i with
      | zero => simp [parentsFrom,e]
      | succ i =>
        simp only [parentsFrom,e,List.getElem?_cons_succ]
        rw [ih (r+1) i (by omega),show r+1+i=r+(i+1) by omega]

theorem parentsBound (A : BMSArray) (z r n : Nat) :
    (parentsFrom A z r n).length ≤ n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases e : parent r A z <;> simp [parentsFrom,e,ih]

theorem parentsFull (A : BMSArray) (z r n : Nat)
    (hits : ∀ i<n, (parent (r+i) A z).isSome=true) :
    (parentsFrom A z r n).length=n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have h := hits 0 (by omega)
    simp at h
    cases e : parent r A z with
    | none => simp [e] at h
    | some q =>
      simp only [parentsFrom,e,List.length_cons,Nat.add_right_cancel_iff]
      exact ih (r+1) (fun i hi => by
        rw [show r+1+i=r+(i+1) by omega]
        exact hits (i+1) (by omega))

namespace Copy
variable {A : ValidArray} (C : ExpansionContext A)

theorem spliceList (H : Nat) (bound : C.maximalRow≤H) :
    parentsFrom (A.expand 1).raw C.lastIndex 0 H =
      parentsFrom A.raw C.lastIndex 0 C.maximalRow ++
        parentsFrom A.raw C.parentColumn C.maximalRow (H-C.maximalRow) := by
  let m := C.maximalRow
  let first := parentsFrom A.raw C.lastIndex 0 m
  let rest := parentsFrom A.raw C.parentColumn m (H-m)
  have firstLen : first.length=m := parentsFull _ _ _ _ (by
    intro i hi
    obtain ⟨q,e,_⟩ := parentsEarlier A.raw (z:=C.lastIndex) (r:=i) (s:=m) hi C.parent_eq
    simp [e])
  have tailBound : rest.length≤H-m := parentsBound _ _ _ _
  change parentsFrom (A.expand 1).raw C.lastIndex 0 H = first++rest
  apply List.ext_getElem?
  intro j
  by_cases hH : j<H
  · rw [getParents _ _ _ _ _ hH,Nat.zero_add,(firstParent C)]
    by_cases hm : j<m
    · have q : j<first.length := by omega
      rw [if_pos hm,List.getElem?_append_left q]
      unfold first
      rw [getParents _ _ _ _ _ hm,Nat.zero_add]
    · have q : first.length≤j := by omega
      rw [if_neg hm,List.getElem?_append_right q,firstLen]
      unfold rest
      rw [getParents _ _ _ _ _ (by omega),show m+(j-m)=j by omega]
  · rw [List.getElem?_eq_none (by have := parentsBound (A.expand 1).raw C.lastIndex 0 H; omega)]
    rw [List.getElem?_eq_none (by rw [List.length_append,firstLen]; omega)]

theorem copiedList (H l : Nat) (hl : 0<l) (lb : l<C.blockLength) :
    parentsFrom (A.expand 1).raw (C.lastIndex+l) 0 H =
      (parentsFrom A.raw (C.parentColumn+l) 0 H).map (liftBinder C.parentColumn C.blockLength) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases h : j<H
  · rw [getParents _ _ _ _ _ h,getParents _ _ _ _ _ h,Nat.zero_add,(nextParent C)]
    · exact hl
    · exact lb
  · rw [List.getElem?_eq_none (by have := parentsBound (A.expand 1).raw (C.lastIndex+l) 0 H; omega)]
    rw [List.getElem?_eq_none (by have := parentsBound A.raw (C.parentColumn+l) 0 H; omega)]
    rfl

end Copy

theorem noParentAbove {A : ValidArray} (C : ExpansionContext A) {r : Nat}
    (above : C.maximalRow < r) : parent r A.raw C.lastIndex = none := by
  have idx : C.lastIndex<A.raw.length := by rw [C.array_length]; omega
  have atLast := List.getElem?_eq_getElem idx
  have eq := C.maximal_row_eq
  simp only [maximalParentRow,C.array_length,atLast,Option.map_some,Option.getD_some] at eq
  cases h : parent r A.raw C.lastIndex with
  | none => rfl
  | some p =>
    obtain ⟨x,y,_,ey,_⟩ := parent_some_entry_lt h
    simp only [entry?,atLast] at ey
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp ey
    have rg := greatestBelow?_some_isGreatest eq r bound
      (by rw [h]; rfl)
    omega

#print axioms noParentAbove
#print axioms Copy.spliceList
#print axioms Copy.copiedList
#print axioms getParents
#print axioms Copy.atCopiedRow
#print axioms Copy.laterNonfirst
#print axioms Copy.firstLow
#print axioms parentTransport
end NearNumericParents
