import Z2LexicalBM4ShadowTotal

namespace NearOneStrict
open Z2LexicalBM4Shadow
open Z2LexicalBM4ShadowTotal

private theorem trimEntrySub {a : Matrix} {c r x : Nat}
    (h : entry (trim a) c r = some x) : entry a c r = some x := by
  simp only [trim,entry,List.getElem?_map] at h ⊢
  cases e : a[c]? with
  | none => simp [e] at h
  | some col =>
    simp [e,List.getElem?_take] at h
    exact h.2

private def cutColumn (a : Matrix) (p : Pivot) (z : Nat) (old : List Nat) : List Nat :=
  old.zipIdx.map fun (x,k) =>
    if k<p.row then x + (digit a z k - digit a p.binder k) else x

private theorem cutAtRow (a : Matrix) (p : Pivot) (z : Nat) (old : List Nat) :
    (cutColumn a p z old)[p.row]? = old[p.row]? := by
  simp only [cutColumn,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases old[p.row]? <;> simp

private theorem adjacentExpansion {a : Matrix} {p : Pivot} {b : List Nat}
    (top : topAt a (a.length-1) = some p) (adj : p.binder+1 = a.length-1)
    (old : a[p.binder]? = some b) :
    expand a 1 = trim (a.take p.binder ++ [b,cutColumn a p (a.length-1) b]) := by
  have sub : a.length-1-p.binder=1 := by omega
  have B : block a p.binder (a.length-1) = [b] := by
    rw [block,sub,List.take_one,List.head?_drop,old]
    rfl
  unfold expand
  dsimp only
  rw [top]
  have L : List.range (1+1) = [0,1] := by decide
  have Z : ([b] : List (List Nat)).zipIdx = [(b,0)] := rfl
  simp [B,L,Z,cutColumn,List.zipIdx_map_fst]

private theorem adjacentEntry {a : Matrix} {p : Pivot} {b : List Nat}
    (adj : p.binder+1 = a.length-1) :
    entry (a.take p.binder ++ [b,cutColumn a p (a.length-1) b]) (a.length-1) p.row
      = b[p.row]? := by
  unfold entry
  have H : (a.take p.binder).length = p.binder := by
    simp [List.length_take,Nat.min_eq_left (by omega : p.binder≤a.length)]
  have se : a.length-1 - (a.take p.binder).length = 1 := by omega
  rw [List.getElem?_append_right (by omega),se]
  simp [cutAtRow]

theorem expandOneChanges (a : Matrix) (pos : 0<a.length) : a ≠ expand a 1 := by
  cases h : topAt a (a.length-1) with
  | none =>
    intro eq
    have eqL := congrArg List.length eq
    simp only [expand,h,length_trim,List.length_take,
      Nat.min_eq_left (by omega : a.length-1≤a.length)] at eqL
    omega
  | some p =>
    have pSpec := parent_spec (topAt_parent h)
    by_cases adj : p.binder+1 = a.length-1
    · intro eq
      have lt := pSpec.2
      cases f : a[p.binder]? with
      | none => simp [entryLt,entry,f] at lt
      | some b =>
        cases g : a[a.length-1]? with
        | none =>
          cases r : b[p.row]? <;> simp [entryLt,entry,f,g,r] at lt
        | some z =>
          cases r : b[p.row]? with
          | none => simp [entryLt,entry,f,r] at lt
          | some y =>
            cases q : z[p.row]? with
            | none => simp [entryLt,entry,f,g,r,q] at lt
            | some x =>
              have less : y<x := by simpa [entryLt,entry,f,g,r,q] using lt
              have e : entry a (a.length-1) p.row = some x := by simp [entry,g,q]
              have E : entry (expand a 1) (a.length-1) p.row = some x :=
                by
                  have eqE := congrArg (fun B : Matrix => entry B (a.length-1) p.row) eq
                  exact eqE.symm.trans e
              rw [adjacentExpansion h adj f] at E
              have same := trimEntrySub E
              rw [adjacentEntry adj,r] at same
              exact (Nat.ne_of_lt less) (Option.some.inj same)
    · intro eq
      have len := congrArg List.length eq
      rw [expand_width_of_pivot h] at len
      omega

#print axioms expandOneChanges
end NearOneStrict
