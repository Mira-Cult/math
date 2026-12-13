import NearParent
import NearGeneratedRoute
import Z2LexicalBM4ShadowTotal

namespace NearPayload
open Z2LexicalBM4Shadow
open Z2LexicalBM4ShadowTotal
open NearParent (matrix lastCol)

private def rowCopy (a : Matrix) (r b z j t : Nat) (col : List Nat) : List Nat :=
  col.zipIdx.map fun (x,k) =>
    if k < r && (t == 0 || ancestor a k b (b+t)) then
      x + j * (digit a z k - digit a b k)
    else x

private theorem rowCopy_length (a : Matrix) (r b z j t : Nat) (col : List Nat) :
    (rowCopy a r b z j t col).length = col.length := by
  simp [rowCopy]

private theorem rowCopy_zero (a : Matrix) (r b z t : Nat) (col : List Nat) :
    rowCopy a r b z 0 t col = col := by
  apply List.ext_getElem?
  intro k
  simp only [rowCopy,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases col[k]? <;> simp

private theorem boundLast (h p w : Nat) (sum : p+w ≤ h) :
    ∀ x ∈ matrix h p w, x.length≤h := by
  intro x hx
  simp [matrix] at hx
  rcases hx with a | b | c
  · rw [a]; simp
  · rw [b]; simp
  · rw [c,NearParent.lastLength _ _ _ sum]; exact Nat.le_refl _

private theorem trimMatrix (h p w : Nat) (sum : p+w≤h) :
    trim (matrix h p w) = matrix h p w :=
  NearParent.trim_of_ones _ _ (boundLast h p w sum) (by simp [matrix])

private theorem highCopy (h k : Nat) (hk : 0<k) (kh : k≤h) :
    rowCopy (matrix h k 0) (k-1) 1 2 1 0 (List.replicate h 1) =
      lastCol h (k-1) (h-(k-1)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < h
  · have hlast := NearParent.lastAt h (k-1) (h-(k-1)) i hi
    have h_1 := NearParent.entry_1 h k 0 i hi
    have h_2 := NearParent.entry_2 h k 0 i hi
    have hr : i < k - 1 + (h-(k-1)) := by omega
    by_cases low : i < k-1
    · have low' : i < k := by omega
      simp [rowCopy,hi,digit,h_1,h_2,low,low',hlast]
    · simp [rowCopy,hi,low,hlast,hr]
  · have p : k-1+(h-(k-1))≤h := by omega
    have l := NearParent.lastLength h (k-1) (h-(k-1)) p
    rw [List.getElem?_eq_none (by rw [rowCopy_length,List.length_replicate]; omega),
        List.getElem?_eq_none (by omega)]

theorem expandFromHigh (h k : Nat) (hk : 0<k) (kh : k≤h) :
    expand (matrix h k 0) 1 = matrix h (k-1) (h-(k-1)) := by
  have sum : k+0≤h := by omega
  have pos : 0<k+0 := by omega
  have cut : topAt (matrix h k 0) 2 = some ⟨k-1,1⟩ := by
    simpa using NearParent.topAt2 h k 0 sum pos
  have shape : (matrix h k 0).length - 1 = 2 := rfl
  unfold expand
  rw [shape]
  dsimp only
  rw [cut]
  change trim [List.replicate h 0,
      rowCopy (matrix h k 0) (k-1) 1 2 0 0 (List.replicate h 1),
      rowCopy (matrix h k 0) (k-1) 1 2 1 0 (List.replicate h 1)] = _
  rw [rowCopy_zero, highCopy h k hk kh]
  exact trimMatrix _ _ _ (by omega)

private theorem lowCopy (h p w : Nat) (hh : p+(w+1)≤h) :
    rowCopy (matrix h p (w+1)) (p+w) 0 2 1 0 (List.replicate h 0) =
      lastCol h p w := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<h
  · have hlast := NearParent.lastAt h p w i hi
    have h_0 := NearParent.entry_0 h p (w+1) i hi
    have h_2 := NearParent.entry_2 h p (w+1) i hi
    by_cases low : i < p+w
    · have low' : i < p + (w+1) := by omega
      simp [rowCopy,hi,digit,h_0,h_2,low,low',hlast]
    · have nl : ¬i<p := by omega
      simp [rowCopy,hi,low,hlast,nl]
  · have p' : p+w≤h := by omega
    have l := NearParent.lastLength h p w p'
    rw [List.getElem?_eq_none (by rw [rowCopy_length,List.length_replicate]; omega),
        List.getElem?_eq_none (by omega)]

/-- The donor fourth column is left exact as a stock expression; its bits
    do not matter to the next [0], but its full length and normalized shape do. -/
def appended (h p w : Nat) : List Nat :=
  rowCopy (matrix h p (w+1)) (p+w) 0 2 1 1 (List.replicate h 1)

theorem appendedLength (h p w : Nat) : (appended h p w).length=h := by
  simp [appended,rowCopy_length]

theorem expandFromLow (h p w : Nat) (hh : p+(w+1)≤h) :
    expand (matrix h p (w+1)) 1 = matrix h p w ++ [appended h p w] := by
  have cut := NearParent.topAt2 h p (w+1) hh (by omega)
  have he : p+(w+1)-1=p+w := by omega
  simp only [he, Nat.succ_ne_zero, if_false] at cut
  have shape : (matrix h p (w+1)).length - 1 = 2 := rfl
  unfold expand
  rw [shape]
  dsimp only
  rw [cut]
  change trim [
      rowCopy (matrix h p (w+1)) (p+w) 0 2 0 0 (List.replicate h 0),
      rowCopy (matrix h p (w+1)) (p+w) 0 2 0 1 (List.replicate h 1),
      rowCopy (matrix h p (w+1)) (p+w) 0 2 1 0 (List.replicate h 0),
      appended h p w] = _
  rw [rowCopy_zero,rowCopy_zero,lowCopy h p w hh]
  change trim (matrix h p w ++ [appended h p w]) = _
  apply NearParent.trim_of_ones
  · intro x hx
    rcases List.mem_append.mp hx with a | a
    · exact boundLast h p w (by omega) x a
    · have b : x = appended h p w := by simpa using a
      rw [b,appendedLength]; exact Nat.le_refl _
  · simp [matrix]

theorem validBeforeDrop (h p w : Nat) (hh : p+w≤h) :
    validMatrix (matrix h p w ++ [appended h p w]) = true := by
  have b : ∀ x ∈ matrix h p w ++ [appended h p w], x.length≤h := by
    intro x hx
    rcases List.mem_append.mp hx with a | a
    · exact boundLast h p w hh x a
    · have b : x = appended h p w := by simpa using a
      rw [b,appendedLength]; exact Nat.le_refl _
  have t := NearParent.trim_of_ones _ h b (by simp [matrix])
  simp only [validMatrix,t,decide_true,Bool.and_true]
  simp [matrix,rectangular,NearParent.lastLength _ _ _ hh,appendedLength]

theorem dropAppend (h p w : Nat) (hh : p+w≤h) :
    expand (matrix h p w ++ [appended h p w]) 0 = matrix h p w := by
  rw [expand_zero]
  change trim ((matrix h p w ++ [appended h p w]).take 3) = _
  exact trimMatrix h p w hh

private theorem seedParent1 (h r : Nat) (hr : r<h) :
    parent (seed h) r 1 = some 0 := by
  induction r with
  | zero => simp [parent,seed,greatestBelow,entryLt,entry,hr]
  | succ r ih =>
    have hprev : r<h := by omega
    have q := ih hprev
    change parent [List.replicate h 0,List.replicate h 1] r 1 = some 0 at q
    simp [parent,seed,greatestBelow,entryLt,entry,hr,ancestors,q]

private theorem seedTop (h : Nat) : topAt (seed (h+1)) 1 = some ⟨h,0⟩ := by
  have p := seedParent1 (h+1) h (by omega)
  change (do
    let r ← greatestBelow (fun k => (parent (seed (h+1)) k 1).isSome) (List.replicate (h+1) (1:Nat)).length
    let b ← parent (seed (h+1)) r 1
    pure (⟨r,b⟩ : Pivot)) = _
  rw [List.length_replicate]
  simp [greatestBelow,p]

private theorem seedCopy (h j : Nat) :
    rowCopy (seed (h+1)) h 0 1 j 0 (List.replicate (h+1) 0) =
      List.replicate h j ++ [0] := by
  apply List.ext_getElem?
  intro i
  by_cases low : i<h
  · rw [List.getElem?_append_left (by simpa)]
    have hr : i<h+1 := by omega
    simp [rowCopy,low,hr,digit,entry,seed]
  · by_cases hi : i=h
    · subst i
      rw [List.getElem?_append_right (by simp)]
      simp [rowCopy]
    · have gone : h+1≤i := by omega
      rw [List.getElem?_eq_none (by rw [rowCopy_length]; simpa),
          List.getElem?_eq_none (by simpa)]

private theorem supportTrailingZero (xs : List Nat) :
    supportHeight (xs ++ [0]) = supportHeight xs := by
  simp [supportHeight,List.zipIdx_append,List.foldl_append]

private theorem trimSeedCopy (h : Nat) :
    trim [List.replicate h 0 ++ [0], List.replicate h 1 ++ [0],
      List.replicate h 2 ++ [0]] = matrix h h 0 := by
  have a := NearParent.support_le_length (List.replicate h 0)
  have c := NearParent.support_le_length (List.replicate h 2)
  simp only [List.length_replicate] at a c
  have M :
      max (max (max 0 (supportHeight (List.replicate h 0))) h)
         (supportHeight (List.replicate h 2)) = h := by
    apply Nat.le_antisymm
    · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.zero_le _, a⟩, Nat.le_refl _⟩, c⟩
    · exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  simp only [trim,List.foldl_cons,List.foldl_nil,supportTrailingZero,NearParent.support_ones,M]
  simp [matrix,lastCol]

theorem expandSeedTwo (h : Nat) : expand (seed (h+1)) 2 = matrix h h 0 := by
  have shape : (seed (h+1)).length-1=1 := rfl
  unfold expand
  rw [shape]
  dsimp only
  rw [seedTop]
  change trim [
    rowCopy (seed (h+1)) h 0 1 0 0 (List.replicate (h+1) 0),
    rowCopy (seed (h+1)) h 0 1 1 0 (List.replicate (h+1) 0),
    rowCopy (seed (h+1)) h 0 1 2 0 (List.replicate (h+1) 0)] = _
  rw [seedCopy,seedCopy,seedCopy]
  exact trimSeedCopy h

theorem seedValid (h : Nat) : validMatrix (seed h) = true := by
  have B : ∀ x∈seed h, x.length≤h := by
    intro x hx
    simp [seed] at hx
    rcases hx with zero | one
    · rw [zero]; simp
    · rw [one]; simp
  have t := NearParent.trim_of_ones _ h B (by simp [seed])
  simp only [validMatrix,t,decide_true,Bool.and_true]
  simp [seed,rectangular]

theorem highChanges (h k : Nat) (hk : 0<k) (kh : k≤h) :
    matrix h k 0 ≠ expand (matrix h k 0) 1 := by
  rw [expandFromHigh h k hk kh]
  intro eq
  have same := congrArg (fun a => entry a 2 (k-1)) eq
  have hr : k-1 < h := by omega
  have a := NearParent.entry_2 h k 0 (k-1) hr
  have b := NearParent.entry_2 h (k-1) (h-(k-1)) (k-1) hr
  rw [a,b] at same
  simp [show k-1<k by omega, show k-1<k-1+(h-(k-1)) by omega] at same

private theorem pathWith {a b c : Matrix} {n : Nat} {word : List Nat}
    (ok : validMatrix a = true) (change : a ≠ b) (assigned : expand a n = b)
    (tail : Path b word c) : Path a (n::word) c := by
  rw [← assigned] at change tail
  exact .step ok change tail

private theorem shorter (h p w : Nat) :
    matrix h p w ≠ matrix h p w ++ [appended h p w] := by
  intro eq
  have lens := congrArg List.length eq
  simp [matrix] at lens

theorem removeOnes (h p w : Nat) (built : p+w≤h) :
    Path (matrix h p w) (NearGeneratedRoute.repeatedPair w) (matrix h p 0) := by
  induction w with
  | zero => exact .nil (NearParent.valid h p 0 built)
  | succ w ih =>
    have guard : p+w≤h := by omega
    have drop := pathWith (validBeforeDrop h p w guard) (Ne.symm (shorter h p w))
        (dropAppend h p w guard) (ih guard)
    have grows : matrix h p (w+1) ≠ matrix h p w ++ [appended h p w] := by
      intro eq
      have lens := congrArg List.length eq
      simp [matrix] at lens
    have boom := pathWith (NearParent.valid h p (w+1) built) grows
        (expandFromLow h p w built) drop
    simpa [NearGeneratedRoute.repeatedPair,List.replicate_succ] using boom

theorem downPath (e n : Nat) :
    Path (matrix (e+n+1) (n+1) 0) (NearGeneratedRoute.down e n) (matrix (e+n+1) 1 0) := by
  induction n generalizing e with
  | zero =>
    apply Path.nil
    apply NearParent.valid
    omega
  | succ n ih =>
    let h := e+(n+1)+1
    have lo : 0 < n+2 := by omega
    have le : n+2 ≤ h := by omega
    have lens : h-(n+1)=e+1 := by omega
    have air : (e+1)+n+1=h := by omega
    have drop := removeOnes h (n+1) (e+1) (by omega)
    have cont := ih (e+1)
    rw [air] at cont
    have tail := drop.append cont
    have cp := expandFromHigh h (n+2) lo le
    rw [show n+2-1=n+1 by omega, lens] at cp
    have full := pathWith (NearParent.valid h (n+2) 0 (by omega))
      (by rw [← cp]; exact highChanges h (n+2) lo le) cp tail
    exact full

theorem generated (h : Nat) (hp : 0<h) :
    Path (seed (h+1)) (NearGeneratedRoute.word h) (NearGeneratedRoute.near h) := by
  obtain ⟨n,rfl⟩ : ∃ n, h=n+1 := ⟨h-1,by omega⟩
  have main := downPath 0 n
  have main' :
      Path (matrix (n+1) (n+1) 0) (NearGeneratedRoute.down 0 n)
        (NearGeneratedRoute.near (n+1)) := by
    simpa [NearGeneratedRoute.near,matrix,lastCol] using main
  have cham : seed (n+1+1) ≠ matrix (n+1) (n+1) 0 := by
    intro eq
    have lens := congrArg List.length eq
    simp [seed,matrix] at lens
  have path := pathWith (seedValid (n+1+1)) cham (expandSeedTwo (n+1)) main'
  simpa [NearGeneratedRoute.word] using path

theorem allHeightReplay : NearGeneratedRoute.AllHeightReplay := by
  intro h
  exact replay_complete (generated (h+2) (by omega))

#print axioms allHeightReplay
#print axioms expandSeedTwo
#print axioms expandFromHigh
#print axioms expandFromLow
#print axioms dropAppend
end NearPayload
