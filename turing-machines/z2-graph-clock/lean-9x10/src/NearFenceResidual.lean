import NearFirstFence

namespace NearFenceResidual
open Z2LexicalBM4Shadow NearFirstFence
open Z2LexicalBM4ShadowTotal (take_block parent_spec topAt_parent)

private theorem maxFoldGe (a : Matrix) (n : Nat) :
    n ≤ a.foldl (fun k x => max k (supportHeight x)) n := by
  induction a generalizing n with
  | nil => exact Nat.le_refl _
  | cons b a ih =>
    change n ≤ a.foldl _ (max n (supportHeight b))
    exact Nat.le_trans (Nat.le_max_left ..) (ih _)

/-- Expansion keeps the first copy unchanged before normalization. -/
theorem expandRetainsPrefix (a : Matrix) :
    ∃ extra, expand a 1 = trim (a.take (a.length-1) ++ extra) := by
  cases hit : topAt a (a.length-1) with
  | none => exact ⟨[],by simp [expand,hit]⟩
  | some p =>
    let z := a.length-1
    have owner : p.binder≤z := Nat.le_of_lt (parent_spec (topAt_parent hit)).1
    let old := block a p.binder z
    let copy (j : Nat) := old.zipIdx.map fun (col,t) =>
        col.zipIdx.map fun (x,k) =>
          if k < p.row && (t == 0 || ancestor a k p.binder (p.binder+t)) then
            x + j * (digit a z k - digit a p.binder k)
          else x
    have first : copy 0 = old := by
      simp [copy,List.zipIdx_map_fst]
    have copies : List.range (1+1) = [0,1] := by decide
    have eq : expand a 1 = trim (a.take p.binder ++ (List.range (1+1)).flatMap copy) := by
      simp only [expand,hit]
      rfl
    refine ⟨copy 1,?_⟩
    rw [eq,copies]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,first,← List.append_assoc]
    rw [show a.take p.binder ++ old = a.take z from take_block owner]

theorem keepRoots {a : Matrix} {H : Nat} (above : 2<a.length)
    (roots : ∃ tail, a = List.replicate H 0 :: List.replicate H 1 :: tail) :
    ∃ tail, expand a 1 = List.replicate H 0 :: List.replicate H 1 :: tail := by
  obtain ⟨more,e⟩ := expandRetainsPrefix a
  obtain ⟨tail,ha⟩ := roots
  have c : 2 ≤ a.length-1 := by omega
  obtain ⟨j,hj⟩ : ∃ j, a.length-1 = j+2 := ⟨a.length-3,by omega⟩
  rw [hj,ha] at e
  let zs := List.replicate H 0
  let os := List.replicate H 1
  let rest := tail.take j ++ more
  change expand (zs::os::tail) 1 = trim (zs::os::rest) at e
  let mx := rest.foldl (fun v col => max v (supportHeight col))
               (max (max 0 (supportHeight zs)) (supportHeight os))
  have mxGe : H ≤ mx := by
    have aux := maxFoldGe rest (max (max 0 (supportHeight zs)) (supportHeight os))
    have hs : supportHeight os = H := NearParent.support_ones H
    have first : H ≤ max (max 0 (supportHeight zs)) (supportHeight os) := by
      rw [hs]
      exact Nat.le_max_right ..
    exact Nat.le_trans first aux
  have hz : zs.take mx = zs := List.take_of_length_le (by simpa [zs] using mxGe)
  have ho : os.take mx = os := List.take_of_length_le (by simpa [os] using mxGe)
  rw [ha,e]
  refine ⟨rest.map (·.take mx),?_⟩
  change zs.take mx :: os.take mx :: (rest.map (·.take mx)) = _
  rw [hz,ho]

theorem result {a b : Matrix} {n H : Nat}
    (path : FirstFence a n b)
    (roots : ∃ tail, a = List.replicate H 0 :: List.replicate H 1 :: tail) :
    b = seed H := by
  induction path with
  | hit width =>
    obtain ⟨u,rfl⟩ := roots
    cases u with
    | nil => rfl
    | cons x xs => simp at width
  | move above rest ih => exact ih (keepRoots above roots)

theorem nearResidual {h n : Nat} {b : Matrix}
    (t : FirstFence (NearGeneratedRoute.near (h+2)) n b) :
    b = seed (h+2) :=
  result t ⟨[2 :: List.replicate (h+2-1) 0], rfl⟩

#print axioms nearResidual
end NearFenceResidual
