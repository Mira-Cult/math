import NearWithAegis
import NearOneStrict

namespace NearCapOneTermination
open Z2LexicalBM4Shadow
open YesMetaZFC.BMS.StabilityFrame

def walk : Nat → Matrix → Matrix
  | 0, a => a
  | n+1, a => walk n (expand a 1)

theorem terminatesTracked {x : GeneratedArray} (acc : Acc GeneratedStrictDescent x)
    {a : Matrix} (track : LegacySeed.tracks x a) :
    ∃ n, (walk n a).length ≤ 2 := by
  induction acc generalizing a with
  | intro x _ ih =>
    by_cases small : a.length ≤ 2
    · exact ⟨0,small⟩
    let y : GeneratedArray := ⟨x.val.expand 1, .expand x.property 1⟩
    have equal : y.val.raw = expand a 1 := by
      change (x.val.expand 1).raw = expand a 1
      rw [YesMetaZFC.BMS.ValidArray.raw_expand, LegacySeed.Raw.expandEq,
          show x.val.raw = a from track]
    have edge : GeneratedStrictDescent y x := by
      refine Relation.TransGen.single ⟨⟨1,rfl⟩,?_⟩
      intro bad
      exact NearOneStrict.expandOneChanges a (by omega)
        ((show x.val.raw = a from track).symm.trans
          ((congrArg (fun arr : YesMetaZFC.BMS.ValidArray => arr.raw) bad.symm).trans equal))
    obtain ⟨n,endWidth⟩ := ih y edge (show LegacySeed.tracks y (expand a 1) from equal)
    exact ⟨n+1,endWidth⟩

/-- The deterministic stock cap-one update reaches the width-two fence.
    No assertion of a physical chart simulation or all-play equivalence. -/
theorem allNear (h : Nat) :
    ∃ n, (walk n (NearGeneratedRoute.near (h+2))).length ≤ 2 := by
  obtain ⟨x,hx⟩ := NearWithAegis.registeredNear h
  exact terminatesTracked
    (Z2BM4.RowReflection.matrixWellOrder.wellFounded.apply x) hx

#print axioms allNear
end NearCapOneTermination
