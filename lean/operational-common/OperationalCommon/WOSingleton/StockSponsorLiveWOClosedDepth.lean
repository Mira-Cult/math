import OperationalCommon.WOSingleton.StockSponsorLiveWOSingleton
import OperationalCommon.WORoom.StockSponsorLiveWORoom

/-! Exact closed proof context extension; independently of the higher
runtime proof-introduction layer. -/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
namespace Tile
variable {Γ : List Fm} {A : Fm} {k : Nat}
open Z3Source.Diagram.Ren (Sound idMap)

theorem deepen (n r : Nat) : Sound [0,0] [n,r] idMap := by
  refine ⟨rfl,?_⟩
  intro t ht j h
  simp [Ctx.depth,List.getD] at h
  cases t with
  | nat => contradiction
  | set e =>
    cases e with
    | nat => contradiction
    | set e => simp [Ctx.allows,SortTy.level] at ht; omega

def D.atDepth (p : D [0,0] Γ A) (n r : Nat) : D [n,r] Γ A :=
  ⟨p.proof,Room.grow (deepen n r) p.ok⟩

theorem D.any (p : D [0,0] Γ A) (h : 2 ≤ k) :
    infer (Ctx.empty k) p.proof = some ⟨Γ,[A]⟩ := by
  induction h with
  | refl => exact p.ok
  | step _ ih =>
    simpa only [Ctx.empty,Ctx.embedNext,List.replicate_succ'] using infer_embedNext ih

end Tile
end StockSponsor.Live.WOEditor
