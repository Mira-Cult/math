import SourceProofTransport.Source.StockPASealed
import SourceProofTransport.Source.StockPATotal

/-! Computed exact PA prepareStart, including the accepted literal and
proof-relevant Ready seed, for an independently reserved source leaf. -/
namespace StockPAPreparedReady
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope
open StockIndexedCutTree (Frame bracket)
open StockPreparedReady

def material (s : Sealed R path) (ax : PAAxiom) : Tree :=
  StockPALeavesSymbolicSix.kit s.request.target ax

theorem auditMaterial {R : Root} {path : Site} (s : Sealed R path) {ax : PAAxiom}
    (rule : s.request.rule = .pa ax) (hk : 1 < s.request.context.length)
    (wellRoof : well s.request.context.length s.request.target = true) :
    (material s ax).audit s.request.context.length s.request.target = true := by
  have v := StockPASealed.ownView s rule
  have owner := v.selected
  rw [StockPATotal.authored] at owner
  exact Bool.and_eq_true_iff.mpr ⟨wellRoof,StockPATotal.checkKit hk owner⟩

theorem starts {R : Root} {path : Site} (s : Sealed R path) (F : Frame)
    (roof : bracket F = s.request.target) {ax : PAAxiom}
    (rule : s.request.rule = .pa ax) (hk : 1 < s.request.context.length)
    (wellRoof : well s.request.context.length s.request.target = true) :
    construct s StockAllTheoryDirect.knownTheory =
        some ⟨s.request,StockLogicalBase.embed (material s ax)⟩ ∧
    (prepareStart s StockAllTheoryDirect.knownTheory F roof).isSome = true ∧
    Nonempty (Import s.request.context.length F (StockLogicalBase.embed (material s ax))) := by
  have h := auditMaterial s rule hk wellRoof
  have hs := StockPASealed.strictReply s rule
  obtain ⟨out,start₂⟩ := readyFromProvider s roof h hs
  refine ⟨out,?_,start₂⟩
  rw [prepareStartIff,out]
  rfl

namespace Closed
open StockIndexedCutTree.Full

def src (ax : PAAxiom) : Root := ⟨Ctx.empty 2,.pa ax⟩

/-- Reserve a real closed authored leaf (not a forged target request).
The proof of successful reservation checks all six finite constructor tags. -/
theorem reserves (ax : PAAxiom) : (reserve (src ax) []).isSome = true := by
  cases ax <;> decide

def entry (ax : PAAxiom) : Sealed (src ax) [] :=
  ⟨(reserve (src ax) []).get (reserves ax),Option.eq_some_of_isSome (reserves ax)⟩

theorem rule (ax : PAAxiom) : (entry ax).request.rule = .pa ax := by
  cases ax <;> decide

theorem stockWell (ax : PAAxiom) :
    well (entry ax).request.context.length (entry ax).request.target = true := by
  cases ax <;> decide

theorem height (ax : PAAxiom) : 1 < (entry ax).request.context.length := by
  cases ax <;> decide

def frame (ax : PAAxiom) : Frame := Lift.rootRowsFrom 0 (entry ax).request.target

theorem roof (ax : PAAxiom) : bracket (frame ax) = (entry ax).request.target :=
  Lift.rootRowsFrom_bracket 0 _

theorem eachStarts (ax : PAAxiom) :
    (prepareStart (entry ax) StockAllTheoryDirect.knownTheory (frame ax) (roof ax)).isSome = true :=
  (starts (entry ax) (frame ax) (roof ax) (rule ax) (height ax) (stockWell ax)).2.1

end Closed
end StockPAPreparedReady
