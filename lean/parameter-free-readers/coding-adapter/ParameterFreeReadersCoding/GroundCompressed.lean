import ParameterFreeReadersCoding.ProofSafetyGroundSource
import ParameterFreeReadersCoding.SimpleReaderLabels
import ParameterFreeReadersCoding.HistoryCompressedMap
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.ND (compressedBank compressedHistoryTop compressedBankLength compressedBankScoped compressedHistoryOperator)

def GroundTyped (t : ParameterFreeReaders.Term) : Prop :=
  (∃ n,t=.num n) ∨ t=.draw

theorem groundReader {t : ParameterFreeReaders.Term} (d : SimpleTyped [] t .nat) (h : GroundTyped t)
    (history : PR 2) (p : PR 3) :
    (d.configSource (B:=simpleBank) history p 2 rfl (by decide)).leastAllowed (fun i=>i != 2)=true := by
  rcases h with ⟨n,rfl⟩|rfl
  · cases d
    exact SimpleTyped.configSource_num_safe history p 2 n rfl (by decide) _
  · cases d
    exact SimpleTyped.configSource_draw_safe history p 2 rfl (by decide) _

/-- Actual numeral and draw readers need only a single ordinary
history accessibility row, with no virtual numerical or CEK row. -/
def groundCompressedHistory (p : PR 3) {t : ParameterFreeReaders.Term}
    (d : SimpleTyped [] t .nat) (h : GroundTyped t) :
    StandardProof (compressedBank simpleBank p t eqSymbol) (runtimeTruth (Numeric.augmentedHistoryPR p t) p)
      [.row 0 (.num 0) true] :=
  compressedHistoryTop simpleBank (runtimeParity _ _) p t (truthHistory _ _) ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) (by decide) rfl rfl rfl
    (d.configSource _ p 2 rfl (by decide)) (groundReader d h _ p)

theorem groundCompressedRows (p : PR 3) (t : ParameterFreeReaders.Term) :
    (compressedBank simpleBank p t eqSymbol).operators.length=1 := by
  rw [compressedBankLength _ _ _ _ (by decide)]
  decide

#print axioms groundCompressedHistory
#print axioms groundCompressedRows
end ParameterFreeReaders.Buchholz.ID.Candidates
