import BookModel
import BookBridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000




namespace LegacyBook
open Z2Source Z2LexicalClosedBookRuntime
open Z2LexicalClosedBookEntry (closedDepth ofChecked)
open Z2LexicalClosedBookCoveragePA (compile Book)
open Z2LexicalClosedBookTyped (bookBound)
open Z2LexicalCanonicalBootWorld (initial)
open Z2LexicalClosedBookBM4 (Strict)
open Z2LexicalClosedBookNormState (ObserverSound)
open Z2LexicalClosedBookNormalize (runFuel_of_reachesObserver)
open YesMetaZFC.BMS.StabilityFrame (StrictWellOrder GeneratedArray GeneratedStrictDescent)

/-- The exact signature of the pinned normalize_total_book_sound. -/
abbrev Normalizer : Prop :=
  ∀ {p : Pf} {a : Fm}
    {h : Z2Source.infer closedDepth p = some ⟨[], [a]⟩}
    (k : Book (ofChecked p a h)),
    Acc Strict (initial (bookBound k.rows a)).matrix →
    ReachesObserver k.rows a (bootEmpty k.rows) ∧ ObserverSound a

theorem composeBook (legacy : Normalizer)
    (upstreamWF : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    CommonBook.BookClaim := by
  intro p a h k
  exact legacy k (LegacySeed.fromUpstream upstreamWF _)

theorem composeSource (total : CommonBook.Accepted) (legacy : Normalizer)
    (upstreamWF : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    CommonBook.SourceClaim := by
  intro p a h
  obtain ⟨k,hk⟩ := total p a h
  obtain ⟨arrive,sound⟩ := composeBook legacy upstreamWF p a h k
  exact ⟨k,hk,arrive,sound,runFuel_of_reachesObserver arrive⟩

#print axioms composeBook
#print axioms composeSource
end LegacyBook

namespace LegacyBook
open YesMetaZFC.BMS.StabilityFrame (StrictWellOrder GeneratedArray GeneratedStrictDescent)

theorem bm4Book (upstreamWF : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    CommonBook.BookClaim :=
  composeBook (@Z2LexicalClosedBookNormalize.normalize_total_book_sound) upstreamWF

theorem bm4Source (upstreamWF : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    CommonBook.SourceClaim :=
  composeSource Z2LexicalClosedBookCompileTotal.compile_total
    (@Z2LexicalClosedBookNormalize.normalize_total_book_sound) upstreamWF

#print axioms bm4Book
#print axioms bm4Source
end LegacyBook
