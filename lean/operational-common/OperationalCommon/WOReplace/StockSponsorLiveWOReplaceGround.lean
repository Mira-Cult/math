import OperationalCommon.WOSeat.StockSponsorLiveWOSeat
import OperationalCommon.WORows.TerminalEventCount

/-!
**Search terms** · refine the live ground macro at its actual ordered site | keep
every untouched sibling, replace only the selected negative instance with
the output of the checked finite Stock generator.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}
open Aperture.Graded (prefixOf)
open Aperture.Graded.Wide (literal)
open StockSponsor.Graph (Legal)
open Machine (online SampleOf answer site price charge body)
variable {o : Descent.Stream} {m : Nat} {x y : SampleOf s.reader}

namespace Terminal
open Reserve (Event Job)
open Reserve.Job (Paid events tick)
variable {n a b : Nat} {w : Z3Source.Site} {q : Pf} {u v : Mixed} {t : Z3Source.Seq}

theorem put (s : Source k) (c : Cursor) (w : Z3Source.Site)
    (h : Check s (plug s c w u) t) (e : ∀ t, Check s u t → Check s v t) :
    Check s (plug s c w v) t := by
  induction w generalizing c t with
  | nil => exact e _ h
  | cons j w ih =>
    rw [plug,leg] at h ⊢
    cases h with
    | spine a b =>
      cases b with
      | omegaL _ l =>
        refine .spine a (.omegaL a ?_)
        intro i
        have r := l i
        by_cases eq : j = i
        · subst i
          simp only [↓reduceIte] at r ⊢
          exact ih _ r
        · simp only [eq,↓reduceIte] at r ⊢
          exact r

def installed (s : Source k) (w : Z3Source.Site) (q : Pf) := plug s .start w (.stock q)

structure Replaces (s : Source k) (w : Z3Source.Site) (n a b : Nat) (q : Pf) (m : Mixed) : Prop where
  original : m = plug s .start w (.witness n a b)
  computed : Tile.emitProof s.code n a b = some q
  inner : ∃ l, Tile.arithmetic s.code a b = some l ∧
    infer (Ctx.empty k) l = some ⟨[],[negated s.code a b]⟩ ∧ q = close s.code n a b l
  checked : infer (context k) q = some (Cursor.goal s.code (.edge n a b))
  before : correct s m
  after : correct s (installed s w q)

theorem replace (h : correct s (plug s .start w (.witness n a b)))
    (bad : test s.code b a ≠ 1) :
    ∃ q, Replaces s w n a b q (plug s .start w (.witness n a b)) := by
  obtain ⟨l,z,c,l',r⟩ := Tile.terminal s.level s.code n a b bad
  refine ⟨_,rfl,l',⟨l,z,c,rfl⟩,r,h,put _ _ _ h ?_⟩
  intro t v
  cases v
  exact .stock r

theorem Replaces.site (h : Replaces s w n a b q u) :
    Mixed.selected u w = some (.witness n a b) ∧
    Mixed.selected (installed s w q) w = some (.stock q) ∧ u ≠ installed s w q := by
  rw [h.original]
  refine ⟨here ..,here ..,?_⟩
  intro e
  have v := congrArg (fun p => Mixed.selected p w) e
  simp only [installed,here] at v
  cases v

#print axioms replace
#print axioms Replaces.site

end Terminal

end Direct

end StockSponsor.Live.WOEditor
