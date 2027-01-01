import OrdinalAnalysisAdaptersTransfer436.StockStages
import OrdinalAnalysis.FiniteConflict
import OrdinalAnalysisAdaptersACA0436.SuccessorWF
import FiniteOrderAnalysis.Internal.ApertureChecked
import FiniteOrderAnalysis.HenkinOrderSuccessor
import FiniteOrderAnalysis.HenkinWordOrder

/-!
# A common numerical well-order interface for Stock

Search terms · successor extension | adjoining a greatest point | Stock WO |
all-natural comparison | shortlex

The ACA₀ and Stock sentences use different syntax. Only the underlying
order on all natural numbers is shared. The implication is derived by
the Stock theorem `successorImpStock` at the actual sort bound.
-/

set_option autoImplicit false
namespace OrdinalAnalysisAdapters.StockStages
open OrdinalAnalysis Z3Source Aperture.Bridge Aperture.Formula
open OrdinalAnalysisAdapters.Stock Capability.Justification
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (order)
variable {k : Nat} (hk : 2 ≤ k)

def woSentence (p : PR 2) : Sentence k :=
  ⟨WO (formula p), Aperture.Names.twoOrMore p hk⟩

def standard (a : Sentence k) : Prop := Aperture.Model.holds Aperture.Model.initial a.val

theorem standardSound : BaseSoundness (base k) standard where
  sound p f e := Aperture.Model.singleton (checkerAccepts k p f e) _
  implication _ _ := Iff.rfl

theorem standardWO (p : PR 2) :
    standard (woSentence hk p) ↔ WellFounded (order p).before := by
  change Aperture.Model.holds _ (WO (formula p)) ↔ _
  rw [Aperture.Model.woAgree, wellOrderFormula]
  exact FiniteConflict.noDescent_iff_wf (order p).before

theorem woMeaning (p : PR 2) :
    FormulaMeaning standard (woSentence hk p) (WellFoundedSpec (order p)) := by
  constructor
  refine (standardWO hk p).trans ?_
  exact ⟨fun h => ⟨InvImage.wf Subtype.val h⟩, fun h =>
    InvImage.wf (fun n : Nat => (⟨n,trivial⟩ : (order p).Carrier)) h.wf⟩

/-- Nonempty conjunctions of literal Stock WO sentences, indexed by
arbitrary PR comparison programs. The tail may repeat or contain a bad order. -/
def block (p : PR 2) : List (PR 2) → Sentence k
  | [] => woSentence hk p
  | q :: qs => conjunction k (woSentence hk q) (block p qs)

/-- Validation means truth in the standard model, without a requirement
of Stock provability or a claim about a game. -/
theorem finiteOrders :
    Capability.Strength.FiniteWFReduction
      (fun t : PR 2 × List (PR 2) => standard (block hk t.1 t.2))
      (fun t => (t.2 ++ [t.1]).map (fun p => (order p).before)) := by
  constructor
  rintro ⟨p,qs⟩
  induction qs with
  | nil =>
    simpa only [block,List.nil_append,List.map_cons,List.map_nil,List.mem_singleton,
      forall_eq] using standardWO hk p
  | cons q qs ih =>
    change (standard (woSentence hk q) ∧ standard (block hk p qs)) ↔ _
    rw [standardWO, ih]
    simp only [List.cons_append,List.map_cons,List.mem_cons,forall_eq_or_imp]

/-- A loop in the final relation invalidates the entire block, even
when obscured by a long prefix of true sentences. -/
theorem rejectsLoop (p : PR 2) (qs : List (PR 2)) (a : Nat)
    (loop : test p a a = 1) (x : Pf) :
    (base k).presentation.checks x (block hk p qs) ≠ true := by
  intro accepted
  have h := (standardSound (k := k)).sound x _ accepted
  have w := ((finiteOrders hk).exact (p,qs)).mp h (order p).before
    (List.mem_map.mpr ⟨p,by simp,rfl⟩)
  obtain ⟨_, contra⟩ := (FiniteConflict.noDescent_iff_wf _).mpr w (fun _ => a)
  exact contra loop

section SecondOrder
open L2Logic.ACA0.PRWellFoundedness
open OrdinalAnalysisAdaptersACA0436.SuccessorWF (truth)

/-- The L2 formulation uses induction for all progressive sets. The
Stock formulation rules out descending streams. -/
def l2Block (p : PR 2) : List (PR 2) → L2Logic.L2.Form
  | [] => wfF p
  | q :: qs => .and (wfF q) (l2Block p qs)

theorem l2Agreement (p : PR 2) (qs : List (PR 2)) :
    truth (l2Block p qs) ↔ standard (block hk p qs) := by
  induction qs with
  | nil => exact (wfFStandardExact p _ _).trans (standardWO hk p).symm
  | cons q qs ih =>
    exact (L2Logic.Indexed.l2_and_holds _ _ _ _ _).trans
      (and_congr ((wfFStandardExact q _ _).trans (standardWO hk q).symm) ih)

/-- This comparison at full-set truth transfers no object proofs. -/
theorem finiteOrdersL2 :
    Capability.Strength.FiniteWFReduction
      (fun t : PR 2 × List (PR 2) => truth (l2Block t.1 t.2))
      (fun t => (t.2 ++ [t.1]).map (fun p => (order p).before)) :=
  ⟨fun t => (l2Agreement (k:=2) (Nat.le_refl 2) t.1 t.2).trans
    ((finiteOrders (k:=2) (Nat.le_refl 2)).exact t)⟩

end SecondOrder

/-- Selection uses choice from a literal Stock proof of the implication.
The new greatest point has code zero, and old codes shift by one. -/
noncomputable def successorWO (p : PR 2) :
    ObjectRelativeWF (base k) (order (successorOrder p)) (WellFoundedSpec (order p))
      standard (woSentence hk p) (woSentence hk (successorOrder p)) where
  premiseMeaning := woMeaning hk p
  conclusionMeaning := woMeaning hk (successorOrder p)
  derivation := ⟨_, checkerRecognizes k _ _ (Classical.choose_spec (successorImpStock hk p))⟩

theorem implicitSuccessorWO (p : PR 2) :
    ImplicitRelativeWF (.ofCalculus (stock k)) (order (successorOrder p))
      (WellFoundedSpec (order p)) standard
      ((base k).implies (woSentence hk p) (woSentence hk (successorOrder p))) where
  meaning := ⟨((standardSound (k:=k)).implication _ _).trans
    (imp_congr (woMeaning hk p).exact (woMeaning hk (successorOrder p)).exact)⟩
  derivation := successorImpStock hk p

theorem hostSuccessorWO (k : Nat) (hk : 2 ≤ k) (p : PR 2) :
    RelativeWellFoundedness (order (successorOrder p)) (WellFoundedSpec (order p)) :=
  (successorWO hk p).toHost standardSound

/-- This uses an unconditional Stock proof
of the comparison by length and then word order. -/
noncomputable def wordWO :
    ObjectWF (base k) (order wordOrderCode) standard (woSentence hk wordOrderCode) where
  meaning := woMeaning hk wordOrderCode
  derivation := ⟨_, checkerRecognizes k _ _ (Classical.choose_spec (wordOrderStock hk))⟩

end OrdinalAnalysisAdapters.StockStages
