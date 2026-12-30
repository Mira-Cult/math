import StockSponsorPRADelayedMatrixSource

/-!
**Search terms** · EqSubst | source inference | initial signed occurrences | matrix view
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (inc)
open Static (Rep Branch)
open Static.Matrix (rules View)
open StockD4BotRender (entryTag)
open Z3Source (Fm SortTy Tm)
open RichGentzen (E Br Tree)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
variable {X : Type} {u : X → Nat} {v : X → View} {f : X → Fm} {c : X → Br}

open Static (Task Clause Calc)
open StockNatMatrixCov (Cell)
open Static.Matrix (Slot)
open StockIndexedUnifiedPRRawPaintRows (mapVec)

open Numeric (held)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (binary_m)
variable {s : X → SortTy} {a : X → E} {i : X → Nat}

open Numeric (bindScope guard slot guard_rep bind_eval level_val slot_eval)
open Linked (rightF rightT impF applyT rightF_eval rightT_eval impF_eval)
open Closing (proof)

open Numeric
open StockModelSourceGrammar (Parsed)

open Closing (inside check_deny check_affirm check_split check_offer)
open Linked (pairTerm binaryTerm wordTerm secondTerm atTerm Below Covers)

variable {I : M → Prop}

open Static.Occurrence (target inferAt)
open StockD4SourceRoofFactor (neg_cons pos_cons)
open StockD4NominalSourceLegal (nominalScope)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockIndexedSourcePRWell (wfPR)


theorem at_instance (s a f c d : M) (pa : Parsed .term a) (pf : Parsed .formula f)
    (ha : at3 termHasPR a s c = O) (hd : at1 nominalScope d = O) :
    render (instanceAt s a f) d = render f (held s (term a d) d) := by
  have stable : StableScope d := fun _ _ => stable_name _ _ _ hd
  rw [← open_stable_value _ _ _ _ pf stable (stable_term a d pa hd).2]
  exact (open_fullSub f d s a pf pa hd (has_level a s c ha)).symm

def initial (s a b f c d : M) := at1 target.out.pr (pairN (rule s a b f) (pairN c d))

theorem owns (s a b f c d : M) (pa : Parsed .term a) (pb : Parsed .term b)
    (pf : Parsed .formula f) (h : Source 27 (rule s a b f) c d) :
    let C := initial s a b f c d
    let x := term a d
    let y := term b d
    at2 wfPR f (context c s) = O ∧
    memM (sPosM (eqAt s x y)) C = O ∧
    Signed (render f (held s x d)) (render f (held s y d)) C := by
  intro C x y
  obtain ⟨eq,ha,hb,hf⟩ := actual s a b f c d h.1 h.2.2.1
  unfold result at eq
  have frame := surface _ _ _ Z Z _ _ eq
  have P := frame.2.2.2.1
  have N := frame.2.2.2.2
  rw [neg_cons] at N
  rw [pos_cons,pos_cons] at P
  obtain ⟨j,e⟩ := N.here
  obtain ⟨k,r⟩ := P.here
  obtain ⟨l,t⟩ := P.rest.here
  have neg := Anchored.original_membership j
  have pos := Anchored.original_membership k
  have left := Anchored.original_membership l
  rw [e] at neg
  rw [r] at pos
  rw [t] at left
  change memM (sPosM (render (node3M 1 s a b) d)) C = O at pos
  rw [render_equal] at pos
  refine ⟨hf,pos,?_⟩
  rw [← at_instance _ _ _ _ _ pa pf ha h.2.2.2.2,← at_instance _ _ _ _ _ pb pf hb h.2.2.2.2]
  exact ⟨left,neg⟩

#print axioms owns
end StockSponsor.PRA.Delayed.Covariance
