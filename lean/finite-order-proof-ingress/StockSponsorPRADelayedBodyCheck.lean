import StockSponsorPRADelayedJobInduction

/-!
**Search terms** · BodyCheck | numerical witnesses | allL exR | source guards | remaining providers
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section

open Closing (inside)
open StockWordFields (nth)
open Witness (frameAt)

theorem root_context (D n v : M) : Roots D n (context (ePM O n) v D) := by
  refine ⟨?_,memM_cons_tail (memM_cons_tail (inside ..)),memM_cons_tail (inside ..),inside ..⟩
  iterate 9 apply Keeps.push
  exact keeps_self _

theorem Setup.run (u : Setup D n P Q) (t H T : M) (ok : P t) (root : Roots D n H) :
    Offers t n H T := by
  let p := gauge (ePM O n)
  have w := (u.all (pairN (work t p H) T)).2.2
  simp only [work,fstPair,sndPair] at w
  have v := w trivial ok u.gauges.ground root ((pending_ground ..).mpr root.2.2.2)
  unfold p at v
  rw [groundView] at v
  exact v

theorem body_check (M : Type) [Ops M] [Model M] : BodyCheck M := by
  intro ex p c b src s tag _ _ D t w H
  let n := brRoofM D
  obtain ⟨A,hA,a⟩ := terms D
  obtain ⟨B,hB,g⟩ := gauges (ePM O n) hA
  have u : Setup D n A B := ⟨a,g,hA,hB⟩
  have ok : A t := original_term ex p c b src s tag hA a
  apply accept
  · iterate 4 apply memM_cons_tail
    exact inside ..
  exact u.run t H _ ok (root_context ..)

theorem numbers (M : Type) [Ops M] [Model M] : NumberCheck M :=
  number_check (body_check M)

open Aperture.PRA.Object (Derives plain)

theorem afterNumbers (theory : ∀ (N : Type) [Ops N] [Model N], Nominal.Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  afterCode numbers theory

#print axioms Setup.run
#print axioms body_check
#print axioms numbers
#print axioms afterNumbers
end
end StockSponsor.PRA.Delayed.Linked
