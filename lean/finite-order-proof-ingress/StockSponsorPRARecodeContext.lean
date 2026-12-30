import StockSponsorPRARecodePayload
import StockSponsorPRADelayedBump
import OriginalSeedRecoder.Transport.ReviewContext

/-!
**Search terms** · de Bruijn environment | native context conversion | sort counts | eigenvariable extension
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open StockModelOrderedCat (size size_cons size_zero)
open Delayed.Roster (bumped bump_size bump_next bump_zero)
open Checker

def env (c : M) := pairN (size c) c

theorem envWidth (c : M) : F (env c) = size c := fstPair _ _

theorem envOK (c : M) : ContextOK (env c) := by
  rw [ContextOK,envWidth,env,sndPair]
  revert c
  apply Delayed.strongQF
  · unfold Rows.width size; pra_matrix
  intro c ih
  by_cases z : c = Z
  · rw [z,Rows.widthNil,size_zero]
  rw [← StockPairRaw.cons_eta c z,Rows.widthCons,size_cons,ih _ (tailSmall z)]

theorem spineInd (r : M → M → Prop) (q : QF (fun w => r (F w) (G w)))
    (nil : ∀ s, r Z s) (zero : ∀ a c, r (consN a c) Z)
    (next : ∀ a c s, r c s → r (consN a c) (S s)) (c s : M) : r c s := by
  have all : ∀ w, r (F w) (G w) := by
    apply Delayed.strongQF _ q
    intro w ih
    obtain ⟨c,s,rfl⟩ : ∃ c s, w = pairN c s := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    rw [fstPair,sndPair]
    by_cases z : c = Z
    · rw [z]; exact nil _
    obtain ⟨a,t,rfl⟩ : ∃ a t, c = consN a t := ⟨_,_,(StockPairRaw.cons_eta c z).symm⟩
    rcases peel s with e|⟨j,rfl⟩
    · rw [e]; exact zero _ _
    have subc := ih _ (Delayed.Numeric.pair_drop (consGrows _ _) (leStep j))
    rw [fstPair,sndPair] at subc
    exact next _ _ _ subc
  simpa only [fstPair,sndPair] using all (pairN c s)

theorem slotAt (c s : M) : Rows.slot s c = valAtM s c := by
  refine spineInd (fun w i => Rows.slot i w = valAtM i w) ?_ ?_ ?_ ?_ c s
  · unfold Rows.slot Exec.getAt valAtM F G Aperture.PRA.head; pra_matrix
  · intro i; rw [Rows.slotNil,valAtM_nil]
  · intro a w; rw [Rows.slotZ,valAtM_cons_Z]
  · intro a w i h; rw [Rows.slotS,valAtM_cons_S,h]

theorem envDepth (c s : M) : depth (env c) s = valAtM s c := by
  rw [depth,env,sndPair]
  exact slotAt _ _

theorem envBump (c s : M) (h : s <ₚ size c) : bump s c = bumped c s := by
  revert h
  refine spineInd (fun w i => i <ₚ size w → bump i w = bumped w i) ?_ ?_ ?_ ?_ c s
  · unfold size bump bumped Rows.slot Exec.getAt Aperture.PRA.head updateM F G pairN tri
    pra_matrix
  · intro i e; rw [size_zero] at e; exact False.elim (noSuccZ _ e)
  · intro a w _; rw [bumpZ,bump_zero]
  · intro a w i ih e
    rw [size_cons] at e
    rw [bumpS,bump_next,ih (lePred e)]

theorem pushed (c s : M) (h : s <ₚ size c) :
    Checker.pushM (env c) s = env (bumped c s) := by
  rw [ctxPush (env c) s (by rw [envWidth]; exact h),envWidth,env,sndPair,envBump _ _ h,env,bump_size]

theorem hit (c s : M) (h : s <ₚ size c) :
    valAtM s (bumped c s) = S (valAtM s c) := by
  rw [← envDepth,← pushed _ _ h,depthHit (s:=s) (envOK c) (by rw [envWidth];exact h),envDepth]

theorem miss (c s i : M) (h : s <ₚ size c) (ne : s ≠ i) :
    valAtM i (bumped c s) = valAtM i c := by
  rw [← envDepth,← pushed _ _ h,depthMiss (envOK _) ne,envDepth]

#print axioms envDepth
#print axioms pushed
#print axioms hit
#print axioms miss
end StockSponsor.PRA.Recode
