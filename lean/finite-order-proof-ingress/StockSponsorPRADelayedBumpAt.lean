import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedBump

/-!
**Search terms** · pushed context lookup | restoration of inherited guard indices
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

namespace Roster
open Static (Rep)

open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelOrderedCat (size len_map)
open StockRawAppend (app app_cons app_zero)
open Numeric (mergeList merge_eval)
open Static (binary)
variable {X : Type} {u : X → Nat} {c : X → Z3Source.Ctx}

open StockIndexedSourcePRContext (pushStep)
open StockIndexedUnifiedPRTable (tablePR)

def BumpAt (c s t : M) :=
  (s = t → valAtM t (bumped c s) = S (valAtM t c)) ∧
  ((s = t → False) → valAtM t (bumped c s) = valAtM t c)

theorem bump_at (c s t : M) (lt : t <ₚ size c) : BumpAt c s t := by
  let p := fun w : M => G (G w) <ₚ size (F w) → BumpAt (F w) (F (G w)) (G (G w))
  have all : ∀ w, p w := by
    apply strongQF
    · unfold p BumpAt size valAtM run Aperture.PRA.head bumped F G pairN tri LTh LEq
      pra_matrix
    intro w ih
    obtain ⟨c,s,t,rfl⟩ : ∃ c s t, w = pairN c (pairN s t) :=
      ⟨_,_,_,by rw [StockPairRaw.pair_eta,StockPairRaw.pair_eta]⟩
    unfold p at *
    rw [fstPair,sndPair,fstPair,sndPair]
    intro fit
    by_cases z : c = Z
    · rw [z,StockModelOrderedCat.size_zero] at fit
      exact False.elim (noSuccZ _ fit)
    obtain ⟨a,r,rfl⟩ : ∃ a r, c = consN a r := ⟨_,_,(cons_eta _ z).symm⟩
    by_cases sz : s = Z
    · subst s
      unfold BumpAt
      rw [bump_zero]
      constructor
      · intro e; rw [← e,valAtM_cons_Z,valAtM_cons_Z]
      intro ne
      rw [← pos (Ne.symm ne),valAtM_cons_S,valAtM_cons_S]
    obtain ⟨j,rfl⟩ : ∃ j, s = S j := ⟨_,(pos sz).symm⟩
    by_cases tz : t = Z
    · subst t
      unfold BumpAt
      rw [bump_next,valAtM_cons_Z,valAtM_cons_Z]
      exact ⟨fun e => False.elim (Equations.nz _ e),fun _ => rfl⟩
    obtain ⟨i,rfl⟩ : ∃ i, t = S i := ⟨_,(pos tz).symm⟩
    have le := Numeric.pair_drop (show j <ₚ S j from leR _) (leStep i)
    have sub := ih _ (Numeric.pair_drop (consGrows _ _) (leTrans (leStep _) le))
    rw [fstPair,sndPair,fstPair,sndPair] at sub
    rw [StockModelOrderedCat.size_cons] at fit
    have e := sub (lePred fit)
    unfold BumpAt
    rw [bump_next,valAtM_cons_S,valAtM_cons_S]
    exact ⟨fun eq => e.1 (Equations.inj _ _ eq),fun ne => e.2 (fun eq => ne (congrArg S eq))⟩
  have h := all (pairN c (pairN s t))
  unfold p at h
  rw [fstPair,sndPair,fstPair,sndPair] at h
  exact h lt

def Visible (c t i : M) := t <ₚ size c ∧ i <ₚ valAtM t c

theorem inherited (c s t i : M) (fit : Visible (bumped c s) t i) (ne : s ≠ t) :
    Visible c t i := by
  obtain ⟨a,b⟩ := fit
  rw [bump_size] at a
  rw [(bump_at c s t a).2 ne] at b
  exact ⟨a,b⟩

theorem older (c s i : M) (fit : Visible (bumped c s) s (S i)) :
    Visible c s i := by
  obtain ⟨a,b⟩ := fit
  rw [bump_size] at a
  rw [(bump_at c s s a).1 rfl] at b
  exact ⟨a,lePred b⟩

#print axioms bump_at
#print axioms inherited
#print axioms older
end Roster
end StockSponsor.PRA.Delayed
