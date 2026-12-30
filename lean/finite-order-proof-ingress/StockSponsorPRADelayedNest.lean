import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedWitnessGuard

/-!
**Search terms** · nested binder | de Bruijn environment | scope lookup under shift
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


def risen (b : M) := at2 (mapVec riseRow) b Z

theorem read_risen (b s i : M) :
    readName (risen b) s i = liftSlot (readName b s i) := by
  let good := fun w : M => readName (risen (F w)) s (G w) = liftSlot (readName (F w) s (G w))
  have all : ∀ w, good w := by
    apply strongQF
    · unfold good readName risen entries rows foldrM F G liftSlot ePM node2M consN pairN tri
      pra_matrix
    intro w ih
    obtain ⟨b,i,rfl⟩ : ∃ b i, w = pairN b i := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold good at *
    rw [fstPair,sndPair]
    by_cases e : b = Z
    · rw [e,risen,mapVec_Z,read_empty,lift_p]
    obtain ⟨t,a,r,rfl⟩ : ∃ t a r, b = consN (pairN t a) r :=
      ⟨_,_,_,by rw [StockPairRaw.pair_eta,cons_eta _ e]⟩
    have rec' (j : M) (le : j ≤ₚ i) :
        readName (risen r) s j = liftSlot (readName r s j) := by
      have q := ih (pairN r j) (pair_drop (consGrows _ _) le)
      rw [fstPair,sndPair] at q
      exact q
    rw [risen,mapVec_cons,rise_eval]
    by_cases eq : t = s
    · subst t
      by_cases z : i = Z
      · rw [z,read_head,read_head]
      rw [← pos z,read_tail,read_tail]
      exact rec' _ (leTrans (leStep _) (by rw [pos z]; exact leR _))
    · rw [read_skip _ _ _ _ _ eq,read_skip _ _ _ _ _ eq]
      exact rec' _ (leR _)
  have a := all (pairN b i)
  unfold good at a
  rw [fstPair,sndPair] at a
  exact a

theorem bind_zero (b s : M) : readName (bindScope s b) s Z = node1M 1 Z := read_head ..

theorem bind_succ (b s i : M) :
    readName (bindScope s b) s (S i) = liftSlot (readName b s i) :=
  (read_tail ..).trans (read_risen ..)

theorem bind_ne (b t s i : M) (ne : t ≠ s) :
    readName (bindScope t b) s i = liftSlot (readName b s i) :=
  (read_skip _ _ _ _ _ ne).trans (read_risen ..)

def bindStep : PR 2 := pushPR (pair (.proj 0) (StockIndexedUnifiedPRArithmetic.unary 1 .zero))
  (two (mapVec riseRow) (.proj 1) .zero)

def nest (b path : M) := foldrM bindStep path b

theorem nest_empty (b : M) : nest b Z = b := foldrM_Z ..

theorem nest_cons (b t path : M) :
    nest b (consN t path) = bindScope t (nest b path) := by
  unfold nest
  rw [foldrM_cons]
  generalize foldrM bindStep path b = r
  unfold at2 bindStep StockIndexedUnifiedPRArithmetic.unary
  simp only [pushE,pairE,StockWordFields.const_model,Equations.proj,Equations.zero,twoE]
  rfl

def mark : PR 2 := eqIf (.proj 0) (.proj 1) (inc .zero) .zero
def countStep : PR 2 := Aperture.Code.chooseZero (.proj 0) (.proj 1) (inc (.proj 1))
def amount (s path : M) := foldrM countStep (at2 (mapVec mark) path s) Z

theorem amount_empty (s : M) : amount s Z = Z := by rw [amount,mapVec_Z,foldrM_Z]

theorem amount_cons (s t path : M) :
    amount s (consN t path) = if t = s then S (amount s path) else amount s path := by
  unfold amount
  rw [mapVec_cons,foldrM_cons]
  generalize foldrM countStep (at2 (mapVec mark) path s) Z = r
  have em : at2 mark t s = if t = s then S Z else Z := by
    unfold at2 mark
    rw [equalEval,Equations.proj,Equations.proj,incE,Equations.zero]; rfl
  rw [em]
  split <;> unfold at2 countStep <;> rw [chooseE,incE,Equations.proj,Equations.proj]
  · exact condS ..
  · exact condZ ..

#print axioms read_risen
#print axioms nest_cons
#print axioms amount_cons
end Numeric
end StockSponsor.PRA.Delayed
