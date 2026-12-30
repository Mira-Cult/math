import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedNest

/-!
**Search terms** · binder depth | outer name | inner slot | sorted de Bruijn index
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


def raiseOne : PR 1 := two (appendAt Static.shiftStep) (pair (.proj 0) .zero) .zero
def raiseBy (n x : M) := run raiseOne n x
def depth (path : M) := at1 lenPR path

theorem raise_zero (x : M) : raiseBy Z x = x := runZ ..

theorem raise_succ (n x : M) : raiseBy (S n) x = liftSlot (raiseBy n x) := by
  unfold raiseBy
  rw [runS]
  generalize run raiseOne n x = v
  unfold at1 raiseOne
  rw [twoE,pairE,Equations.proj,Equations.zero]
  rfl

theorem raise_fixed (x n : M) (h : liftSlot x = x) : raiseBy n x = x := by
  refine Model.induction (fun k => raiseBy k x = x) (by unfold raiseBy run; pra_matrix)
    (raise_zero _) ?_ n
  intro i ih
  rw [raise_succ,ih,h]

theorem raise_slot (n : M) : raiseBy n (node1M 1 Z) = node1M 1 n := by
  refine Model.induction (fun k => raiseBy k (node1M 1 Z) = node1M 1 k)
    (by unfold raiseBy run node1M consN pairN tri; pra_matrix) (raise_zero _) ?_ n
  intro i ih
  rw [raise_succ,ih,lift_slot]

theorem outer (s i b path : M) :
    readName (nest b path) s (i ⊕ₚ amount s path) = raiseBy (depth path) (readName b s i) := by
  refine strongQF (fun w => readName (nest b w) s (i ⊕ₚ amount s w) =
    raiseBy (depth w) (readName b s i)) ?_ ?_ path
  · unfold readName entries rows nest amount depth raiseBy run foldrM ePM node2M consN pairN tri
    pra_matrix
  intro w ih
  by_cases z : w = Z
  · rw [z,nest_empty,amount_empty,addZ,depth,lenPR_Z,raise_zero]
  obtain ⟨t,r,rfl⟩ : ∃ t r, w = consN t r := ⟨_,_,(cons_eta w z).symm⟩
  rw [nest_cons,amount_cons,depth,lenPR_cons,raise_succ]
  by_cases e : t = s
  · rw [ite_eq_left e,e,addS,bind_succ,ih r (consGrows _ _),depth]
  · rw [ite_eq_right e,bind_ne _ _ _ _ e,ih r (consGrows _ _),depth]

def Inside (a b s w i : M) :=
  let x := readName (nest a w) s i
  x = readName (nest b w) s i ∧ x = node1M 1 (fieldM x 1) ∧ fieldM x 1 <ₚ depth w

theorem inside (a b s w i : M) (lt : i <ₚ amount s w) : Inside a b s w i := by
  let p := fun v : M => G v <ₚ amount s (F v) → Inside a b s (F v) (G v)
  have all : ∀ v, p v := by
    apply strongQF
    · unfold p Inside LTh LEq depth readName entries rows amount nest foldrM G F fieldM
        ePM node1M node2M consN pairN tri
      pra_matrix
    intro v ih
    obtain ⟨r,j,rfl⟩ : ∃ r j, v = pairN r j := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold p at *
    rw [fstPair,sndPair]
    intro l
    by_cases z : r = Z
    · rw [z,amount_empty] at l
      exact False.elim (noSuccZ _ l)
    obtain ⟨t,q,rfl⟩ : ∃ t q, r = consN t q := ⟨_,_,(cons_eta r z).symm⟩
    have go (k : M) (le : k ≤ₚ j) (lt : k <ₚ amount s q)
        (ea : readName (nest a (consN t q)) s j = liftSlot (readName (nest a q) s k))
        (eb : readName (nest b (consN t q)) s j = liftSlot (readName (nest b q) s k)) :
        Inside a b s (consN t q) j := by
      have rec' := ih (pairN q k) (pair_drop (consGrows _ _) le)
      rw [fstPair,sndPair] at rec'
      obtain ⟨eq,slot,lo⟩ := rec' lt
      dsimp only [Inside]
      rw [ea,eb,← eq,slot,lift_slot,fieldM_node1_1,depth,lenPR_cons]
      exact ⟨rfl,rfl,leSucc lo⟩
    rw [amount_cons] at l
    by_cases e : t = s
    · rw [ite_eq_left e] at l
      subst t
      by_cases jz : j = Z
      · dsimp only [Inside]
        rw [jz,nest_cons,nest_cons,bind_zero,bind_zero,fieldM_node1_1,depth,lenPR_cons]
        exact ⟨rfl,rfl,leSucc (leZ _)⟩
      obtain ⟨k,rfl⟩ : ∃ k, j = S k := ⟨_,(pos jz).symm⟩
      exact go k (leStep _) (lePred l) (by rw [nest_cons,bind_succ]) (by rw [nest_cons,bind_succ])
    · rw [ite_eq_right e] at l
      exact go j (leR _) l (by rw [nest_cons,bind_ne _ _ _ _ e]) (by rw [nest_cons,bind_ne _ _ _ _ e])
  have z := all (pairN w i)
  unfold p at z
  rw [fstPair,sndPair] at z
  exact z lt

#print axioms outer
#print axioms inside
end Numeric
end StockSponsor.PRA.Delayed
