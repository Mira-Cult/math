import StockSponsorPRADelayedClosing
import StockSponsorPRADelayedAtom

/-!
**Search terms** · nominal stack | lookup | closing a slot under an extra binder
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

namespace Closing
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

open Static (shiftStep)
open StockIndexedUnifiedPRRawPlug (plugStep)

def nameTest : PR 2 :=
  let x := PR.proj 0
  pAnd (pEq x (pNode2 0 (field x 1) (field x 2))) (.proj 1)

def Named (l : M) := foldrM nameTest l O = O

theorem named_cons (a l : M) : Named (consN a l) ↔
    a = ePM (fieldM a 1) (fieldM a 2) ∧ Named l := by
  unfold Named
  rw [foldrM_cons]
  let k := foldrM nameTest l O
  let g := push a (push k Fin.elim0)
  have g0 : g 0 = a := rfl
  have g1 : g 1 = k := rfl
  change eval nameTest g = O ↔ _
  rw [nameTest,and_eval,eq_eval,pNode2E,fieldE,fieldE,Equations.proj,Equations.proj,g0,g1]
  rfl

theorem named_more (s n l : M) (h : Named l) : Named (consN (ePM s n) l) := by
  rw [named_cons,ePM,fieldM_node2_1,fieldM_node2_2]
  exact ⟨rfl,h⟩

def fetch (L i : M) :=
  let t := at2 lookupPR i L
  cond t (ePM Z Z) (Aperture.PRA.P t)

theorem fetch_zero (a L : M) : fetch (consN a L) Z = a := by
  simp only [fetch,lookupPR_Z_cons,condS,predS]

theorem fetch_next (a L i : M) : fetch (consN a L) (S i) = fetch L i := by
  simp only [fetch,lookupPR_S_cons]

theorem fetch_nominal (L i : M) (h : Named L) :
    let t := fetch L i
    t = ePM (fieldM t 1) (fieldM t 2) := by
  let good := fun w : M => Named (F w) →
    let t := fetch (F w) (G w)
    t = ePM (fieldM t 1) (fieldM t 2)
  have all : ∀ w, good w := by
    apply strongQF
    · unfold good Named foldrM fetch F G ePM node2M fieldM consN pairN tri
      pra_matrix
    intro w ih
    obtain ⟨b,i,rfl⟩ : ∃ b i, w = pairN b i := ⟨_,_,(StockPairRaw.pair_eta _).symm⟩
    unfold good at *
    rw [fstPair,sndPair]
    intro legal
    by_cases e : b = Z
    · simp only [e,fetch,lookupPR_zero_list,condZ,ePM,fieldM_node2_1,fieldM_node2_2]
    obtain ⟨a,r,rfl⟩ : ∃ a r, b = consN a r := ⟨_,_,(cons_eta _ e).symm⟩
    obtain ⟨ha,hr⟩ := (named_cons _ _).mp legal
    by_cases z : i = Z
    · simp only [z,fetch_zero]; exact ha
    obtain ⟨j,rfl⟩ : ∃ j, i = S j := ⟨_,(pos z).symm⟩
    have q := ih (pairN r j) (Numeric.pair_drop (consGrows _ _) (leStep _))
    rw [fstPair,sndPair] at q
    simp only [fetch_next]; exact q hr
  have a := all (pairN L i)
  unfold good at a
  rw [fstPair,sndPair] at a
  exact a h

#print axioms fetch_nominal
#print axioms named_more
end Closing
end StockSponsor.PRA.Delayed
