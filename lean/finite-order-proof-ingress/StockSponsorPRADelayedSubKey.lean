import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSubTerm

/-!
**Search terms** · fullSubPR | synchronized sort counters | strict table key under binders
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


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

def key (x k : M) := pairN (pairN x k) k

theorem key_lt {a b : M} (lt : a <ₚ b) (k : M) : key a k <ₚ key b k :=
  pair_drop (pair_drop lt (leR _)) (leR _)

theorem key_under {a b : M} (lt : S a <ₚ b) (nz : a ≠ Z) (k : M) :
    key a (S k) <ₚ key b k := by
  have room : a ⊕ₚ S k <ₚ b ⊕ₚ k := by
    unfold LTh
    rw [addS,← addSucc,← addSucc]
    exact leAddRight lt _
  have gap := triGap_M room
  rw [O,addS,addZ] at gap
  have le : S (S k) ≤ₚ a ⊕ₚ S k := by
    conv => rhs; rw [← pos nz,addSucc]
    exact leSucc (leParts' _ _)
  have inner : S (pairN a (S k)) <ₚ pairN b k := by
    unfold LTh pairN
    rw [← addS,← addS]
    have e := leAddLeft (tri (a ⊕ₚ S k)) (leSucc le)
    rw [addS (tri _) (a ⊕ₚ S k)] at e
    exact leTrans e (leTrans gap (leParts _ _))
  have r := combinedKey_M (d:=k) inner (leR O)
  rw [O,addS,addZ] at r
  exact r

def subAt (s w a k : M) := at2 (appendAt fstep) (key a k) (pairN s w)
def fetch (s w a k b i : M) :=
  valAtM (key a k ⊖ₚ S (key b i)) (at2 (tableAt fstep) (key a k) (pairN s w))

theorem fetch_lt (s w a k b i : M) (lt : key b i <ₚ key a k) :
    fetch s w a k b i = subAt s w b i := priorM_tableAtM _ _ lt

theorem sub_root (s w a : M) :
    eval fullSubPR (push a (push s (push Z (push w Fin.elim0)))) = subAt s w a Z := by
  unfold fullSubPR
  simp only [twoE,pairE,Equations.proj,Equations.zero]
  rfl

theorem src_three {k : Nat} (q r u : PR k) (i : Nat) (g : Fin k → M) :
    eval (src3 i q r u) g = node3M i (eval q g) (eval r g) (eval u g) := by
  rw [src3,buildNode,incE,pairE,const_model,pushE,pushE,pushE,Equations.zero]; rfl

theorem sub_step (s w a k : M) (hw : level w = s) :
    let t := fieldM a 0
    let x := fieldM a 1
    let y := fieldM a 2
    let hit := fun z => subTm z s k (at2 shiftTmPR w k)
    let l := fetch s w a k x k
    let r := fetch s w a k y k
    let under := fetch s w a k y (if s = x then S k else k)
    subAt s w a k = if t = lit 0 then a
      else if t = lit 1 then node3M 1 x (hit y) (hit (fieldM a 3))
      else if t = lit 2 then node3M 2 x (hit y) (hit (fieldM a 3))
      else if t = lit 3 then node1M 3 l
      else if t = lit 4 then node2M 4 l r
      else if t = lit 5 then node2M 5 l r
      else if t = lit 6 then node2M 6 l r
      else if t = lit 7 then node2M 7 x under else node2M 8 x under := by
  intro t x y hit l r under
  let tab := at2 (tableAt fstep) (key a k) (pairN s w)
  let g := push (key a k) (push tab (push (pairN s w) Fin.elim0))
  have g0 : g 0 = pairN (pairN a k) k := rfl
  have g1 : g 1 = tab := rfl
  have g2 : g 2 = pairN s w := rfl
  rw [subAt,appendAt_eq]
  change eval fstep g = _
  unfold fstep
  simp only [testTag,equalEval,source_tag,source_field,level_eval,src_one,src_two,src_three,
    StockRawFrameGo.fourEval,priorE,pairE,incE,oneE,twoE,fE,gE,Equations.proj,g0,g1,g2,
    fstPair,sndPair,const_model,hw]
  rfl

#print axioms key_under
#print axioms sub_step
end Numeric
end StockSponsor.PRA.Delayed
