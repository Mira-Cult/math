import StockSponsorPRADelayedSelfLayout

/-!
**Search terms** · linked descriptor normalization | reflexive source cell | full word equality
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

namespace Linked
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (tableAt)
open Static (code)
open Numeric (describePR nextNum addNum mulNum)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)

def source (f : Rep u l) (r : Rep u ctx) (n : Rep u m) : PR 2 :=
  let h := cell f r n
  Static.binary (h.Basis_atSource.Term_old f.namesNat h.Basis_toTarget).out.pr

theorem source_eq (f : Rep u l) (r : Rep u ctx) (n : Rep u m) (i x : M) :
    let y := readName (at1 f.out.pr x) Z i
    at2 (source f r n) i x = node3M 0 y y (lnReflM y) := by
  intro y
  obtain ⟨j,h⟩ := cell_val f r n i x
  unfold source Rep.Term_old Rep.Basis_atSource Rep.Basis_toTarget
  rw [binary_m,args3_M,nm,Rep_first_M,Rep_second_M,Rep_second_M]
  unfold Rep.fromBasis
  rw [h,fstPair,sndPair,sndPair]

abbrev input := Rep.ofInput (id : Static.Scope → Static.Scope)
def variablePR := Static.binary (input.namesNat.Term_old input.namesNat input.namesNat.Line_refl).out.pr
def descriptor := describePR variablePR

theorem variable_val (i b : M) :
    let y := readName b Z i
    at2 variablePR i b = node3M 0 y y (lnReflM y) := by
  intro y
  unfold variablePR Rep.Term_old
  rw [binary_m,args3_M,Rep.Line_refl,args1_M,nm,input,Rep_ofInput_M]
  rfl

theorem empty (v : PR 2) (u : M) :
    at2 (describePR v) Z u = at2 v Z u := by
  unfold describePR runNum
  rw [appendAt_eq]
  let tab := at2 (tableAt (step v (code Static.Numerals.Term.zero) nextNum addNum mulNum)) Z u
  let g := push (Z : M) (push tab (push u Fin.elim0))
  have g0 : g 0 = Z := rfl
  have g2 : g 2 = u := rfl
  change eval (step v _ nextNum addNum mulNum) g = _
  rw [step,testTag,equalEval,srcTag,oneE,oneE,Equations.proj,g0,fE,predE,predZ,fstZ,
    const_model,lit_zero,ite_eq_left rfl,twoE,srcField,fieldE,oneE,oneE,Equations.proj,
    Equations.proj,g0,g2,predE,gE,predZ,sndZ,fieldM_Z]


theorem normalize (f : Rep u l) (r : Rep u ctx) (n : Rep u m) (x : M) :
    ∀ w, at2 (describePR (source f r n)) w x = at2 descriptor w (at1 f.out.pr x) := by
  apply strongQF
  · pra_matrix
  intro w ih
  unfold descriptor
  by_cases z : w = Z
  · rw [z,empty,empty,source_eq,variable_val]
  have a := ih _ (fieldM_lt_any z 1)
  have b := ih _ (fieldM_lt_any z 2)
  unfold descriptor at a b
  unfold describePR at a b ⊢
  rw [Numeric.step_eq _ _ _ _ _ _ _ z,Numeric.step_eq variablePR _ _ _ _ _ _ z,
    source_eq,variable_val,a,b]

theorem describe {d : X → NumTm} (f : Rep u l) (r : Rep u ctx) (n : Rep u m) (a : Rep u d) (x : M) :
    at1 (Rep.describe (ν:=fun x => Static.Scope.names (l x)) f.namesNat (layout f r n) a).out.pr x =
      at2 descriptor (at1 a.out.pr x) (at1 f.out.pr x) := by
  unfold Rep.describe Static.NumFold.read
  rw [Calc_combine_M,Calc_input_M]
  exact normalize f r n x _

#print axioms normalize
#print axioms describe
end Linked
end StockSponsor.PRA.Delayed
