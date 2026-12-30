import StockSponsorPRADelayedAfterVariables

/-!
**Search terms** · selfLayout | reflexive line | guarded source variables | linked digits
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

theorem hit_bound {i w : M} (nz : at2 lookupPR i w ≠ Z) : i <ₚ size w := by
  apply (StockModelSourceGrammar.diff_strict ..).mp
  intro e
  have len := len_run_tail w i
  erw [e] at len
  have empty : run tailPR i w = Z := by
    apply Classical.byContradiction
    intro live
    rw [← cons_eta _ live,lenPR_cons] at len
    exact Equations.nz _ len
  rw [lookupPR_eval,show at2 dropPR i w = run tailPR i w from rfl,empty,headPR_Z] at nz
  exact nz rfl

abbrev layout (f : Rep u l) (r : Rep u ctx) (n : Rep u m) :=
  Rep.StockTheoryNatCovKits_selfLayout (ν:=fun x => Static.Scope.names (l x)) f.namesNat r n

theorem nm (f : Rep u l) (i x : M) :
    at1 f.namesNat.out.pr (pairN i x) = readName (at1 f.out.pr x) Z i := by
  rw [Rep.namesNat,Numeric.read_eval,param_rep,item_rep,Rep.sortNat,Calc_K_M,lit_zero]

theorem entry (f : Rep u l) (r : Rep u ctx) (n : Rep u m) (i x : M)
    (fit : i <ₚ size (at1 (layout f r n).out.pr x)) :
    let y := readName (at1 f.out.pr x) Z i
    valAtM i (at1 (layout f r n).out.pr x) = pairN y (pairN (at1 n.out.pr x ⊕ₚ i) (lnReflM y)) := by
  intro y
  unfold layout Rep.StockTheoryNatCovKits_selfLayout at *
  rw [tabulate_eval,range_rep] at fit ⊢
  rw [len_map,indices_size] at fit
  have lt : i <ₚ size (indices (at1 (r.Ctx_depth Rep.sortNat).out.pr x)) := by rw [indices_size]; exact fit
  refine (Anchored.mapAt_lookup _ _ lt).trans ?_
  rw [indices_at _ _ fit,
    binary_m,Rep.Basis_mk,Rep_pair_M,Rep_pair_M,plus_rep,param_rep,item_rep,
    Rep.Line_refl,args1_M,nm]
  rfl

abbrev cell (f : Rep u l) (r : Rep u ctx) (n : Rep u m) :=
  (((layout f r n).param Nat).get? (Rep.item (A:=Nat) u)).getD
    (f.namesNat.Basis_mk (Rep.K 0) f.namesNat.Line_refl)

theorem cell_val (f : Rep u l) (r : Rep u ctx) (n : Rep u m) (i x : M) :
    let y := readName (at1 f.out.pr x) Z i
    ∃ j, at1 (cell f r n).out.pr (pairN i x) = pairN y (pairN j (lnReflM y)) := by
  intro y
  let L := at1 (layout f r n).out.pr x
  let z := ((layout f r n).param Nat).get? (Rep.item (A:=Nat) u)
  have eq : at1 z.out.pr (pairN i x) = at2 lookupPR i L := by
    unfold z Rep.get?
    rw [Calc_combine_M,Rep.nat,item_rep,param_rep]
  by_cases h : at2 lookupPR i L = Z
  · refine ⟨Z,?_⟩
    have e := eq.trans h
    unfold at1 at e
    unfold cell at1 Rep.getD
    rw [chooseE,e,condZ]
    change at1 (f.namesNat.Basis_mk (Rep.K 0) f.namesNat.Line_refl).out.pr (pairN i x) = _
    rw [Rep.Basis_mk,Rep_pair_M,Rep_pair_M,Rep.Line_refl,args1_M,Rep_K_M,lit_zero,nm]
    rfl
  refine ⟨at1 n.out.pr x ⊕ₚ i,?_⟩
  have hit : at1 z.out.pr (pairN i x) = S (valAtM i L) := by
    rw [eq,valAtM_eq_lookup]
    exact (pos h).symm
  exact (Numeric.getD_val _ _ _ _ hit).trans (entry _ _ _ _ _ (hit_bound h))

#print axioms cell_val
#print axioms hit_bound
#print axioms entry
end Linked
end StockSponsor.PRA.Delayed
