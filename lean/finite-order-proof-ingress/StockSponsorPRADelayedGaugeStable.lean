import StockSponsorPRADelayedGauge

/-!
**Search terms** · stable gauge argument | replacement under beta | column closure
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

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

open NumberLocal (opcode)

open Closing (inside check_clash check_offer check_deny check_affirm check_inst check_split)
open Numeric (Stable slot)

open Static (Cap)

open Numeric (liftSlot lift_p slot_self plug_p plug_ap plug_arr plug_succ)

open NumberLocal (argPR linePR score argOnce)
variable {gp : X → Gauge} {line : X → Line}

open Numeric (plug_add plug_mul)

def verifyRow : PR 2 :=
  pAnd (two termOkPR .zero (one Aperture.Code.second (.proj 0))) (.proj 1)
def Clean (xs : M) := foldrM verifyRow xs O = O

theorem clean_cons (r xs : M) : Clean (consN r xs) ↔ Numeric.Safe Z (G r) ∧ Clean xs := by
  unfold Clean
  rw [foldrM_cons]
  let g := push r (push (foldrM verifyRow xs O) Fin.elim0)
  change eval verifyRow g = O ↔ _
  rw [verifyRow,and_eval,twoE,Equations.zero,oneE,Equations.proj,Equations.proj,gE,termOkM_iff]
  rfl

theorem clean_zero : Clean (Z : M) := foldrM_Z ..

theorem fold_induction (P : M → M → Prop)
    (hp : QF (fun x => P (F x) (G x)))
    (base : ∀ x, P Z x)
    (step : ∀ r xs x, P xs (argOnce r x) → P (consN r xs) x) :
    ∀ xs a, P xs a := by
  let next := fun x : M => pairN (Aperture.PRA.tail (F x)) (argOnce (Aperture.PRA.head (F x)) (G x))
  have all : ∀ x, P (F x) (G x) := by
    apply descendQF _ F next hp
    · unfold F; pra_matrix
    · unfold next argOnce Aperture.PRA.cond eAddM eMulM node2M consN pairN tri
      unfold Aperture.PRA.head Aperture.PRA.tail F G
      pra_matrix
    intro x bad
    by_cases z : F x = Z
    · rw [z] at bad; exact False.elim (bad (base _))
    unfold next
    rw [fstPair,sndPair]
    exact ⟨fun h => bad (by exact (cons_eta _ z) ▸ step _ _ _ h),
      by conv => rhs; rw [← cons_eta _ z]
         exact consGrows ..⟩
  intro xs a
  have h := all (pairN xs a)
  rwa [fstPair,sndPair] at h

theorem fold_safe (d xs a : M) (ok : Clean xs) (h : Numeric.Safe d a) : Numeric.Safe d (fold xs a) := by
  revert ok h
  apply fold_induction (fun ys x => Clean ys → Numeric.Safe d x → Numeric.Safe d (fold ys x))
  · unfold Clean fold score Numeric.Safe wfEM closedEM foldrM StockModelOrderedCat.size F G pairN tri run
    pra_matrix
  · intro x _ hx; rwa [fold_zero]
  intro r ys x ih clean safe
  obtain ⟨hr,hy⟩ := (clean_cons ..).mp clean
  rw [fold_cons]
  apply ih hy
  unfold argOnce
  by_cases z : F r = Z
  · rw [z,condZ]; exact (hr.mono (leZ d)).add safe
  rw [condNZ z]; exact (hr.mono (leZ d)).mul safe

theorem plug_fold (v xs a : M) (ok : Clean xs) :
    plugM v Z (fold xs a) = fold xs (plugM v Z a) := by
  revert ok
  apply fold_induction (fun ys x => Clean ys → plugM v Z (fold ys x) = fold ys (plugM v Z x))
  · unfold Clean fold score plugM foldrM StockModelOrderedCat.size F G pairN tri run
    pra_matrix
  · intro x _; rw [fold_zero,fold_zero]
  intro r ys x ih clean
  obtain ⟨hr,hy⟩ := (clean_cons ..).mp clean
  rw [fold_cons,fold_cons,ih hy]
  unfold argOnce
  by_cases z : F r = Z
  · rw [z,condZ,condZ,plug_add,hr.plug]
  rw [condNZ z,condNZ z,plug_mul,hr.plug]

#print axioms fold_safe
#print axioms plug_fold
end Linked
end StockSponsor.PRA.Delayed
