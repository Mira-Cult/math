import StockSponsorPRADelayedNumberTree

/-!
**Search terms** · actual numericPlan | numerical guard program | descriptor and tree word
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

abbrev digitRules := Static.Port.digitRules
def digitTable := Static.dispatch StockD4BotRender.entryTag
  [(Static.TmRec.numCase digitRules).box,(Static.TmRec.setVarCase digitRules).box]

theorem digit (d : Rep u tm) (x : M) (tag : fieldM (at1 d.out.pr x) 0 = lit 0) :
    at1 d.Port_digit.out.pr x = fieldM (at1 d.out.pr x) 1 := by
  let a := at1 d.out.pr x
  have val : at1 (Static.TmRec.run digitRules).out.pr (pairN a Z) =
      closeVal digitTable.entry digitTable.turn digitTable.bound
        (Rep.ofInput (id : Tm × Nat → Tm × Nat)).first.out.pr (pairN a Z) := by
    unfold Static.TmRec.run Static.combine
    exact close_eval _ _ _
  rw [Rep.Port_digit,Static.TmRec.applyAt,Rep_ofCode_M,Rep_pair_M,Rep_K_M,lit_zero,val]
  apply no_calls
  unfold digitTable
  refine dispatch_hit_all_M (i:=0) ((fm_tag a Z).trans tag) rfl ?_
  refine pure_all_M ?_
  dsimp only [Task.box,Clause.box,Rep.finish,Rep.into,Calc.pure,id_eq,digitRules,Static.Port.digitRules,
    Static.TmRec.numCase]
  rw [Rep_extract_M,Rep_first_M,Rep_ofInput_M,fstPair]

theorem price (f : Rep u l) (r : Rep u ctx) (d : Rep u tm) (n : Rep u m) (z : Rep u C) (x : M)
    (tag : fieldM (at1 d.out.pr x) 0 = lit 0) :
    at1 (f.Port_numericPlan r d n z).out.pr x =
      fromTreeM (tree (at2 descriptor (fieldM (at1 d.out.pr x) 1) (at1 f.out.pr x)) (at1 z.out.pr x))
        (at1 z.out.pr x) := by
  rw [Rep.Port_numericPlan,Rep_Static_fromTree_M,tree_eval,describe,digit d x tag]

abbrev pairInput := Rep.ofInput (id : Term × Br → Term × Br)
def emitTree := (pairInput.first.Numerals_number pairInput.second).out.pr
def build : PR 2 :=
  let w : PR 2 := .proj 0
  let D : PR 2 := .proj 1
  let p := one Aperture.Code.first w
  let b := one Aperture.Code.second (one Aperture.Code.second w)
  let t := two descriptor (field (field p 3) 1) b
  let a := one emitTree (pair t D)
  mkPR D (pNode1 7 (one fromTreePR (pair a D))) (pNode1 15 a)

theorem tree_word (t D : M) : at1 emitTree (pairN t D) = tree t D := by
  rw [emitTree,tree_eval,pairInput,Rep_first_M,Rep_second_M,Rep_ofInput_M,fstPair,sndPair]

theorem build_eval (p c b D : M) :
    let t := tree (at2 descriptor (fieldM (nth p 3) 1) b) D
    at2 build (pairN p (pairN c b)) D = mk D (planReserveM (fromTreeM t D)) (node1M 15 t) := by
  intro t
  let g := push (pairN p (pairN c b)) (push D Fin.elim0)
  have g0 : g 0 = pairN p (pairN c b) := rfl
  have g1 : g 1 = D := rfl
  change eval build g = _
  unfold build
  simp only [packed,pNode1E,oneE,twoE,pairE,fieldE,fE,gE,Equations.proj,g0,g1,fstPair,sndPair,tree_word]
  rw [Template.field_nth p 3]
  rfl

def NumberCheck (M : Type) [Ops M] [Model M] : Prop :=
  ∀ (ex : Bool) (p c b : M), Source (tagOf ex) p c b →
    nth p 1 = Z → fieldM (nth p 3) 0 = lit 0 → Parsed .numeral (fieldM (nth p 3) 1) →
    fieldM (fieldM (nth p 3) 1) 0 ≠ lit 0 →
    let D := frameAt ex p c b
    treeCheckM (tree (at2 descriptor (fieldM (nth p 3) 1) b) D) D = O

theorem numericCase (ex : Bool) (checked : NumberCheck M) : Key.NumericCase (M:=M) ex build := by
  intro p c b h s tag parsed ne X u L R T N D f r d n z x fr _ tr _ zr y
  unfold y
  rw [build_eval,plan_mk,price f r d n z x (by rw [tr]; exact tag),fr,tr,zr]
  exact ⟨tree_intro (checked ex p c b h s tag parsed ne),rfl⟩

open Aperture.PRA.Object (Derives plain)

theorem afterCode (checked : ∀ (N : Type) [Ops N] [Model N], NumberCheck N)
    (theory : ∀ (N : Type) [Ops N] [Model N], Nominal.Remaining N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix :=
  Key.afterVariables build build
    (fun N _ _ => ⟨numericCase _ (checked N),numericCase _ (checked N)⟩) theory

#print axioms afterCode
#print axioms numericCase
#print axioms price
#print axioms build_eval
end Linked
end StockSponsor.PRA.Delayed
