import StockSponsorPRADelayedVariableDepth

/-!
**Search terms** · variable witness guard | frameAt | pinned offset | Port_variablePlan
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

namespace Key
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

def count (ex : Bool) := if ex then 4 else 3

theorem guard_segment (ex : Bool) (p c b : M) (h : Source (tagOf ex) p c b) :
    Segment (frameAt ex p c b) (lit (count ex)) (at1 rootG (pairN p (pairN c b))) := by
  have out := (Witness.ready ex p c b h).output
  cases ex
  · simp only [Witness.top,Bool.false_eq_true,ite_false] at out
    obtain ⟨_,_,H,_⟩ := surface p c b Z Z _ _ out
    exact ((H.push _).push _).push _
  · simp only [Witness.top,ite_true] at out
    obtain ⟨_,_,H,_⟩ := surface p c b Z Z _ _ out
    exact (((H.push _).push _).push _).push _

def place (ex : Bool) (w q : M) := lit (count ex) ⊕ₚ firstSlotM q (roster w)

theorem locate (ex : Bool) (p c b i : M) (h : Source (tagOf ex) p c b)
    (fit : Visible c (nth p 1) i)
    (read : term (nth p 3) b = readName b (nth p 1) i) :
    let D := frameAt ex p c b
    let j := place ex (pairN p (pairN c b)) (pairN (nth p 1) i)
    let e := guard (nth p 1) (term (nth p 3) b)
    j <ₚ at1 lenPR D ∧ valAtM j D = sPosM e := by
  intro D j e
  obtain ⟨l,v⟩ := guard_hit p c b _ _ fit
  obtain ⟨bound,atj⟩ := guard_segment ex p c b h _ l
  rw [← read] at v
  exact ⟨bound,atj.trans v⟩

def test : PR 1 :=
  one (Static.TmRec.run rules).out.pr (pair (field (left (.proj 0)) 3) .zero)

theorem test_eq (p c b : M) : at1 test (pairN p (pairN c b)) = key (nth p 3) := by
  unfold at1 test
  rw [oneE,pairE,fieldE,leftE,Equations.proj,Equations.zero]
  erw [fstPair,Template.field_nth]; rfl

def variableCode (ex : Bool) : PR 2 :=
  let w : PR 2 := .proj 0
  let D : PR 2 := .proj 1
  let e := field (field D 0) 1
  let t := one Static.Identity.read.out.pr (pair e (pair .zero D))
  let q := one pred (one test w)
  let j := two firstSlotPR q (one inputWord.second.first.Scope_keys.out.pr w)
  three Pin.pinned (add (constant (count ex)) j) t D

theorem variable_eq (ex : Bool) (p c b q : M) (hit : key (nth p 3) = S q) :
    let w := pairN p (pairN c b)
    let D := frameAt ex p c b
    let e := guard (nth p 1) (term (nth p 3) b)
    at2 (variableCode ex) w D = at3 Pin.pinned (place ex w q) (proof e Z D) D := by
  intro w D e
  have a : fieldM (fieldM D 0) 1 = e := by
    unfold D frameAt
    rw [fieldM_cons_zero,sNegM,fieldM_node1_1]
  let g := push w (push D Fin.elim0)
  have h0 : g 0 = w := rfl
  have h1 : g 1 = D := rfl
  change eval (variableCode ex) g = _
  unfold variableCode
  simp only [threeE,addE,constE,twoE,oneE,predE,pairE,fieldE,Equations.proj,h0,h1,Equations.zero,a]
  rw [test_eq,hit,predS]; rfl

#print axioms locate
#print axioms variable_eq
end Key
end StockSponsor.PRA.Delayed
