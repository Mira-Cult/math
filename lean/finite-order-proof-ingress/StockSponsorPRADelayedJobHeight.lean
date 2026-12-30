import StockSponsorPRADelayedNumberOuter

/-!
**Search terms** · recursive job allowance | gauge load | structural numeral height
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

def fivePR {k : Nat} (t : PR k) := add (add (add t t) (add t t)) t
def five (t : M) := ((t ⊕ₚ t) ⊕ₚ (t ⊕ₚ t)) ⊕ₚ t
theorem five_eval {k : Nat} (t : PR k) (v : Fin k → M) :
    eval (fivePR t) v = five (eval t v) := by simp only [fivePR,addE,five]

def loadStep : PR 2 :=
  let p : PR 2 := .proj 0
  let t := field p 0
  let l := priorPR p (field p 4) (.proj 1)
  let v := inc (inc (inc (add l (fivePR (field p 3)))))
  chooseZero t .zero (eqIf t (constant 1) v (eqIf t (constant 2) (inc v) (inc l)))

def loadPR := appendPR loadStep
def load (p : M) := at1 loadPR p

theorem load_eq (p : M) :
    let t := fieldM p 0
    let l := load (fieldM p 4)
    let v := S (S (S (l ⊕ₚ five (fieldM p 3))))
    load p = if t = lit 0 then Z else if t = lit 1 then v else if t = lit 2 then S v else S l := by
  intro t l v
  unfold load loadPR
  rw [appendPR_eq]
  let g := push p (push (at1 (tablePR loadStep) p) Fin.elim0)
  have g0 : g 0 = p := rfl
  have g1 : g 1 = at1 (tablePR loadStep) p := rfl
  change eval loadStep g = _
  simp only [loadStep,chooseE,equalEval,fieldE,Equations.proj,g0,g1,Equations.zero,
    incE,addE,five_eval,priorE,constE,lit_zero,t]
  by_cases h : fieldM p 0 = Z
  · simp only [h,condZ,ite_true]
  have nz : p ≠ Z := fun e => h (by rw [e,fieldM_Z])
  rw [condNZ h,ite_eq_right h,priorM_tableM _ (fieldM_lt_any nz 4)]
  rfl

def height : PR 1 :=
  let tag := left (.proj 0)
  let t := left (right (.proj 0))
  let p := left (right (right (.proj 0)))
  eqIf tag (constant 2) (inc (inc (add (one loadPR p) (fivePR t)))) (one loadPR t)

theorem rank (j a b c : M) :
    at1 height (pairN j (pairN a (pairN b c))) =
      if j = lit 2 then S (S (load b ⊕ₚ five a)) else load a := by
  let g := push (pairN j (pairN a (pairN b c))) Fin.elim0
  have h : g 0 = pairN j (pairN a (pairN b c)) := rfl
  change eval height g = _
  simp only [height,equalEval,leftE,rightE,constE,incE,addE,oneE,five_eval,Equations.proj,h,fstPair,sndPair]
  rfl

def start (p D : M) := pairN Z (pairN p D)
def advance (p v D : M) := pairN O (pairN p (pairN v D))
def work (t p D : M) := pairN (lit 2) (pairN t (pairN p D))

theorem rank_start (p D : M) : at1 height (start p D) = load p := by
  unfold start
  rw [← StockPairRaw.pair_eta D,rank,ite_eq_right (show (Z : M) ≠ lit 2 from lit_ne (a:=0) (by decide))]

theorem rank_advance (p v D : M) : at1 height (advance p v D) = load p := by
  unfold advance
  rw [rank,ite_eq_right (show (O : M) ≠ lit 2 from lit_ne (a:=1) (by decide))]

theorem rank_work (t p D : M) : at1 height (work t p D) = S (S (load p ⊕ₚ five t)) := by
  rw [work,rank,ite_eq_left rfl]

theorem rank_root (t w D : M) : at1 height (job t w D) = allowance t := by
  rw [job,rank,ite_eq_left rfl,load_eq,gauge,fieldM_node2_0,ite_eq_left rfl,addZero]
  unfold allowance
  rw [two_steps,addS,addS,addZ]; rfl

#print axioms load_eq
#print axioms rank_root
end Linked
end StockSponsor.PRA.Delayed
