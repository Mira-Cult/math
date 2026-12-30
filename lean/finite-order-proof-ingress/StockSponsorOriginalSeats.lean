import StockSponsorTheoryLeafPR
import StockSponsorSequencePR
import StockIndexedUnifiedPRRawBad

/-! The initial ordinal store uses signed formulas, not source role names.
Its numerical builder follows strictly smaller conjuncts and reads the exact
ordered roof from the existing occurrence representation. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsorOriginalSeats
open Aperture.Bridge (PR test)
open Aperture.Code (unary one)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Row bracket)
open StockSponsor (V Plan Arg sink desk seats inspectPair stop)
open StockSponsor.Number (arg plan value store store_vec)
open StockSponsor.Static
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectWord inspectNode matchTag matchTagRun)
open StockIndexedUnifiedPRPaint (termWord pushPR runPush)
open StockIndexedUnifiedPRPaintThin (constant constantExact node2 node2Exact node3 node3Exact)
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable appendPR courseCorrect inNodeStrict)
open StockIndexedUnifiedPRRawBad (rawBadPR badFromWord)
open StockIndexedUnifiedFiniteWords (signWord)

def sendLeft : Plan := .use (.slot 0) (.slot 2)
def sendRight : Plan := .use (.slot 1) (.slot 3)

def node1 {n : Nat} (tag : Nat) (a : PR n) : PR n :=
  Aperture.Code.inc (Aperture.Code.pair (constant tag)
    (pushPR a .zero))

theorem node1_run {n : Nat} (tag : Nat) (a : PR n) (g : Fin n → Nat) :
    (node1 tag a).eval g = nodeCode tag [a.eval g] := by
  unfold node1 nodeCode vec
  rw [Aperture.Code.runInc,Aperture.Code.runPair,constantExact]
  simp only [runPush,Aperture.Bridge.PR.eval]
  rfl

def step : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let a := priorPR w (field w 1) t
  let b := priorPR w (field w 2) t
  let ga := one rawBadPR (field w 2)
  let ctrl := node1 12 (node3 8 ga (constant (plan sendLeft)) (constant (plan sendRight)))
  matchTag w 11 (node2 2 ctrl (pushPR a (pushPR b .zero)))
    (constant (value stop))

def model (w t : Nat) : Nat :=
  let f := inspectWord w
  if f 0 = 11 then
    nodeCode 2 [nodeCode 12 [nodeCode 8 [unary rawBadPR (f 2),
       plan sendLeft,plan sendRight]],
       vec [inspectWord t (w-(f 1+1)),inspectWord t (w-(f 2+1))]]
  else value stop

theorem step_run (w t : Nat) : test step w t = model w t := by
  unfold test step model
  simp only [matchTagRun,node1_run,node2Exact,node3Exact,fieldRun,priorEval,
    constantExact,Aperture.Code.runOne,runPush,Aperture.Bridge.PR.eval,vec]
  rfl

def SinkRel (w z : Nat) : Prop :=
  ∀ a : E, termWord a = w → z = value (sink a)

theorem step_exact (w t : Nat) (old : OnTable SinkRel w t) :
    SinkRel w (test step w t) := by
  intro a e
  subst w
  rw [step_run]
  cases a
  case conj a b =>
    have al : termWord a < termWord (.conj a b) := inNodeStrict 11 _ _ (by simp)
    have bl : termWord b < termWord (.conj a b) := inNodeStrict 11 _ _ (by simp)
    have ea := old _ al a rfl
    have eb := old _ bl b rfl
    simp only [termWord] at ea eb
    simp [model,termWord,inspectNode,ea,eb,badFromWord,sink,value,plan,store,
      sendLeft,sendRight,inspectPair,vec]
  all_goals simp [model,termWord,inspectNode,sink]

def sinkPR : PR 1 := appendPR step

theorem sink_exact (a : E) : unary sinkPR (termWord a) = value (sink a) :=
  courseCorrect step SinkRel step_exact _ a rfl

def deskPR : PR 1 :=
  matchTag (.proj 0) 18 (one sinkPR (field (.proj 0) 1)) (constant (value stop))

theorem desk_exact (s : Signed) : unary deskPR (signWord s) = value (desk s) := by
  unfold unary deskPR
  rw [matchTagRun,Aperture.Code.runOne,fieldRun,constantExact]
  change (if inspectWord (signWord s) 0 = 18 then
    unary sinkPR (inspectWord (signWord s) 1) else value stop) = _
  cases s <;> simp [signWord,inspectNode,desk,sink_exact]

def seatWord (B : Br) := vec (B.map fun s => value (desk s))

theorem seatWord_rows (F : Frame) : seatWord (bracket F) = store (seats F) := by
  rw [store_vec]
  simp only [seatWord, bracket, seats, List.map_map]
  rfl

def forRoof {X : Type} {u : X → Nat} {B : X → Br} (b : Rep u B) :
    Calc u (fun x => seatWord (B x)) := by
  let valueAt : Rep (fun z : Signed × X => Aperture.Batch.encode (code z.1) (u z.2))
      (fun z => value (desk z.1)) :=
    fromCalc (((input _).fst (v:=fun z : Signed × X => code z.1)
      (w:=fun z => u z.2)).map deskPR (fun z => desk_exact z.1))
  exact ((b.tabulate (fun _ s => value (desk s)) valueAt).out).change
    (fun x => by
      change vec (List.map id _) = seatWord (B x)
      rw [List.map_id_fun]
      rfl)

def occurrenceSeats : Calc Occurrence.key (fun n =>
    store (seats n.frame)) :=
  (forRoof Occurrence.target).change (fun n => seatWord_rows n.frame)

#print axioms sink_exact
#print axioms desk_exact
#print axioms occurrenceSeats
end StockSponsorOriginalSeats
