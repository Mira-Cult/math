import SourceProofTransport.Sponsor.StockSponsorNumberJobs

/-!
**Search terms** · exact Number compiler | physical ordered bracket |
PR entry bound | linked term certificate | stock source arithmetic
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockPALeavesSymbolicThree (impF impT rightF leftT testBody stepBody invMatrix)
open StockPALeavesSymbolicSix (rightT base shift scale fromOldNumber Tester Finish Program
  stepBase enterT enterF invBranch indBranch guardBranch stepRaw)
open StockPALeavesSymbolicSix renaming close → finishTest

namespace Numerals

local macro "routeJob" : tactic =>
  `(tactic| simp only [clock_code,readTag,job_code,jobKey,pair_code,gauge_code,gaugeCode,
    term_code,word,nodeCode])

def clauses : Task code rel make := by
  let tag := readTag (left (right (.proj 0)))
  let starts := dispatch tag [startGroundCase.box,startPlusCase.box,startTimesCase.box,startCarryCase.box]
  let steps := dispatch tag [stepGroundCase.box,stepPlusCase.box,stepTimesCase.box,stepCarryCase.box]
  let runs := dispatch tag [runOldCase.box,runZeroCase.box,runSuccCase.box,runAddCase.box,runMulCase.box]
  refine branch (dispatch (left (.proj 0)) [starts,steps,runs]) ?_
  intro j
  cases j
  case start p C =>
    cases p
    case ground Q =>
      exact dispatch_hit (i:=0) (by routeJob) rfl
        (dispatch_hit (i:=0) (by unfold tag; routeJob) rfl (startGroundCase.holds (Q,C)))
    case plus a p =>
      exact dispatch_hit (i:=0) (by routeJob) rfl
        (dispatch_hit (i:=1) (by unfold tag; routeJob) rfl (startPlusCase.holds (a,p,C)))
    case times a p =>
      exact dispatch_hit (i:=0) (by routeJob) rfl
        (dispatch_hit (i:=2) (by unfold tag; routeJob) rfl (startTimesCase.holds (a,p,C)))
    case carry c p =>
      exact dispatch_hit (i:=0) (by routeJob) rfl
        (dispatch_hit (i:=3) (by unfold tag; routeJob) rfl (startCarryCase.holds (c,p,C)))
  case step p v C =>
    cases p
    case ground Q =>
      exact dispatch_hit (i:=1) (by routeJob) rfl
        (dispatch_hit (i:=0) (by unfold tag; routeJob) rfl (stepGroundCase.holds (Q,v,C)))
    case plus a p =>
      exact dispatch_hit (i:=1) (by routeJob) rfl
        (dispatch_hit (i:=1) (by unfold tag; routeJob) rfl (stepPlusCase.holds (a,p,v,C)))
    case times a p =>
      exact dispatch_hit (i:=1) (by routeJob) rfl
        (dispatch_hit (i:=2) (by unfold tag; routeJob) rfl (stepTimesCase.holds (a,p,v,C)))
    case carry c p =>
      exact dispatch_hit (i:=1) (by routeJob) rfl
        (dispatch_hit (i:=3) (by unfold tag; routeJob) rfl (stepCarryCase.holds (c,p,v,C)))
  case run t p C =>
    cases t
    case old m n d =>
      exact dispatch_hit (i:=2) (by routeJob) rfl
        (dispatch_hit (i:=0) (by unfold tag; routeJob) rfl (runOldCase.holds (m,n,d,p,C)))
    case zero =>
      exact dispatch_hit (i:=2) (by routeJob) rfl
        (dispatch_hit (i:=1) (by unfold tag; routeJob) rfl (runZeroCase.holds (p,C)))
    case succ a =>
      exact dispatch_hit (i:=2) (by routeJob) rfl
        (dispatch_hit (i:=2) (by unfold tag; routeJob) rfl (runSuccCase.holds (a,p,C)))
    case add a b =>
      exact dispatch_hit (i:=2) (by routeJob) rfl
        (dispatch_hit (i:=3) (by unfold tag; routeJob) rfl (runAddCase.holds (a,b,p,C)))
    case mul a b =>
      exact dispatch_hit (i:=2) (by routeJob) rfl
        (dispatch_hit (i:=4) (by unfold tag; routeJob) rfl (runMulCase.holds (a,b,p,C)))

def body (t : Term) (w : E) (F : Br) :=
  plugTree (make (.run t (.ground w) F)) (.clash w t.value)

theorem body_eq (t : Term) (w : E) (F : Br) :
    body t w F = t.program (base w) F (fun _ => finishTest (base w) t.value) :=
  make_exact (.run t (.ground w) F) (fun _ => finishTest (base w) t.value)

def number (t : Term) (C : Br) : Tree :=
  let v := t.value
  let n := bound C
  let w := E.p 1 n
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let M := E.ap w v
  let F := [pos z,pos (stepBody w),pos i,pos j] ++ rightF G M (neg (E.arr G M) :: C)
  .fresh 1 (testBody v) n
    (impF G M (.andT i j (.andT z (stepBody w) (body t w F))))

end Numerals

open Numerals

def Rep.Numerals_body {t : X → Term} {w : X → E} {f : X → Br}
    (h : Rep u t) (p : Rep u w) (q : Rep u f) :
    Rep u (fun x => body (t x) (w x) (f x)) := by
  let a := h.out
  let b := (((a.plus a).plus (a.plus a)).plus a).plus (Static.K 2)
  have key := h.Job_run p.Gauge_ground q
  have r := Task.root (rank:=weight) clauses key b (by
    intro x
    have z := size_le (t x)
    simp only [weight,load]
    omega)
  exact Rep.Static_plugTree r (p.Tree_clash h.Term_value)

def Rep.Numerals_number {t : X → Term} {c : X → Br} (h : Rep u t) (p : Rep u c) :
    Rep u (fun x => Numerals.number (t x) (c x)) := by
  simp only [Numerals.number,List.cons_append,List.nil_append]
  assemble_words

#print axioms Rep.Numerals_number

end StockSponsor.Static
