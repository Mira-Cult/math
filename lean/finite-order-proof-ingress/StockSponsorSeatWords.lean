import StockSponsorSourceCompiler
import StockIndexedUnifiedPRRawBad
import StockSponsorSequencePR

/-!
**Search terms** · primitive recursive initial stock | nested conjunction seats |
arithmetic desk polarity | static argument | exact sponsor store |
closed generated program

Use the same inspectPair and sinkArg as the actual emitted program.
The existing rawBadPR decides only a syntactic arithmetic test inside
that constructor. There is no truth oracle for higher-order formulas.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockArithmeticTerminal (bad badRoof)
open StockIndexedUnifiedPRRawBad (rawBadPR badFromWord)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open Erase (sinkArg seatArg seatAll)
open StockLazyShellLocal (canonicalRoot rootHandle)


def Rep.badBit {x : X → E} (p : Rep u x) : Rep u (fun z => bad (x z)) :=
  ⟨p.out.map rawBadPR (fun z => badFromWord (x z))⟩

def Rep.inspect {x : X → E} (p : Rep u x) : Rep u (fun z => inspectPair (x z)) :=
  (p.badBit.Plan_both (Rep.fixed (.use (.slot 0) (.slot 2) : Plan))
    (Rep.fixed (.use (.slot 1) (.slot 3) : Plan))).Plan_split

namespace Sink

def sub := Below (code : E → Nat) code (fun x => code (sinkArg x))

def both (z : E × E) := E.conj z.1 z.2

def pairCase : Task (fun z => code (both z)) (fun z => sub (both z))
    (fun z => sinkArg (both z)) := by
  let t := Rep.ofInput both
  have l := Rep.extract t.out 1 (fun z => z.1)
    (by intro z; change inspectWord (termWord (.conj z.1 z.2)) 1 = _; simp [termWord,inspectNode]; rfl)
  have r := Rep.extract t.out 2 (fun z => z.2)
    (by intro z; change inspectWord (termWord (.conj z.1 z.2)) 2 = _; simp [termWord,inspectNode]; rfl)
  let lhs := Task.call (r:=fun z => sub (both z)) l (fun z => sinkArg z.1) (fun z =>
    ⟨z.1,word_child _ [termWord z.1,termWord z.2] 11 (List.mem_cons_self ..),rfl,rfl⟩)
  let rhs := Task.call (r:=fun z => sub (both z)) r (fun z => sinkArg z.2) (fun z =>
    ⟨z.2,word_child (termWord z.2) [termWord z.1,termWord z.2] 11 (by simp),rfl,rfl⟩)
  exact lhs.thenBoth rhs (fun y a b => ((r.inspect.via id y).Arg_two a b).change (fun _ => rfl))

def rest : Task code sub (fun _ => Arg.one .stop .unit) :=
  (Rep.fixed _).finish

local macro "inspectExpr" : tactic =>
  `(tactic| simp only [readTag,clock_code,
    show ∀ e : E, code e = termWord e from fun _ => rfl,termWord,nodeCode])

def fields : Rep code sinkArg := by
  let b := rest.box
  refine combine code sinkArg (input _) (branch (dispatch (readTag (.proj 0))
    [b,b,b,b,b,b,b,b,b,b,b,pairCase.box,b]) ?_)
  intro x
  cases x
  case p f g => exact dispatch_hit (i:=0) (by inspectExpr) rfl (rest.holds (.p f g))
  case slot f => exact dispatch_hit (i:=1) (by inspectExpr) rfl (rest.holds (.slot f))
  case zero => exact dispatch_hit (i:=2) (by inspectExpr) rfl (rest.holds (.zero))
  case succ f => exact dispatch_hit (i:=3) (by inspectExpr) rfl (rest.holds (.succ f))
  case add f g => exact dispatch_hit (i:=4) (by inspectExpr) rfl (rest.holds (.add f g))
  case mul f g => exact dispatch_hit (i:=5) (by inspectExpr) rfl (rest.holds (.mul f g))
  case abs f g => exact dispatch_hit (i:=6) (by inspectExpr) rfl (rest.holds (.abs f g))
  case bot => exact dispatch_hit (i:=7) (by inspectExpr) rfl (rest.holds (.bot))
  case eq f g => exact dispatch_hit (i:=8) (by inspectExpr) rfl (rest.holds (.eq f g))
  case ap f g => exact dispatch_hit (i:=9) (by inspectExpr) rfl (rest.holds (.ap f g))
  case neg f => exact dispatch_hit (i:=10) (by inspectExpr) rfl (rest.holds (.neg f))
  case conj f g => exact dispatch_hit (i:=11) (by inspectExpr) rfl (pairCase.holds (f,g))
  case all f g => exact dispatch_hit (i:=12) (by inspectExpr) rfl (rest.holds (.all f g))

end Sink

def Rep.sink {x : X → E} (a : Rep u x) : Rep u (fun z => sinkArg (x z)) :=
  Sink.fields.via x a.out

def Rep.seat {x : X → Signed} (a : Rep u x) : Rep u (fun z => seatArg (x z)) := by
  let val (s : Signed) := match s with | .pos e | .neg e => e
  have e := Rep.extract a.out 1 (fun z => val (x z)) (by
    intro z; change inspectWord (signWord (x z)) 1 = _
    cases x z <;> simp only [signWord,inspectNode] <;> rfl)
  refine ((fromCalc (a.out.atField 0)).ifNat (Rep.K 17) (Rep.fixed (Arg.one .stop .unit))
    e.sink).change ?_
  intro z
  change (if inspectWord (signWord (x z)) 0 = 17 then _ else sinkArg (val (x z))) = seatArg (x z)
  cases x z <;> simp only [signWord,inspectNode] <;> rfl

def Rep.deskAt {x : X → Signed} (a : Rep u x) :
    Calc u (fun z => Number.value (desk (x z))) :=
  a.seat.out.combine (Static.K 0) Number.fillPR (fun z =>
    (Number.arg_exact (seatArg (x z)) []).trans (congrArg Number.value (Erase.seat_exact _ _)))

def Rep.storeAt {f : X → Frame} (a : Rep u (fun z => rows (f z))) :
    Calc u (fun z => Number.store (seats (f z))) := by
  let t := Rep.tabulate (fun _ => fun s => Number.value (desk s)) a
    (fromCalc (Rep.item u).deskAt)
  refine t.out.change ?_
  intro z
  rw [ns_eq,Number.store_vec,seats,rows,List.map_map,List.map_map]
  rfl

def Rep.seated {f : X → Frame} {p : X → Plan} (a : Rep u (fun z => rows (f z))) (b : Rep u p) :
    Rep u (fun z => seatAll (f z) (p z)) := by
  let t := Rep.ofInput (id : Signed × Plan → Signed × Plan)
  refine (Rep.foldLeft (fun s q => Plan.push (seatArg s) q)
    (t.first.seat.Plan_push t.second) a b).change ?_
  intro z
  generalize f z = F
  generalize p z = P
  induction F generalizing P with
  | nil => rfl
  | cons r F ih => exact ih _

#print axioms Rep.storeAt
#print axioms Rep.seated
end StockSponsor.Static
