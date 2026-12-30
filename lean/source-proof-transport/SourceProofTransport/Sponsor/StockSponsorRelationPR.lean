import SourceProofTransport.Sponsor.StockSponsorRelationCases
/-!
**Search terms** · numerical source compiler | closed primitive recursion |
mixed polarity relation trees | unbounded finite types | successful
sealed request | exact numerical tree word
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

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open Relate

open StockSetRefutePass (CodeRoof)

namespace Relate

theorem sort_code (s : SortTy) : code s = s.level := rfl

local macro "routeJob" : tactic =>
  `(tactic| simp only [clock_code,readTag,job_code,key,pair_code,sort_code,SortTy.level,
    DRec.shape,descr,nodeCode])

def clauses : Clause code rel result := by
  let t := left (right (.proj 0))
  let requests := Branch.either t natCase.box setCase.box
  let walks := dispatch (readTag t) [readCase.box,selfCase.box,termCase.box,linkCase.box,diagCase.box,flipCase.box,chainCase.box]
  let full := Branch.either (left (.proj 0)) requests walks
  refine ⟨full.entry,full.turn,full.bound,?_⟩
  intro j
  change full.Holds (code j) (rel j) (result j)
  unfold full requests walks t
  cases j
  case ask s l a =>
    apply Branch.first (by routeJob)
    cases s
    case nat => exact Branch.first (by routeJob) (natCase.holds (l,a))
    case set s => exact Branch.second (by routeJob; omega) (setCase.holds (s,l,a))
  case move d s l v =>
    apply Branch.second (by routeJob; omega)
    cases d
    case read a b =>
      exact dispatch_hit (i:=0) (by routeJob) rfl (readCase.holds (a,b,s,l,v))
    case self a =>
      exact dispatch_hit (i:=1) (by routeJob) rfl (selfCase.holds (a,s,l,v))
    case term a =>
      exact dispatch_hit (i:=2) (by routeJob) rfl (termCase.holds (a,s,l,v))
    case link a b c =>
      exact dispatch_hit (i:=3) (by routeJob) rfl (linkCase.holds (a,b,c,s,l,v))
    case diag a b =>
      exact dispatch_hit (i:=4) (by routeJob) rfl (diagCase.holds (a,b,s,l,v))
    case flip a =>
      exact dispatch_hit (i:=5) (by routeJob) rfl (flipCase.holds (a,s,l,v))
    case chain a b =>
      exact dispatch_hit (i:=6) (by routeJob) rfl (chainCase.holds (a,b,s,l,v))

end Relate

open StockIndexedUnifiedPRBadTest (times runTimes)

def Calc.mul (p : Calc u v) (q : Calc u w) : Calc u (fun x => v x * w x) :=
  ⟨two times p.pr q.pr,by intro x; rw [two_run,runTimes,p.run,q.run]⟩

def Rep.scale {s : X → SortTy} (p : Rep u s) : Calc u (fun x => Relate.scale (s x)) :=
  ⟨inc (one (period 3) p.out.pr),by
    intro x; rw [Aperture.Code.incEq,one_run,p.out.run,period_exact]; rfl⟩

def Rep.Relate_solve {s : X → SortTy} {l : X → Bool} {a : X → Need}
    (h : Rep u l) (p : Rep u s) (k : Rep u a) :
    Rep u (fun x => solve (l x) (s x) (a x)) := by
  let j := fun x => Job.ask (s x) (l x) (a x)
  have z : Rep u j := ⟨(Static.K 0).zip (p.pair (h.pair k)).out⟩
  let b := p.scale.mul (((Static.K 3).mul k.Need_d.out).plus (Static.K 2))
  refine ⟨closeBound clauses j z.out b ?_⟩
  exact fun x => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (ht_le (a x).d)) 2)

def Rep.Relate_travel {s : X → SortTy} {l : X → Bool} {d : X → D} {z : X → Link}
    (h : Rep u l) (p : Rep u s) (f : Rep u d) (k : Rep u z) :
    Rep u (fun x => travel (solve (l x) (s x)) (s x) (d x) (z x)) := by
  let j := fun x => Job.move (d x) (s x) (l x) (z x)
  have y : Rep u j := ⟨(Static.K 1).zip (f.pair (p.pair (h.pair k))).out⟩
  let b := p.scale.mul ((((Static.K 7).mul f.out).plus
    ((Static.K 3).mul k.Link_q.out)).plus (Static.K 2))
  refine ⟨closeBound clauses j y.out b ?_⟩
  exact fun x => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left 7 (ht_le (d x))) (Nat.mul_le_mul_left 3 (ht_le (z x).q))) 2)

#print axioms Rep.Relate_solve
#print axioms Rep.Relate_travel
end StockSponsor.Static
