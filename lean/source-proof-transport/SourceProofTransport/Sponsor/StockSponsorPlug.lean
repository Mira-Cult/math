import SourceProofTransport.Sponsor.StockSponsorSpecification
import SourceProofTransport.Sponsor.StockSponsorFolds
import SourceProofTransport.Source.StockNumberProfilePrepared

/-!
**Search terms** · linked Number | pending proof constructor |
defunctionalized Finish | exact continuation | right branch plugging

The next continuation in a Number call follows the right premise of
a split. Keep the entire left proof and the exact remaining bracket.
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
open StockPALeavesSymbolicSix (rightT base shift scale fromOldNumber Tester Finish Program)
open StockPALeavesSymbolicSix renaming close → finishTest


def Rep.StockPALeavesSymbolicThree_impF {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockPALeavesSymbolicThree.impF (a x) (b x) (c x)) := by
  simp only [StockPALeavesSymbolicThree.impF]
  assemble_words

def Rep.StockPALeavesSymbolicThree_impT {a : X → E} {b : X → E} {c : X → Tree} {d : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockPALeavesSymbolicThree.impT (a x) (b x) (c x) (d x)) := by
  simp only [StockPALeavesSymbolicThree.impT]
  assemble_words

def Rep.StockPALeavesSymbolicThree_rightF {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockPALeavesSymbolicThree.rightF (a x) (b x) (c x)) := by
  simp only [StockPALeavesSymbolicThree.rightF,List.cons_append,List.nil_append]
  assemble_words

def Rep.StockPALeavesSymbolicThree_leftT {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockPALeavesSymbolicThree.leftT (a x) (b x) (c x)) := by
  simp only [StockPALeavesSymbolicThree.leftT,List.cons_append,List.nil_append]
  assemble_words

def Rep.StockPALeavesSymbolicThree_testBody {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => StockPALeavesSymbolicThree.testBody (a x)) := by
  simp only [StockPALeavesSymbolicThree.testBody]
  assemble_words

def Rep.StockPALeavesSymbolicThree_stepBody {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => StockPALeavesSymbolicThree.stepBody (a x)) := by
  simp only [StockPALeavesSymbolicThree.stepBody]
  assemble_words

def Rep.StockPALeavesSymbolicThree_invMatrix {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => StockPALeavesSymbolicThree.invMatrix (a x)) := by
  simp only [StockPALeavesSymbolicThree.invMatrix]
  assemble_words

def Rep.StockPALeavesSymbolicThree_moveClose {a : X → E} {b : X → E} {c : X → E} {d : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockPALeavesSymbolicThree.moveClose (a x) (b x) (c x) (d x)) := by
  simp only [StockPALeavesSymbolicThree.moveClose]
  assemble_words

def Rep.StockPALeavesSymbolicThree_numberFrom {a : X → Br} {b : X → E} {c : X → E} {d : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockPALeavesSymbolicThree.numberFrom (a x) (b x) (c x) (d x)) := by
  simp only [StockPALeavesSymbolicThree.numberFrom]
  assemble_words

def Rep.StockPALeavesSymbolicSix_rightT {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockPALeavesSymbolicSix.rightT (a x) (b x) (c x)) := by
  simp only [StockPALeavesSymbolicSix.rightT,List.cons_append,List.nil_append]
  assemble_words

def Rep.StockPALeavesSymbolicSix_stepRaw {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => StockPALeavesSymbolicSix.stepRaw (a x)) := by
  simp only [StockPALeavesSymbolicSix.stepRaw]
  assemble_words

inductive Cap where
  | notT (a : E)
  | notF (a : E)
  | andT (a : E) (b : E)
  | andF (a : E) (b : E) (c : Tree)
  | allT (a : Nat) (b : E) (c : E)
  | fresh (a : Nat) (b : E) (c : Nat)
  | betaT (a : Nat) (b : E) (c : E)
  | betaF (a : Nat) (b : E) (c : E)

def capCode : Cap → Nat
  | .notT a => nodeCode 0 [code a]
  | .notF a => nodeCode 1 [code a]
  | .andT a b => nodeCode 2 [code a,code b]
  | .andF a b c => nodeCode 3 [code a,code b,code c]
  | .allT a b c => nodeCode 4 [code a,code b,code c]
  | .fresh a b c => nodeCode 5 [code a,code b,code c]
  | .betaT a b c => nodeCode 6 [code a,code b,code c]
  | .betaF a b c => nodeCode 7 [code a,code b,code c]

instance : Pack Cap := ⟨capCode⟩

def Rep.Cap_notT {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Cap.notT (a x)) :=
  ⟨args1 0 ha.out⟩

def Rep.Cap_notF {a : X → E}
    (ha : Rep u a) : Rep u (fun x => Cap.notF (a x)) :=
  ⟨args1 1 ha.out⟩

def Rep.Cap_andT {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Cap.andT (a x) (b x)) :=
  ⟨args2 2 ha.out hb.out⟩

def Rep.Cap_andF {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Cap.andF (a x) (b x) (c x)) :=
  ⟨args3 3 ha.out hb.out hc.out⟩

def Rep.Cap_allT {a : X → Nat} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Cap.allT (a x) (b x) (c x)) :=
  ⟨args3 4 ha.out hb.out hc.out⟩

def Rep.Cap_fresh {a : X → Nat} {b : X → E} {c : X → Nat}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Cap.fresh (a x) (b x) (c x)) :=
  ⟨args3 5 ha.out hb.out hc.out⟩

def Rep.Cap_betaT {a : X → Nat} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Cap.betaT (a x) (b x) (c x)) :=
  ⟨args3 6 ha.out hb.out hc.out⟩

def Rep.Cap_betaF {a : X → Nat} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) : Rep u (fun x => Cap.betaF (a x) (b x) (c x)) :=
  ⟨args3 7 ha.out hb.out hc.out⟩

def Cap.wrap : Cap → Tree → Tree
  | .notT a => Tree.notT a
  | .notF a => Tree.notF a
  | .andT a b => Tree.andT a b
  | .andF a b c => Tree.andF a b c
  | .allT a b c => Tree.allT a b c
  | .fresh a b c => Tree.fresh a b c
  | .betaT a b c => Tree.betaT a b c
  | .betaF a b c => Tree.betaF a b c

namespace Wrapping
def notTCase : Rep (fun x : E × Tree => code (Cap.notT x.1,x.2))
    (fun x => Cap.wrap (.notT x.1) x.2) := by
  let p := Rep.ofInput (fun x : E × Tree => (Cap.notT x.1,x.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_notT  t

def notFCase : Rep (fun x : E × Tree => code (Cap.notF x.1,x.2))
    (fun x => Cap.wrap (.notF x.1) x.2) := by
  let p := Rep.ofInput (fun x : E × Tree => (Cap.notF x.1,x.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_notF  t

def andTCase : Rep (fun x : E × E × Tree => code (Cap.andT x.1 x.2.1,x.2.2))
    (fun x => Cap.wrap (.andT x.1 x.2.1) x.2.2) := by
  let p := Rep.ofInput (fun x : E × E × Tree => (Cap.andT x.1 x.2.1,x.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_andT b t

def andFCase : Rep (fun x : E × E × Tree × Tree => code (Cap.andF x.1 x.2.1 x.2.2.1,x.2.2.2))
    (fun x => Cap.wrap (.andF x.1 x.2.1 x.2.2.1) x.2.2.2) := by
  let p := Rep.ofInput (fun x : E × E × Tree × Tree => (Cap.andF x.1 x.2.1 x.2.2.1,x.2.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have c := Rep.extract p.first.out 3 (fun x => x.2.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_andF b c t

def allTCase : Rep (fun x : Nat × E × E × Tree => code (Cap.allT x.1 x.2.1 x.2.2.1,x.2.2.2))
    (fun x => Cap.wrap (.allT x.1 x.2.1 x.2.2.1) x.2.2.2) := by
  let p := Rep.ofInput (fun x : Nat × E × E × Tree => (Cap.allT x.1 x.2.1 x.2.2.1,x.2.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have c := Rep.extract p.first.out 3 (fun x => x.2.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_allT b c t

def freshCase : Rep (fun x : Nat × E × Nat × Tree => code (Cap.fresh x.1 x.2.1 x.2.2.1,x.2.2.2))
    (fun x => Cap.wrap (.fresh x.1 x.2.1 x.2.2.1) x.2.2.2) := by
  let p := Rep.ofInput (fun x : Nat × E × Nat × Tree => (Cap.fresh x.1 x.2.1 x.2.2.1,x.2.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have c := Rep.extract p.first.out 3 (fun x => x.2.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_fresh b c t

def betaTCase : Rep (fun x : Nat × E × E × Tree => code (Cap.betaT x.1 x.2.1 x.2.2.1,x.2.2.2))
    (fun x => Cap.wrap (.betaT x.1 x.2.1 x.2.2.1) x.2.2.2) := by
  let p := Rep.ofInput (fun x : Nat × E × E × Tree => (Cap.betaT x.1 x.2.1 x.2.2.1,x.2.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have c := Rep.extract p.first.out 3 (fun x => x.2.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_betaT b c t

def betaFCase : Rep (fun x : Nat × E × E × Tree => code (Cap.betaF x.1 x.2.1 x.2.2.1,x.2.2.2))
    (fun x => Cap.wrap (.betaF x.1 x.2.1 x.2.2.1) x.2.2.2) := by
  let p := Rep.ofInput (fun x : Nat × E × E × Tree => (Cap.betaF x.1 x.2.1 x.2.2.1,x.2.2.2))
  have a := Rep.extract p.first.out 1 (fun x => x.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have b := Rep.extract p.first.out 2 (fun x => x.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have c := Rep.extract p.first.out 3 (fun x => x.2.2.1)
    (by intro x; rw [show ∀ q : Cap, code q = capCode q from fun _ => rfl,capCode]; simp [inspectNode])
  have t := p.second
  exact a.Tree_betaF b c t

def wrapPR : Rep code (fun x : Cap × Tree => x.1.wrap x.2) := by
  let fs := [notTCase.out.pr,
    notFCase.out.pr,
    andTCase.out.pr,
    andFCase.out.pr,
    allTCase.out.pr,
    freshCase.out.pr,
    betaTCase.out.pr,
    betaFCase.out.pr]
  refine ⟨⟨caseTag (hd (left (.proj 0))) fs,?_⟩⟩
  rintro ⟨c,x⟩
  cases c
  case notT d =>
    rw [case_hit (i:=0) (f:=notTCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact notTCase.out.run (d,x)
  case notF d =>
    rw [case_hit (i:=1) (f:=notFCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact notFCase.out.run (d,x)
  case andT d e =>
    rw [case_hit (i:=2) (f:=andTCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact andTCase.out.run (d,e,x)
  case andF d e f =>
    rw [case_hit (i:=3) (f:=andFCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact andFCase.out.run (d,e,f,x)
  case allT d e f =>
    rw [case_hit (i:=4) (f:=allTCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact allTCase.out.run (d,e,f,x)
  case fresh d e f =>
    rw [case_hit (i:=5) (f:=freshCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact freshCase.out.run (d,e,f,x)
  case betaT d e f =>
    rw [case_hit (i:=6) (f:=betaTCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact betaTCase.out.run (d,e,f,x)
  case betaF d e f =>
    rw [case_hit (i:=7) (f:=betaFCase.out.pr) (by simp only [clock_code,pair_code,
      show ∀ t : Cap, code t = capCode t from fun _ => rfl,capCode,nodeCode]) (by rfl)]
    exact betaFCase.out.run (d,e,f,x)
end Wrapping

abbrev Piece := List Cap × Br
def plugTree (p : Piece) (t : Tree) := p.1.foldr Cap.wrap t
def plug (p : Piece) (f : Finish) := plugTree p (f p.2)
def stitch (p q : Piece) : Piece := (p.1 ++ q.1,q.2)

theorem plug_stitch (p q : Piece) (f : Finish) :
    plug (stitch p q) f = plug p (fun _ => plug q f) := by
  simp [plug,plugTree,stitch,List.foldr_append]

def Rep.Static_plugTree {p : X → Piece} {a : X → Tree} (f : Rep u p) (t : Rep u a) :
    Rep u (fun x => plugTree (p x) (a x)) :=
  Rep.foldRight Cap.wrap Wrapping.wrapPR f.first t

def Rep.Static_stitch {p q : X → Piece} (l : Rep u p) (m : Rep u q) :
    Rep u (fun x => stitch (p x) (q x)) := (l.first.append m.first).pair m.second

#print axioms Rep.Static_plugTree

end StockSponsor.Static
