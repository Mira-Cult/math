import StockSponsorBilledSplit
/-!
**Search terms** · PR cut rotation | branch slots | numerical fork
combinators | complete original shell opcodes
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

open StockLazyShellLocal (View sideG sideL sideR seekKid splitFrame)
open StockLazyTerminal (prepare exactRead)
open StockLazyUnifiedPreparation (guardWidth)
open StockLazyUnifiedFront (thinView)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockIndexedCutTree.Full.Graft.LazyView (dropSlot)
open StockIndexedCutTree.Full.Graft.LazyStructural
open StockIndexedCutTree.Full.Graft.LazyExchange
open StockLazyStructuralRun (unfocusView focusInput)
open StockIndexedSponsorForkQuotient (listOf routeLength)
open Paths
open Rules


open StockLazyShellLocal (Shell CutInput AndInput revealCut revealAnd revealCutHeader
  revealAndHeader revealAuthCut revealAuthAnd childCursor)
open StockIndexedCutTree.Full.Graft.LazyView (castThin_mpr_index moveThin_cast andRoute)
open StockIndexedCutTree.Full.Graft.Deferred (branchSlot rotateSlot)
open StockIndexedSponsorForkQuotient (signedCut signedBoth exactCutWrite exactAndWrite
  shellPlan numerical)


def Rep.rot (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => rotateSlot (v x) (w x)) :=
  i.ifLt p (i.sum (Rep.K 1)) (i.ifNat p (Rep.K 0) i)

def Rep.branchAt (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => branchSlot (v x) (w x)) :=
  i.ifNat p (Rep.K 0) (i.sum (Rep.K 1))

def Rep.rotated (p : Rep u v) (d : Rep u w) :
    Rep u (fun x => numerical rotateSlot (v x) (w x)) :=
  Rep.tabulate _ ((p.sum (Rep.K 1)).sum d).List_range ((p.param Nat).rot (Rep.item u))

def Rep.branched (p : Rep u v) (d : Rep u w) :
    Rep u (fun x => numerical branchSlot (v x) (w x)) :=
  Rep.tabulate _ ((p.sum (Rep.K 1)).sum d).List_range ((p.param Nat).branchAt (Rep.item u))

def Rep.Rules_cut {q : X → Setting} {a b : X → Return}
    (s : Rep u q) (l : Rep u a) (r : Rep u b) :
    Rep u (fun x => Rules.cut (q x) (a x) (b x)) := by
  let g := s.first.Paths_left0
  let p := s.second.second.Seq_ant.length
  let d := s.second.second.Seq_suc.length
  exact (((g.sum p).rotated d).StockSponsor_thin l.second).StockSponsor_cut
    ((g.rotated (p.sum d)).StockSponsor_thin r.second)

def Rep.Rules_andR {q : X → Setting} {a b : X → Return}
    (s : Rep u q) (l : Rep u a) (r : Rep u b) :
    Rep u (fun x => Rules.andR (q x) (a x) (b x)) := by
  let p := s.first.Paths_right0 s.second.second
  let ids := p.branched (s.second.second.Seq_suc.length.diff (Rep.K 1))
  exact p.StockSponsor_offer (ids.StockSponsor_thin l.second) (ids.StockSponsor_thin r.second)

namespace Rules

def mkCut (x : (Fm × Pf × Pf)) := Pf.cut x.1 x.2.1 x.2.2

def caseCut : Task (At.word (shape:=mkCut)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkCut)
  let l := At.operand (shape:=mkCut) 2 (fun z => z.2.1)
    (by intro z; unfold mkCut; rw [proof,source_node,inspectNode]; rfl)
  let r := At.operand (shape:=mkCut) 3 (fun z => z.2.2)
    (by intro z; unfold mkCut; rw [proof,source_node,inspectNode]; rfl)
  let uses := Rep.item (A:=Return × Return) (At.word (shape:=mkCut))
  refine binaryPrice (n:=At.n) (g:=fun z => cut z.scene)
    (t.Rules_same l) (t.Rules_same r)
    ((t.param (Return × Return)).Rules_cut uses.first uses.second) ?_ ?_
    (fun z => cut_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2.1) (by
      intro x; unfold mkCut; simp only [proof]
      exact nodeArgSmaller (by simp))
  · intro z
    exact z.lower (fun x => x.2.2) (by
      intro x; unfold mkCut; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkAndR (x : (Pf × Pf)) := Pf.andR x.1 x.2

def caseAndR : Task (At.word (shape:=mkAndR)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkAndR)
  let l := At.operand (shape:=mkAndR) 1 (fun z => z.1)
    (by intro z; unfold mkAndR; rw [proof,source_node,inspectNode]; rfl)
  let r := At.operand (shape:=mkAndR) 2 (fun z => z.2)
    (by intro z; unfold mkAndR; rw [proof,source_node,inspectNode]; rfl)
  let uses := Rep.item (A:=Return × Return) (At.word (shape:=mkAndR))
  refine binaryPrice (n:=At.n) (g:=fun z => andR z.scene)
    (t.Rules_same l) (t.Rules_same r)
    ((t.param (Return × Return)).Rules_andR uses.first uses.second) ?_ ?_
    (fun z => andR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.1) (by
      intro x; unfold mkAndR; simp only [proof]
      exact nodeArgSmaller (by simp))
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkAndR; simp only [proof]
      exact nodeArgSmaller (by simp))


#print axioms caseCut
#print axioms caseAndR
end Rules
end StockSponsor.Static
