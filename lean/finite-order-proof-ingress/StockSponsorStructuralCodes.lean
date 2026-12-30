import StockSponsorStructuralPrices
/-!
**Search terms** · numerical permutations | skip or duplicate | contraction
and exchange | finite range tabulation | source pullback prices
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


def Rep.ifLe [Pack A] {a b : X → A}
    (f : Rep u v) (g : Rep u w) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if v x ≤ w x then a x else b x) :=
  ((f.diff g).ifNat (Rep.K 0) l m).change (fun _ => by simp only [Nat.sub_eq_zero_iff_le])

def Rep.ifLt [Pack A] {a b : X → A}
    (f : Rep u v) (g : Rep u w) (l : Rep u a) (m : Rep u b) :
    Rep u (fun x => if v x < w x then a x else b x) :=
  (f.sum (Rep.K 1)).ifLe g l m

def Rep.skipSlot (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => dropSlot (v x) (w x)) := i.ifLt p i (i.sum (Rep.K 1))

def Rep.doubleSlot (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => duplicateSlot (v x) (w x)) := i.ifLe p i (i.diff (Rep.K 1))

def Rep.focusBefore (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => focusSlot (v x) (w x)) :=
  (i.ifNat (Rep.K 0) p (p.skipSlot (i.diff (Rep.K 1)))).change
    (fun x => by cases w x <;> simp [focusSlot])

def Rep.reorder {b : X → Nat} (t : Rep u b) (p : Rep u v) (i : Rep u w) :
    Rep u (fun x => focusAfter (b x) (v x) (w x)) :=
  i.ifLt t i (t.sum (p.focusBefore (i.diff t)))

def Rep.pulled {δ : X → Nat → Nat} {q : X → Setting} {a : X → Return}
    (s : Rep u q) (b : Rep u a)
    (index : Rep (fun z : Nat × X => encode (code z.1) (u z.2)) (fun z => δ z.2 z.1)) :
    Rep u (fun x => redirected (δ x) (q x).1 (a x)) :=
  (Rep.tabulate δ ((s.first.Paths_right0 b.first).sum b.first.Seq_suc.length).List_range
    index).StockSponsor_thin b.second

def Rep.Rules_wkL {q : X → Setting} {a : X → Return}
    (s : Rep u q) (b : Rep u a) :
    Rep u (fun x => Rules.wkL (q x) (a x)) :=
  s.pulled b ((s.first.Paths_left0.param Nat).skipSlot (Rep.item u))

def Rep.Rules_wkR {q : X → Setting} {a : X → Return}
    (s : Rep u q) (b : Rep u a) :
    Rep u (fun x => Rules.wkR (q x) (a x)) :=
  s.pulled b (((s.first.Paths_right0 s.second.second).param Nat).skipSlot (Rep.item u))

def Rep.Rules_ctrL {q : X → Setting} {a : X → Return}
    (s : Rep u q) (b : Rep u a) :
    Rep u (fun x => Rules.ctrL (q x) (a x)) :=
  s.pulled b ((s.first.Paths_left0.param Nat).doubleSlot (Rep.item u))

def Rep.Rules_ctrR {q : X → Setting} {a : X → Return}
    (s : Rep u q) (b : Rep u a) :
    Rep u (fun x => Rules.ctrR (q x) (a x)) :=
  s.pulled b (((s.first.Paths_right0 s.second.second).param Nat).doubleSlot (Rep.item u))

def Rep.Rules_unfocusL {q : X → Setting} {a : X → Return}
    (s : Rep u q) (j : Rep u v) (b : Rep u a) :
    Rep u (fun x => Rules.unfocusL (q x) (v x) (a x)) :=
  s.pulled b ((s.first.Paths_left0.param Nat).reorder (j.param Nat) (Rep.item u))

def Rep.Rules_unfocusR {q : X → Setting} {a : X → Return}
    (s : Rep u q) (j : Rep u v) (b : Rep u a) :
    Rep u (fun x => Rules.unfocusR (q x) (v x) (a x)) :=
  s.pulled b (((s.first.Paths_right0 s.second.second).param Nat).reorder (j.param Nat) (Rep.item u))

namespace Rules

def mkWkL (x : (Fm × Pf)) := Pf.wkL x.1 x.2

def caseWkL : Task (At.word (shape:=mkWkL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkWkL)
  let p := At.operand (shape:=mkWkL) 2 (fun z => z.2)
    (by intro z; unfold mkWkL; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => wkL z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_wkL (Rep.item _)) ?_
    (fun z => wkL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkWkL; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkWkR (x : (Fm × Pf)) := Pf.wkR x.1 x.2

def caseWkR : Task (At.word (shape:=mkWkR)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkWkR)
  let p := At.operand (shape:=mkWkR) 2 (fun z => z.2)
    (by intro z; unfold mkWkR; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => wkR z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_wkR (Rep.item _)) ?_
    (fun z => wkR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkWkR; simp only [proof]
      exact nodeArgSmaller (by simp))

def caseCtrL : Task (At.word (shape:=Pf.ctrL)) At.descend At.plan := by
  let t := At.scenePR (shape:=Pf.ctrL)
  let p := At.operand (shape:=Pf.ctrL) 1 (fun z => z)
    (by intro z; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => ctrL z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_ctrL (Rep.item _)) ?_
    (fun z => ctrL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x) (by
      intro x; simp only [proof]
      exact nodeArgSmaller (by simp))

def caseCtrR : Task (At.word (shape:=Pf.ctrR)) At.descend At.plan := by
  let t := At.scenePR (shape:=Pf.ctrR)
  let p := At.operand (shape:=Pf.ctrR) 1 (fun z => z)
    (by intro z; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => ctrR z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_ctrR (Rep.item _)) ?_
    (fun z => ctrR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x) (by
      intro x; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkUnfocusL (x : (Nat × Pf)) := Pf.unfocusL x.1 x.2

def caseUnfocusL : Task (At.word (shape:=mkUnfocusL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkUnfocusL)
  let j := At.operand (shape:=mkUnfocusL) 1 (fun z => z.1)
    (by intro z; unfold mkUnfocusL; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkUnfocusL) 2 (fun z => z.2)
    (by intro z; unfold mkUnfocusL; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => unfocusL z.scene z.args.1)
    (t.Rules_same p)
    ((t.param Return).Rules_unfocusL (j.param Return) (Rep.item _)) ?_
    (fun z => unfocusL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkUnfocusL; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkUnfocusR (x : (Nat × Pf)) := Pf.unfocusR x.1 x.2

def caseUnfocusR : Task (At.word (shape:=mkUnfocusR)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkUnfocusR)
  let j := At.operand (shape:=mkUnfocusR) 1 (fun z => z.1)
    (by intro z; unfold mkUnfocusR; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkUnfocusR) 2 (fun z => z.2)
    (by intro z; unfold mkUnfocusR; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => unfocusR z.scene z.args.1)
    (t.Rules_same p)
    ((t.param Return).Rules_unfocusR (j.param Return) (Rep.item _)) ?_
    (fun z => unfocusR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkUnfocusR; simp only [proof]
      exact nodeArgSmaller (by simp))


#print axioms caseCtrL
#print axioms caseUnfocusR
end Rules
end StockSponsor.Static
