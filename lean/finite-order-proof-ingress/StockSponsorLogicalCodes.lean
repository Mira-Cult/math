import StockSponsorEigenSource
/-!
**Search terms** · strict original proof recursion | PR logical opcodes |
derived fields and changing scope | all quantifier and connective clauses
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

namespace Rules

def caseNegL : Task (At.word (shape:=Pf.negL)) At.descend At.plan := by
  let t := At.scenePR (shape:=Pf.negL)
  let p := At.operand (shape:=Pf.negL) 1 (fun z => z)
    (by intro z; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => negL z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_negL (Rep.item _)) ?_
    (fun z => negL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x) (by
      intro x; simp only [proof]
      exact nodeArgSmaller (by simp))

def caseNegR : Task (At.word (shape:=Pf.negR)) At.descend At.plan := by
  let t := At.scenePR (shape:=Pf.negR)
  let p := At.operand (shape:=Pf.negR) 1 (fun z => z)
    (by intro z; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => negR z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_negR (Rep.item _)) ?_
    (fun z => negR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x) (by
      intro x; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkImpL (x : (Pf × Pf)) := Pf.impL x.1 x.2

def caseImpL : Task (At.word (shape:=mkImpL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkImpL)
  let l := At.operand (shape:=mkImpL) 1 (fun z => z.1)
    (by intro z; unfold mkImpL; rw [proof,source_node,inspectNode]; rfl)
  let r := At.operand (shape:=mkImpL) 2 (fun z => z.2)
    (by intro z; unfold mkImpL; rw [proof,source_node,inspectNode]; rfl)
  let uses := Rep.item (A:=Return × Return) (At.word (shape:=mkImpL))
  refine binaryPrice (n:=At.n) (g:=fun z => impL z.scene)
    (t.Rules_same l) (t.Rules_same r)
    ((t.param (Return × Return)).Rules_impL uses.first uses.second) ?_ ?_
    (fun z => impL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.1) (by
      intro x; unfold mkImpL; simp only [proof]
      exact nodeArgSmaller (by simp))
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkImpL; simp only [proof]
      exact nodeArgSmaller (by simp))

def caseImpR : Task (At.word (shape:=Pf.impR)) At.descend At.plan := by
  let t := At.scenePR (shape:=Pf.impR)
  let p := At.operand (shape:=Pf.impR) 1 (fun z => z)
    (by intro z; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => impR z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_impR (Rep.item _)) ?_
    (fun z => impR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x) (by
      intro x; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkAndL1 (x : (Fm × Pf)) := Pf.andL1 x.1 x.2

def caseAndL1 : Task (At.word (shape:=mkAndL1)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkAndL1)
  let p := At.operand (shape:=mkAndL1) 2 (fun z => z.2)
    (by intro z; unfold mkAndL1; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => andL1 z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_andL1 (Rep.item _)) ?_
    (fun z => andL1_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkAndL1; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkAndL2 (x : (Fm × Pf)) := Pf.andL2 x.1 x.2

def caseAndL2 : Task (At.word (shape:=mkAndL2)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkAndL2)
  let p := At.operand (shape:=mkAndL2) 2 (fun z => z.2)
    (by intro z; unfold mkAndL2; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => andL2 z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_andL2 (Rep.item _)) ?_
    (fun z => andL2_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkAndL2; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkOrL (x : (Pf × Pf)) := Pf.orL x.1 x.2

def caseOrL : Task (At.word (shape:=mkOrL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkOrL)
  let l := At.operand (shape:=mkOrL) 1 (fun z => z.1)
    (by intro z; unfold mkOrL; rw [proof,source_node,inspectNode]; rfl)
  let r := At.operand (shape:=mkOrL) 2 (fun z => z.2)
    (by intro z; unfold mkOrL; rw [proof,source_node,inspectNode]; rfl)
  let uses := Rep.item (A:=Return × Return) (At.word (shape:=mkOrL))
  refine binaryPrice (n:=At.n) (g:=fun z => orL z.scene)
    (t.Rules_same l) (t.Rules_same r)
    ((t.param (Return × Return)).Rules_orL uses.first uses.second) ?_ ?_
    (fun z => orL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.1) (by
      intro x; unfold mkOrL; simp only [proof]
      exact nodeArgSmaller (by simp))
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkOrL; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkOrR1 (x : (Fm × Pf)) := Pf.orR1 x.1 x.2

def caseOrR1 : Task (At.word (shape:=mkOrR1)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkOrR1)
  let p := At.operand (shape:=mkOrR1) 2 (fun z => z.2)
    (by intro z; unfold mkOrR1; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => orR1 z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_orR1 (Rep.item _)) ?_
    (fun z => orR1_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkOrR1; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkOrR2 (x : (Fm × Pf)) := Pf.orR2 x.1 x.2

def caseOrR2 : Task (At.word (shape:=mkOrR2)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkOrR2)
  let p := At.operand (shape:=mkOrR2) 2 (fun z => z.2)
    (by intro z; unfold mkOrR2; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => orR2 z.scene)
    (t.Rules_same p)
    ((t.param Return).Rules_orR2 (Rep.item _)) ?_
    (fun z => orR2_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2) (by
      intro x; unfold mkOrR2; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkAllL (x : (SortTy × Fm × Tm × Pf)) := Pf.allL x.1 x.2.1 x.2.2.1 x.2.2.2

def caseAllL : Task (At.word (shape:=mkAllL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkAllL)
  let s := At.operand (shape:=mkAllL) 1 (fun z => z.1)
    (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)
  let a := At.operand (shape:=mkAllL) 2 (fun z => z.2.1)
    (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)
  let w := At.operand (shape:=mkAllL) 3 (fun z => z.2.2.1)
    (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkAllL) 4 (fun z => z.2.2.2)
    (by intro z; unfold mkAllL; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => allL z.scene z.args.1 z.args.2.1 z.args.2.2.1)
    (t.Rules_same p)
    ((t.param Return).Rules_allL (s.param Return) (a.param Return) (w.param Return) (Rep.item _)) ?_
    (fun z => allL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2.2.2) (by
      intro x; unfold mkAllL; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkAllR (x : (SortTy × Fm × Seq × Pf)) := Pf.allR x.1 x.2.1 x.2.2.1 x.2.2.2

def caseAllR : Task (At.word (shape:=mkAllR)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkAllR)
  let s := At.operand (shape:=mkAllR) 1 (fun z => z.1)
    (by intro z; unfold mkAllR; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkAllR) 4 (fun z => z.2.2.2)
    (by intro z; unfold mkAllR; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => allR z.scene z.args.1)
    (t.Rules_allIn s p)
    ((t.param Return).Rules_allR (s.param Return) (Rep.item _)) ?_
    (fun z => allR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2.2.2) (by
      intro x; unfold mkAllR; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkExR (x : (SortTy × Fm × Tm × Pf)) := Pf.exR x.1 x.2.1 x.2.2.1 x.2.2.2

def caseExR : Task (At.word (shape:=mkExR)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkExR)
  let s := At.operand (shape:=mkExR) 1 (fun z => z.1)
    (by intro z; unfold mkExR; rw [proof,source_node,inspectNode]; rfl)
  let a := At.operand (shape:=mkExR) 2 (fun z => z.2.1)
    (by intro z; unfold mkExR; rw [proof,source_node,inspectNode]; rfl)
  let w := At.operand (shape:=mkExR) 3 (fun z => z.2.2.1)
    (by intro z; unfold mkExR; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkExR) 4 (fun z => z.2.2.2)
    (by intro z; unfold mkExR; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => exR z.scene z.args.1 z.args.2.1 z.args.2.2.1)
    (t.Rules_same p)
    ((t.param Return).Rules_exR (s.param Return) (a.param Return) (w.param Return) (Rep.item _)) ?_
    (fun z => exR_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2.2.2) (by
      intro x; unfold mkExR; simp only [proof]
      exact nodeArgSmaller (by simp))

def mkExL (x : (SortTy × Fm × Seq × Pf)) := Pf.exL x.1 x.2.1 x.2.2.1 x.2.2.2

def caseExL : Task (At.word (shape:=mkExL)) At.descend At.plan := by
  let t := At.scenePR (shape:=mkExL)
  let s := At.operand (shape:=mkExL) 1 (fun z => z.1)
    (by intro z; unfold mkExL; rw [proof,source_node,inspectNode]; rfl)
  let a := At.operand (shape:=mkExL) 2 (fun z => z.2.1)
    (by intro z; unfold mkExL; rw [proof,source_node,inspectNode]; rfl)
  let p := At.operand (shape:=mkExL) 4 (fun z => z.2.2.2)
    (by intro z; unfold mkExL; rw [proof,source_node,inspectNode]; rfl)
  refine unaryPrice (n:=At.n) (f:=fun z => exL z.scene z.args.1)
    (t.Rules_exIn s a p)
    ((t.param Return).Rules_exL (s.param Return) (Rep.item _)) ?_
    (fun z => exL_eq z.n.hk (h:=z.n.owner) z.face)
  · intro z
    exact z.lower (fun x => x.2.2.2) (by
      intro x; unfold mkExL; simp only [proof]
      exact nodeArgSmaller (by simp))

#print axioms caseAllR
#print axioms caseExL
#print axioms caseAllL
#print axioms caseExR
#print axioms caseImpL
end Rules
end StockSponsor.Static
