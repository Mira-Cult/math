import StockSponsorForkCodes
/-!
**Search terms** · closed compiler | original Pf tags 0 through 28 |
arbitrary admitted finite-order source | initial Plan generator |
primitive recursive source addresses | no runtime success parameter

Only the first field of a source address picks a branch. The numeric
term is closed by the strict child proof-code bound, not by a bound
on any reduction of the compiled program.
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

abbrev Theory := {n : Occurrence // (asRule n.address.1).isSome = true}

def caseProvider : Task (fun x : Theory => x.val.key) (fun x => lower x.val)
    (fun x => x.val.output) :=
  Rep.finish ⟨Provider.leafPR,fun x => Provider.leaf_exact _ x.property⟩

def opcode : PR 1 := (height.atField 0).pr

theorem opcode_exact (n : Occurrence) : unary opcode n.key = inspectWord (proof n.address.1) 0 :=
  (height.atField 0).run n

local macro "selectTag" e:ident : tactic =>
  `(tactic| (rw [opcode_exact,($e),proof,source_node,inspectNode]; rfl))

def table := dispatch opcode
  [caseId.box,caseBotL.box,caseWkL.box,caseWkR.box,
   caseCtrL.box,caseCtrR.box,caseUnfocusL.box,caseUnfocusR.box,
   caseCut.box,caseNegL.box,caseNegR.box,caseImpL.box,
   caseImpR.box,caseAndL1.box,caseAndL2.box,caseAndR.box,
   caseOrL.box,caseOrR1.box,caseOrR2.box,caseAllL.box,
   caseAllR.box,caseExR.box,caseExL.box,caseProvider.box,
   caseProvider.box,caseProvider.box,caseProvider.box,caseProvider.box,
   caseProvider.box]

def allRules : Task key lower output := by
  refine branch table ?_
  intro n
  unfold table
  cases own : n.address.1 with
  | id a =>
    exact dispatch_hit (i:=0) (by selectTag own) rfl
      (caseId.holds ⟨n,a,own⟩)
  | botL =>
    exact dispatch_hit (i:=1) (by selectTag own) rfl
      (caseBotL.holds ⟨n,(),own⟩)
  | wkL a b =>
    exact dispatch_hit (i:=2) (by selectTag own) rfl
      (caseWkL.holds ⟨n,(a,b),own⟩)
  | wkR a b =>
    exact dispatch_hit (i:=3) (by selectTag own) rfl
      (caseWkR.holds ⟨n,(a,b),own⟩)
  | ctrL a =>
    exact dispatch_hit (i:=4) (by selectTag own) rfl
      (caseCtrL.holds ⟨n,a,own⟩)
  | ctrR a =>
    exact dispatch_hit (i:=5) (by selectTag own) rfl
      (caseCtrR.holds ⟨n,a,own⟩)
  | unfocusL a b =>
    exact dispatch_hit (i:=6) (by selectTag own) rfl
      (caseUnfocusL.holds ⟨n,(a,b),own⟩)
  | unfocusR a b =>
    exact dispatch_hit (i:=7) (by selectTag own) rfl
      (caseUnfocusR.holds ⟨n,(a,b),own⟩)
  | cut a b c =>
    exact dispatch_hit (i:=8) (by selectTag own) rfl
      (caseCut.holds ⟨n,(a,b,c),own⟩)
  | negL a =>
    exact dispatch_hit (i:=9) (by selectTag own) rfl
      (caseNegL.holds ⟨n,a,own⟩)
  | negR a =>
    exact dispatch_hit (i:=10) (by selectTag own) rfl
      (caseNegR.holds ⟨n,a,own⟩)
  | impL a b =>
    exact dispatch_hit (i:=11) (by selectTag own) rfl
      (caseImpL.holds ⟨n,(a,b),own⟩)
  | impR a =>
    exact dispatch_hit (i:=12) (by selectTag own) rfl
      (caseImpR.holds ⟨n,a,own⟩)
  | andL1 a b =>
    exact dispatch_hit (i:=13) (by selectTag own) rfl
      (caseAndL1.holds ⟨n,(a,b),own⟩)
  | andL2 a b =>
    exact dispatch_hit (i:=14) (by selectTag own) rfl
      (caseAndL2.holds ⟨n,(a,b),own⟩)
  | andR a b =>
    exact dispatch_hit (i:=15) (by selectTag own) rfl
      (caseAndR.holds ⟨n,(a,b),own⟩)
  | orL a b =>
    exact dispatch_hit (i:=16) (by selectTag own) rfl
      (caseOrL.holds ⟨n,(a,b),own⟩)
  | orR1 a b =>
    exact dispatch_hit (i:=17) (by selectTag own) rfl
      (caseOrR1.holds ⟨n,(a,b),own⟩)
  | orR2 a b =>
    exact dispatch_hit (i:=18) (by selectTag own) rfl
      (caseOrR2.holds ⟨n,(a,b),own⟩)
  | allL a b c d =>
    exact dispatch_hit (i:=19) (by selectTag own) rfl
      (caseAllL.holds ⟨n,(a,b,c,d),own⟩)
  | allR a b c d =>
    exact dispatch_hit (i:=20) (by selectTag own) rfl
      (caseAllR.holds ⟨n,(a,b,c,d),own⟩)
  | exR a b c d =>
    exact dispatch_hit (i:=21) (by selectTag own) rfl
      (caseExR.holds ⟨n,(a,b,c,d),own⟩)
  | exL a b c d =>
    exact dispatch_hit (i:=22) (by selectTag own) rfl
      (caseExL.holds ⟨n,(a,b,c,d),own⟩)
  | comp a b =>
    exact dispatch_hit (i:=23) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)
  | ext a =>
    exact dispatch_hit (i:=24) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)
  | ind a =>
    exact dispatch_hit (i:=25) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)
  | eqRefl a b =>
    exact dispatch_hit (i:=26) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)
  | eqSubst a b c d =>
    exact dispatch_hit (i:=27) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)
  | pa a =>
    exact dispatch_hit (i:=28) (by selectTag own) rfl
      (caseProvider.holds ⟨n,by rw [own]; rfl⟩)

end Rules

def compile : Rep key output := combine rank output height Rules.allRules

def planPR : PR 1 := compile.out.pr

theorem plan_exact (n : Occurrence) :
    unary planPR n.key = Number.plan n.output := compile.out.run n

#print axioms Rules.allRules
#print axioms plan_exact
end StockSponsor.Static
