import StockSponsorProviderHeads
/-!
**Search terms** · arbitrary original theory provider PR | numerical initial
source compiler | all six | sealed proof object | material evaluation

The single opcode below consumes the projection (scope, context, bracket)
and the original proof word at the leaf. No description of the solved
matrix, prepared plan, output tree or external dictionary is in the input.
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

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

open StockTheoryLeafEnvelope (Request Cursor guardPorts reserveAt)
open StockHigherSetInitialNat (keys)
open StockIndInitialNumbers renaming recipe → cellRecipe
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

open Z3Source (PAAxiom)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof ax)
open StockTheoryLeafEnvelope (Rule asRule)
open StockLazyUnifiedFront (originalLeafTotal exactTheoryHead)

namespace Provider

def make0 : Rep (fun x : Request × SortTy × Fm => code (x.1,Rule.comp x.2.1 x.2.2))
    (fun x => make x.1 (.comp x.2.1 x.2.2)) := by
  let p := Rep.ofInput (fun x : Request × SortTy × Fm => (x.1,Rule.comp x.2.1 x.2.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2.1)
    (by intro x; change inspectWord (ruleCode (.comp x.2.1 x.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have b := Rep.extract p.second.out 2 (fun x => x.2.2)
    (by intro x; change inspectWord (ruleCode (.comp x.2.1 x.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.Provider_comp p.first a b

def make1 : Rep (fun x : Request × SortTy => code (x.1,Rule.ext x.2))
    (fun x => make x.1 (.ext x.2)) := by
  let p := Rep.ofInput (fun x : Request × SortTy => (x.1,Rule.ext x.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2)
    (by intro x; change inspectWord (ruleCode (.ext x.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.Provider_ext p.first.Scope_trace a p.first.Request_target

def make2 : Rep (fun x : Request × Fm => code (x.1,Rule.ind x.2))
    (fun x => make x.1 (.ind x.2)) := by
  let p := Rep.ofInput (fun x : Request × Fm => (x.1,Rule.ind x.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2)
    (by intro x; change inspectWord (ruleCode (.ind x.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.Provider_ind p.first.Scope_trace p.first.Request_context a p.first.Request_target

def make3 : Rep (fun x : Request × SortTy × Tm => code (x.1,Rule.eqRefl x.2.1 x.2.2))
    (fun x => make x.1 (.eqRefl x.2.1 x.2.2)) := by
  let p := Rep.ofInput (fun x : Request × SortTy × Tm => (x.1,Rule.eqRefl x.2.1 x.2.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2.1)
    (by intro x; change inspectWord (ruleCode (.eqRefl x.2.1 x.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have b := Rep.extract p.second.out 2 (fun x => x.2.2)
    (by intro x; change inspectWord (ruleCode (.eqRefl x.2.1 x.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.Provider_refl p.first.Scope_trace p.first.Request_context a b p.first.Request_target

def make4 : Rep (fun x : Request × SortTy × Tm × Tm × Fm => code (x.1,Rule.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
    (fun x => make x.1 (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) := by
  let p := Rep.ofInput (fun x : Request × SortTy × Tm × Tm × Fm => (x.1,Rule.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have b := Rep.extract p.second.out 2 (fun x => x.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have c := Rep.extract p.second.out 3 (fun x => x.2.2.2.1)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  have d := Rep.extract p.second.out 4 (fun x => x.2.2.2.2)
    (by intro x; change inspectWord (ruleCode (.eqSubst x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.Provider_subst p.first.Scope_trace p.first.Request_context a b c d p.first.Request_target

def make5 : Rep (fun x : Request × PAAxiom => code (x.1,Rule.pa x.2))
    (fun x => make x.1 (.pa x.2)) := by
  let p := Rep.ofInput (fun x : Request × PAAxiom => (x.1,Rule.pa x.2))
  have a := Rep.extract p.second.out 1 (fun x => x.2)
    (by intro x; change inspectWord (ruleCode (.pa x.2)) _ = _; rw [ruleCode,inspectNode]; rfl)
  exact Rep.pa a p.first.Request_target

def flag := (((Rep.ofInput (id : Request × Rule → Request × Rule)).second.out.atField 0).minus
  (K 23)).pr

theorem flag_run (q : Request) (a : Rule) :
    unary flag (code (q,a)) = inspectWord (ruleCode a) 0 - 23 :=
  (((Rep.ofInput (id : Request × Rule → Request × Rule)).second.out.atField 0).minus
    (K 23)).run (q,a)

def treePR : PR 1 :=
  caseTag flag [make0.out.pr,make1.out.pr,make2.out.pr,make3.out.pr,make4.out.pr,make5.out.pr]

theorem tree_exact (q : Request) (a : Rule) :
    unary treePR (code (q,a)) = code (make q a) := by
  unfold treePR
  cases a with
  | comp a b =>
    have e : unary flag (code (q,Rule.comp a b)) = 0 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make0.out.pr) e rfl]
    exact make0.out.run (q,a,b)
  | ext a =>
    have e : unary flag (code (q,Rule.ext a)) = 1 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make1.out.pr) e rfl]
    exact make1.out.run (q,a)
  | ind a =>
    have e : unary flag (code (q,Rule.ind a)) = 2 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make2.out.pr) e rfl]
    exact make2.out.run (q,a)
  | eqRefl a b =>
    have e : unary flag (code (q,Rule.eqRefl a b)) = 3 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make3.out.pr) e rfl]
    exact make3.out.run (q,a,b)
  | eqSubst a b c d =>
    have e : unary flag (code (q,Rule.eqSubst a b c d)) = 4 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make4.out.pr) e rfl]
    exact make4.out.run (q,a,b,c,d)
  | pa a =>
    have e : unary flag (code (q,Rule.pa a)) = 5 := by
      rw [flag_run,ruleCode,inspectNode]; rfl
    rw [case_hit (f:=make5.out.pr) e rfl]
    exact make5.out.run (q,a)

theorem installed (s : Sealed R path) (hk : 1 < s.request.context.length) (p : Pf)
    (m : asRule p = some s.request.rule) :
    ∃ t, constructRetained s = some ⟨s.request,embed t⟩ ∧
      unary treePR (encode (code (Scope.trace s.request.scope,s.request.context,s.request.target))
        (proof p)) = treeCode t := by
  refine ⟨_,complete s hk,?_⟩
  change unary treePR (encode (code s.request) (code p)) = _
  rw [source_rule m]
  exact tree_exact ..

end Provider

def Rep.Provider_make {q : X → Request} {a : X → Rule} (p : Rep u q) (h : Rep u a) :
    Rep u (fun x => Provider.make (q x) (a x)) :=
  ⟨(p.pair h).out.map Provider.treePR (fun _ => Provider.tree_exact ..)⟩

#print axioms Provider.installed
#print axioms Rep.Provider_make
end StockSponsor.Static
