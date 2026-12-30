import StockSponsorCompDispatch
import StockIndexedSponsorPAStaticDialect
import SourceProofTransport.Lazy.StockLazyUnifiedLeafTotal
/-!
**Search terms** · six original theory heads | PA numerical opcodes |
exact historical replies | no material assumption

Use the source PF encoding at the six leaf tags. Arithmetic uses the
checked historical-shift templates of StockIndexedSponsorPAStaticDialect.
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


instance : Pack PAAxiom := ⟨ax⟩

def Rep.pa {a : X → PAAxiom} {B : X → Br} (p : Rep u a) (q : Rep u B) :
    Rep u (fun x => StockIndexedSponsorPAStaticDialect.produce (a x) (B x)) := by
  let body := fun z => StockIndexedSponsorPAStaticDialect.Rep.paMaterial z q
  refine ⟨caseTag p.out.pr [(body .succNeZero).out.pr,(body .succInj).out.pr,(body .addZero).out.pr,
    (body .addSucc).out.pr,(body .mulZero).out.pr,(body .mulSucc).out.pr],?_⟩
  intro x
  cases e : a x with
  | succNeZero =>
    have tag : unary p.out.pr (u x) = 0 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .succNeZero).out.pr) tag rfl]
    exact (body .succNeZero).out.run x
  | succInj =>
    have tag : unary p.out.pr (u x) = 1 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .succInj).out.pr) tag rfl]
    exact (body .succInj).out.run x
  | addZero =>
    have tag : unary p.out.pr (u x) = 2 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .addZero).out.pr) tag rfl]
    exact (body .addZero).out.run x
  | addSucc =>
    have tag : unary p.out.pr (u x) = 3 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .addSucc).out.pr) tag rfl]
    exact (body .addSucc).out.run x
  | mulZero =>
    have tag : unary p.out.pr (u x) = 4 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .mulZero).out.pr) tag rfl]
    exact (body .mulZero).out.run x
  | mulSucc =>
    have tag : unary p.out.pr (u x) = 5 := by rw [p.out.run,e]; rfl
    rw [case_hit (f:=(body .mulSucc).out.pr) tag rfl]
    exact (body .mulSucc).out.run x

def ruleCode : Rule → Nat
  | .comp a b => nodeCode 23 [code a,code b]
  | .ext a => nodeCode 24 [code a]
  | .ind a => nodeCode 25 [code a]
  | .eqRefl a b => nodeCode 26 [code a,code b]
  | .eqSubst a b c d => nodeCode 27 [code a,code b,code c,code d]
  | .pa a => nodeCode 28 [code a]

instance : Pack Rule := ⟨ruleCode⟩

def Rep.Rule_comp {a : X → SortTy} {b : X → Fm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Rule.comp (a x) (b x)) :=
  ⟨args2 23 ha.out hb.out⟩

def Rep.Rule_ext {a : X → SortTy}
    (ha : Rep u a) : Rep u (fun x => Rule.ext (a x)) :=
  ⟨args1 24 ha.out⟩

def Rep.Rule_ind {a : X → Fm}
    (ha : Rep u a) : Rep u (fun x => Rule.ind (a x)) :=
  ⟨args1 25 ha.out⟩

def Rep.Rule_eqRefl {a : X → SortTy} {b : X → Tm}
    (ha : Rep u a) (hb : Rep u b) : Rep u (fun x => Rule.eqRefl (a x) (b x)) :=
  ⟨args2 26 ha.out hb.out⟩

def Rep.Rule_eqSubst {a : X → SortTy} {b : X → Tm} {c : X → Tm} {d : X → Fm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) : Rep u (fun x => Rule.eqSubst (a x) (b x) (c x) (d x)) :=
  ⟨args4 27 ha.out hb.out hc.out hd.out⟩

def Rep.Rule_pa {a : X → PAAxiom}
    (ha : Rep u a) : Rep u (fun x => Rule.pa (a x)) :=
  ⟨args1 28 ha.out⟩

theorem source_rule {p : Pf} {a : Rule} (h : asRule p = some a) :
    code p = code a := by
  cases p <;> try contradiction
  all_goals cases h <;> change proof _ = _ <;> rw [proof,source_node] <;> rfl

namespace Provider

def make (q : Request) : Rule → Tree
  | .comp s a => comp q s a
  | .ext s => ext (Scope.trace q.scope) s q.target
  | .ind a => ind (Scope.trace q.scope) q.context a q.target
  | .eqRefl s t => refl (Scope.trace q.scope) q.context s t q.target
  | .eqSubst s t u a => subst (Scope.trace q.scope) q.context s t u a q.target
  | .pa a => StockIndexedSponsorPAStaticDialect.produce a q.target

/-- All six providers. Both the source membership check and the final
acceptance check belong to the original sealed request. -/
theorem complete (s : Sealed R path) (hk : 1 < s.request.context.length) :
    constructRetained s = some ⟨s.request,embed (make s.request s.request.rule)⟩ := by
  cases rule : s.request.rule with
  | comp t a => exact committed hk (comp_eq s t a rule)
  | ext t => exact committed hk (ext_eq s t rule)
  | ind a => exact committed hk (ind_eq s a rule)
  | eqRefl t a => exact committed hk (refl_eq s t a rule)
  | eqSubst t a b f => exact committed hk (subst_eq s t a b f rule)
  | pa a => exact StockIndexedSponsorPAStaticDialect.retained s a rule hk

end Provider

#print axioms Rep.pa
#print axioms Provider.complete
end StockSponsor.Static
