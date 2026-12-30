import StockSponsorIndAssembly
/-!
**Search terms** · exact material installation | induction beta paths |
forward and reverse ownership | positional signed trees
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

open StockIndMatrixEnvelope (instBody WBody Cov SiteHole Prepared plugAt finish stepCase)
open StockIndPrepareTotal (blueprint outerRoof invRoof)
open StockPALeavesSymbolicThree (testBody invMatrix stepBody numberZero)
open StockPALeavesSymbolicSix (stepRaw)


namespace Induction

def place (p : Tree) : List Nat → Tree → Tree
  | [],_ => p
  | 0::s,.notT a t => .notT a (place p s t)
  | 0::s,.notF a t => .notF a (place p s t)
  | 0::s,.andT a b t => .andT a b (place p s t)
  | 0::s,.andF a b l r => .andF a b (place p s l) r
  | 1::s,.andF a b l r => .andF a b l (place p s r)
  | 0::s,.allT k a b t => .allT k a b (place p s t)
  | 0::s,.fresh k a n t => .fresh k a n (place p s t)
  | 0::s,.betaT k a x t => .betaT k a x (place p s t)
  | 0::s,.betaF k a x t => .betaF k a x (place p s t)
  | _,_ => .bot

theorem plug {h : Cov} {z : Tree} {C : Br} {p : Tree} {path : List Nat} {t : Tree}
    (e : plugAt k h z C p path = some t) : t = place z path p := by
  induction path generalizing p C t with
  | nil =>
    cases p <;> try contradiction
    rw [plugAt] at e
    split at e
    · cases e; rfl
    · contradiction
  | cons i is ih =>
    cases i with
    | zero => cases p <;> first | contradiction | (rw [plugAt] at e; obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp e; rw [ih hp]; rfl)
    | succ i =>
      cases i <;> cases p <;> try contradiction
      rw [plugAt] at e
      obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [ih hp]; rfl


def response (q : Cov) : Tree :=
  let r := q.owner
  build q.matrix (induct (Scope.trace r.scope) r.context r.target
    q.left q.point q.roof q.line,q.roof)

theorem serve {s : Sealed R path} {q : Cov} {t : Tree} (own : q.owner = s.request)
    (h : StockNatMatrixCov.serveCov q = some t) : t = response q := by
  have e : keys q.owner = ordered q.owner.context := own.symm ▸ roster s
  simp only [StockNatMatrixCov.serveCov,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,init,_,prep,ok⟩ := h
  exact (initial e init).solve_eq prep ok

def filled (p : StockIndMatrixEnvelope.Plan) : Tree :=
  match p.holes with
  | [a,b] => place (response b.work) b.path (place (response a.work) a.path p.draft)
  | _ => .bot

theorem installed {r : Request} {p : Prepared r} {a b : SiteHole} {t : Tree}
    (ports : p.plan.holes = [a,b])
    (h : finish r p (response a.work) (response b.work) = some t) : t = filled p.plan := by
  simp only [finish,ports,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,ha,_,hb,ok⟩ := h
  split at ok
  · cases ok
    rw [filled,ports,plug hb,plug ha]
  · contradiction

open StockIndMatrixEnvelope (invCase invDirection gImpF gImpT gAndF ready attach hole)
set_option maxHeartbeats 250000 in
theorem complete (r : Request) (φ : Fm) (P S Z : E) (T : Tree) :
    filled (blueprint r φ P S Z T) =
      assemble (Scope.trace r.scope) r.context φ P S Z T r.target := by
  simp only [filled,blueprint,invCase,invDirection,gImpF,gImpT,gAndF,StockIndMatrixEnvelope.one,
    StockIndMatrixEnvelope.two,ready,attach,hole,List.map_nil,List.map_cons,List.append_nil,
    List.cons_append,List.nil_append]
  rfl

end Induction

#print axioms Induction.complete
end StockSponsor.Static
