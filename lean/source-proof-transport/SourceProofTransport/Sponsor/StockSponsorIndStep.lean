import SourceProofTransport.Sponsor.StockSponsorSubstProvider
import SourceProofTransport.Source.StockIndPrepareRoster
/-!
**Search terms** · retained induction step | arbitrary source substSucc |
scoped arithmetic | numerical proof synthesis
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

open StockIndexedSourcePRSubst (fullSubPR fullSubExact four run4 runFour)

def Calc.quad {i j : X → Nat} (a : Calc u v) (b : Calc u w) (c : Calc u i) (d : Calc u j)
    (f : PR 4) : Calc u (fun x => run4 f (v x) (w x) (i x) (j x)) := by
  refine ⟨four f a.pr b.pr c.pr d.pr,?_⟩
  intro x
  unfold unary
  rw [runFour]
  rw [← a.run x,← b.run x,← c.run x,← d.run x]
  rfl

def Rep.Fm_subst {a : X → Fm} {s : X → SortTy} {t : X → Tm}
    (p : Rep u a) (q : Rep u s) (h : Rep u v) (d : Rep u t) :
    Rep u (fun x => (a x).subst (s x) (v x) (t x)) :=
  ⟨(p.out.quad q.out h.nat d.out fullSubPR).change (fun _ => fullSubExact ..)⟩

def Rep.Fm_substSucc {a : X → Fm}
    (ha : Rep u a) :
    Rep u (fun x => Fm.substSucc (a x)) := by
  simp only [Fm.substSucc]
  assemble_words

def Rep.StockPALeavesSymbolicThree_numberZero {a : X → Br}
    (ha : Rep u a) :
    Rep u (fun x => StockPALeavesSymbolicThree.numberZero (a x)) := by
  simp only [StockPALeavesSymbolicThree.numberZero]
  assemble_words

def Rep.StockIndMatrixEnvelope_instBody {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockIndMatrixEnvelope.instBody (a x) (b x)) := by
  simp only [StockIndMatrixEnvelope.instBody]
  assemble_words

def Rep.StockIndMatrixEnvelope_WBody {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => StockIndMatrixEnvelope.WBody (a x)) := by
  simp only [StockIndMatrixEnvelope.WBody]
  assemble_words

def Rep.StockScopedNumber_number {l : X → Scope} {a : X → E} {t : X → NumTm} {c : X → Br}
    (p : Rep u l) (q : Rep u a) (h : Rep u t) (d : Rep u c) :
    Rep u (fun x => StockScopedNumber.number
      (StockScopedNumber.openNat (Scope.names (l x)) (a x)) (t x) (c x)) := by
  refine ((p.Scope_hold Rep.sortNat q).numberAt h d).change ?_
  intro x
  rw [Scope.hold_eq]
  congr 1
  funext s i
  cases s <;> cases i <;> rfl

namespace Induction

def step (ν : Names) (P S : E) (C : Br) : Tree :=
  let body := WBody P
  let W := E.abs 0 body
  let z := E.ap W .zero
  let G := neg (stepBody W) :: C
  let j := bound G
  let a := E.p 0 j
  let wa := E.ap W a
  let ws := E.ap W (.succ a)
  let n := E.number a
  let p := instBody P a
  let ns := E.number (.succ a)
  let ps := instBody P (.succ a)
  let old := E.arr (E.number (.slot 0)) (E.arr P S)
  let actual := E.arr n (E.arr p ps)
  let F := [neg (.conj ns ps),pos n,pos p,pos (.conj n p)] ++
    rightF wa ws (neg (E.arr wa ws) :: G)
  let Z := instBody P .zero
  let D := neg (.conj (E.number .zero) Z) :: neg z :: C
  let doneZ : Tree := .andF (E.number .zero) Z
    (numberZero (neg (E.number .zero) :: D))
    (StockCanonicalSpec.identity Z (neg Z :: D))
  let doneN := StockScopedNumber.number (StockScopedNumber.openNat ν a)
    (.succ (.var 0)) (neg ns :: F)
  let V := pos actual :: neg ps :: F
  let Pstep := E.arr p ps
  let ng := StockCanonicalSpec.identity n (leftT n Pstep V)
  let H := rightT n Pstep V
  let q := Tree.allT 0 old a (impT n Pstep ng
    (impT p ps (StockCanonicalSpec.identity p (leftT p ps H))
      (StockCanonicalSpec.identity ps (rightT p ps H))))
  .andF z (stepBody W) (.betaF 0 body .zero doneZ)
    (.fresh 0 (stepRaw W) j
      (impF wa ws (.betaT 0 body a (.andT n p (.betaF 0 body (.succ a)
        (.andF ns ps doneN q))))))


theorem step_eq {ν : Names} {P S : E} {C : Br} {t : Tree} (ok : stepCase ν P S C = some t) :
    t = step ν P S C := by
  simp only [stepCase,pure] at ok
  split at ok
  · contradiction
  · exact (Option.some.inj ok).symm

end Induction

set_option maxHeartbeats 600000 in
def Rep.Induction_step {l : X → Scope} {a b : X → E} {c : X → Br}
    (p : Rep u l) (q : Rep u a) (h : Rep u b) (d : Rep u c) :
    Rep u (fun x => Induction.step (Scope.names (l x)) (a x) (b x) (c x)) := by
  simp only [Induction.step,List.cons_append,List.nil_append]
  assemble_words

#print axioms Rep.Induction_step
#print axioms Induction.step_eq

end StockSponsor.Static
