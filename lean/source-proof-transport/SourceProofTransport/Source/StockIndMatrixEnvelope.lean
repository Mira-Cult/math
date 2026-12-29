import SourceProofTransport.Source.StockIndMemberSymbolic
import GuardedSequentEditor.Occurrence.Envelope

/-! Private unrun arbitrary authored-matrix Ind scaffold. Only the real
two matrix transport apertures in Inv are left for the formula reifier. -/
namespace StockIndMatrixEnvelope
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody
  numberFrom numberZero)
open StockPALeavesSymbolicSix (stepRaw rightT)
open StockTheoryLeafEnvelope (Request nominal)

structure Cov where
  owner : Request
  matrix : Fm
  body : E
  left : E
  point : E
  eqLeft : E
  eqRight : E
  reverse : Bool
  roof : Br

def instBody (P x : E) : E := E.plug x 0 P
def WBody (P : E) : E := .conj (E.number (.slot 0)) P
def Cov.line (r : Cov) : Line :=
  if r.reverse then .sym (.hyp r.eqLeft r.eqRight) else .hyp r.eqLeft r.eqRight

def Cov.valid (k : Nat) (r : Cov) : Bool :=
  decide (r.roof[0]? = some (neg (instBody r.body r.point)) ∧
    r.roof[2]? = some (pos (.number r.left)) ∧
    r.roof[3]? = some (pos (instBody r.body r.left)) ∧
    r.roof[11]? = some (pos (.eq r.eqLeft r.eqRight)) ∧
    r.line.ends = (r.left,r.point)) && r.line.check k r.roof

structure SiteHole where
  path : Site
  work : Cov

structure Plan where
  draft : Tree
  holes : List SiteHole

def ready (p : Tree) : Plan := ⟨p,[]⟩
def hole (r : Cov) : Plan := ⟨.bot,[⟨[],r⟩]⟩
def attach (path : Site) (p : Plan) : List SiteHole :=
  p.holes.map (fun t => {t with path := path ++ t.path})

def one (prefixPath : Site) (wrap : Tree → Tree) (p : Plan) : Plan :=
  ⟨wrap p.draft,attach prefixPath p⟩

def two (pl pr : Site) (wrap : Tree → Tree → Tree) (a b : Plan) : Plan :=
  ⟨wrap a.draft b.draft,attach pl a ++ attach pr b⟩

def gAndF (a b : E) := two [0] [1] (Tree.andF a b)
def gImpF (a b : E) := one [0,0,0] (impF a b)
def gImpT (a b : E) := two [0,0] [0,1,0] (impT a b)

def invDirection (r : Request) (phi : Fm) (P a b eqA eqB : E)
    (rev : Bool) (C : Br) : Plan :=
  let W := E.abs 0 (WBody P)
  let wa := E.ap W a
  let wb := E.ap W b
  let na := E.number a
  let nb := E.number b
  let pa := instBody P a
  let pb := instBody P b
  let F := [neg (.conj nb pb),pos na,pos pa,pos (.conj na pa)] ++ rightF wa wb C
  let q : Cov := ⟨r,phi,P,a,b,eqA,eqB,rev,neg pb::F⟩
  gImpF wa wb (one [0] (Tree.betaT 0 (WBody P) a)
    (one [0] (Tree.andT na pa) (one [0] (Tree.betaF 0 (WBody P) b)
      (gAndF nb pb (ready (numberFrom (neg nb::F) a b q.line)) (hole q)))))

def invCase (r : Request) (phi : Fm) (P : E) (C : Br) : Plan :=
  let W := E.abs 0 (WBody P)
  let raw := invMatrix W
  let n := bound C
  let a := E.p 0 n
  let raw' := E.plug a 1 raw
  let D := neg (.all 0 raw') :: C
  let j := bound D
  let b := E.p 0 j
  let f := E.arr (.ap W a) (.ap W b)
  let g := E.arr (.ap W b) (.ap W a)
  let e := E.eq a b
  let I := E.conj f g
  let F := rightF e I (neg (E.arr e I) :: D)
  one [0] (Tree.fresh 0 (.all 0 raw) n) (one [0] (Tree.fresh 0 raw' j)
    (gImpF e I (gAndF f g
      (invDirection r phi P a b a b false (neg f :: F))
      (invDirection r phi P b a a b true (neg g :: F)))))

def stepCase (ν : Names) (P S : E) (C : Br) : Option Tree := do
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
  if instBody old a ≠ actual then none else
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
  return .andF z (stepBody W) (.betaF 0 body .zero doneZ)
    (.fresh 0 (stepRaw W) j
      (impF wa ws (.betaT 0 body a (.andT n p (.betaF 0 body (.succ a)
        (.andF ns ps doneN q))))))

/-- Scope derives from immutable envelope fields, never a supplied matrix
callback or captured witness program. Source substSucc is elaborated
before the target ground Plug: no open substitution into target slots. -/
def prepare (r : Request) : Option Plan := do
  let .ind phi := r.rule | none
  let ν := nominal r.scope
  let C := r.target
  let k := r.context.length
  let q : Seq := ⟨[],[indFormula phi]⟩
  if r.originalSequent ≠ q ∨ infer r.context (.ind phi) ≠ some q ∨
      C ≠ StockNominalShells.bracket ν r.context q then none else
  let src := RichGentzen.enter ν .nat
  let P := form src phi
  let S := form src phi.substSucc
  let Z := form ν (phi.subst .nat 0 (.num .zero))
  if instBody P .zero ≠ Z then none else
  let Step := E.all 0 (E.arr (E.number (.slot 0)) (E.arr P S))
  let Raw := E.arr (E.number (.slot 0)) P
  let Goal := E.all 0 Raw
  let F := rightF Step Goal (rightF Z (E.arr Step Goal) C)
  let n := bound F
  let a := E.p 0 n
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let body := WBody P
  let w := E.abs 0 body
  let i := E.invariant w
  let j := E.induct w
  let g := E.conj i j
  let m := E.ap w a
  let V := pos (E.arr g m) :: H
  let B := leftT g m V
  let T ← stepCase ν P S (neg j :: B)
  let yes := Tree.betaT 0 body a (.andT na pa
    (StockCanonicalSpec.identity pa (pos na :: pos pa :: pos (.conj na pa) :: rightT g m V)))
  let guardPlan := gAndF i j (invCase r phi P (neg i :: B)) (ready T)
  let p := gImpF Z (E.arr Step Goal) (gImpF Step Goal
    (one [0] (Tree.fresh 0 Raw n) (gImpF na pa
      (one [0] (Tree.allT 1 (testBody a) w) (gImpT g m guardPlan (ready yes))))))
  if decide (p.holes.length = 2) && p.holes.all (fun h => h.work.valid k) then some p else none

/-- Install exactly on the recorded literal proof path, replaying original
binder and side scopes. The .bot placeholder is never accepted unfilled. -/
def plugAt (k : Nat) (r : Cov) (out : Tree) (C : Br) (p : Tree)
    (site : Site) : Option Tree :=
  match site,p with
  | [],.bot =>
    if decide (C = r.roof) && out.audit k C then some out else none
  | 0::t,.notT a q => (plugAt k r out (neg a::C) q t).map (Tree.notT a)
  | 0::t,.notF a q => (plugAt k r out (pos a::C) q t).map (Tree.notF a)
  | 0::t,.andT a b q => (plugAt k r out (pos a::pos b::C) q t).map (Tree.andT a b)
  | 0::t,.andF a b l g => (plugAt k r out (neg a::C) l t).map (fun q => .andF a b q g)
  | 1::t,.andF a b l g => (plugAt k r out (neg b::C) g t).map (fun q => .andF a b l q)
  | 0::t,.allT s a x q =>
    (plugAt k r out (pos (E.plug x 0 a)::C) q t).map (Tree.allT s a x)
  | 0::t,.fresh s a n q =>
    (plugAt k r out (neg (E.plug (.p s n) 0 a)::C) q t).map (Tree.fresh s a n)
  | 0::t,.betaT s a x q =>
    (plugAt k r out (pos (E.plug x 0 a)::C) q t).map (Tree.betaT s a x)
  | 0::t,.betaF s a x q =>
    (plugAt k r out (neg (E.plug x 0 a)::C) q t).map (Tree.betaF s a x)
  | _,_ => none
termination_by structural site

structure Prepared (r : Request) where
  plan : Plan
  issued : prepare r = some plan

def sealPlan (r : Request) : Option (Prepared r) :=
  match h : prepare r with
  | none => none
  | some p => some ⟨p,h⟩

def finish (r : Request) (p : Prepared r) (forward reverse : Tree) : Option Tree := do
  let [a,b] := p.plan.holes | none
  let k := r.context.length
  let q ← plugAt k a.work forward r.target p.plan.draft a.path
  let q' ← plugAt k b.work reverse r.target q b.path
  if q'.audit k r.target then some q' else none

namespace Smoke
open StockIndMemberSymbolic.Smoke (c source R)

/-- The fixture instantiates and audits the two exact saved covariance
holes with the genuine R(n) linked-Number material, not a second Ind kit. -/
def memberBridge : Bool := Id.run do
  let root : StockTheoryLeafEnvelope.Root := ⟨c,source⟩
  let some ticket := StockTheoryLeafEnvelope.seal root [] | return false
  let some p := sealPlan ticket.request | return false
  let [a,b] := p.plan.holes | return false
  let aa := StockIndMemberSymbolic.moveMember R a.work.left a.work.point a.work.line a.work.roof
  let bb := StockIndMemberSymbolic.moveMember R b.work.left b.work.point b.work.line b.work.roof
  return (finish ticket.request p aa bb).isSome && (finish ticket.request p bb aa).isNone

#guard memberBridge

/-- Nat index0 is the Ind variable and index1 the older Nat; the
nested Real binder does not change their source indices, but does
shift their target de Bruijn slots. Class0 is an older captured guard. -/
def nestedPhi : Fm :=
  .all .real (.imp (.memN (.var 0) 0)
    (.and (.memR 0 0) (.memN (.add (.succ (.var 0)) (.var 1)) 0)))

def nestedRoot : StockTheoryLeafEnvelope.Root := ⟨[1,0,1],.ind nestedPhi⟩

def nestedScope : Bool := Id.run do
  let some r := StockTheoryLeafEnvelope.seal nestedRoot [] | return false
  let some p := sealPlan r.request | return false
  let ν := nominal r.request.scope
  let P := form (RichGentzen.enter ν .nat) nestedPhi
  let S := form (RichGentzen.enter ν .nat) nestedPhi.substSucc
  return p.plan.holes.length == 2 && decide (E.plug (.succ (.slot 0)) 0 P ≠ S)

#guard nestedScope

end Smoke
end StockIndMatrixEnvelope