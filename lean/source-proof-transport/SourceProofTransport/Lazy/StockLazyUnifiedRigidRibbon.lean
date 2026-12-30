
import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationShape

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedFront (Code Sleeve thinView revealHead)
open StockLazyLogicalPlan (Walk PaidHop makeRows)
open StockCanonicalArc (Hop)
open StockLazyUnifiedPreparation (IsJoined)

def Uses {R : Root} {k : Nat} (hk : 1 < k) (n : Nat) {F : Frame} (x : SCode R k F) :=
  (compile? hk n x).isSome = true

inductive Ribbon {R : Root} {k : Nat} (Good : ∀ {F : Frame}, Handle R k F → Prop) :
    {F : Frame} → SCode R k F → Nat → Prop where
  | view {F : Frame} (v : View R k F) :
      Good v.h → Ribbon Good (.view v) 1
  | notT {F : Frame} {a : Form} {l r : Role} (d : Read F l (pos (.neg a)))
      {x : SCode R k (⟨r,neg a⟩::F)} {n : Nat} :
      Ribbon Good x n → Ribbon Good (.sleeve (.notT a r d) x) (n+1)
  | notF {F : Frame} {a : Form} {l r : Role} (d : Read F l (neg (.neg a)))
      {x : SCode R k (⟨r,pos a⟩::F)} {n : Nat} :
      Ribbon Good x n → Ribbon Good (.sleeve (.notF a r d) x) (n+1)
  | andT {F : Frame} {a b : Form} {f l r : Role} (d : Read F f (pos (.conj a b)))
      {x : SCode R k (⟨l,pos a⟩::⟨r,pos b⟩::F)} {n : Nat} :
      Ribbon Good x n → Ribbon Good (.sleeve (.andT a b l r d) x) (n+1)
  | fork {F : Frame} {a b : Form} {f l r : Role} (d : Read F f (neg (.conj a b)))
      {x : SCode R k (⟨l,neg a⟩::F)} {y : SCode R k (⟨r,neg b⟩::F)} {n m : Nat} :
      Ribbon Good x n → Ribbon Good y m → Ribbon Good (.fork a b l r d x y) (max n m+1)

theorem ribbonUses {R : Root} {k : Nat} (hk : 1 < k)
    {Good : ∀ {F : Frame}, Handle R k F → Prop} {F : Frame} {x : SCode R k F} {n m : Nat}
    (r : Ribbon Good x n)
    (base : ∀ {D} (u : Handle R k D), Good u → ∀ i, m ≤ i → Uses hk i (.authored u)) :
    ∀ i, m+n ≤ i → Uses hk i x := by
  induction r with
  | view v good =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      unfold Uses
      simp only [compile?]
      obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp (base v.h good i (by omega))
      simp [revealHead,withHead,thinView,h,Option.bind_eq_bind]
  | notT _ _ ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      unfold Uses
      simp only [compile?]
      obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp (ih i (by omega))
      simp [revealHead,withHead,Sleeve.instruction,h,Option.bind_eq_bind]
  | notF _ _ ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      unfold Uses
      simp only [compile?]
      obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp (ih i (by omega))
      simp [revealHead,withHead,Sleeve.instruction,h,Option.bind_eq_bind]
  | andT _ _ ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      unfold Uses
      simp only [compile?]
      obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp (ih i (by omega))
      simp [revealHead,withHead,Sleeve.instruction,h,Option.bind_eq_bind]
  | @fork F a b f l r d x y n p _ _ ih jh =>
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      unfold Uses
      simp only [compile?]
      have h1 : m+n ≤ i := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left n p) m) (by omega)
      have h2 : m+p ≤ i := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right n p) m) (by omega)
      obtain ⟨L,u⟩ := Option.isSome_iff_exists.mp (ih i h1)
      obtain ⟨K,v⟩ := Option.isSome_iff_exists.mp (jh i h2)
      simp [revealHead,withHead,u,v,Option.bind_eq_bind]



/-- Only constructors representable by the monomorphic propositional emitter. -/
def RigidOp : StockCanonicalArc.Op → Prop
  | .notT .. | .notF .. | .andT .. => True
  | _ => False

inductive RigidUnary : List Hop → Prop where
  | nil : RigidUnary []
  | cons {h : Hop} {hs : List Hop} : RigidOp h.op → RigidUnary hs → RigidUnary (h::hs)

theorem rigidUnary {R : Root} {k : Nat} {F D : Frame} {site : Site} {n : Nat} {ops : List Hop}
    {Good : ∀ {F : Frame}, Handle R k F → Prop} {x : SCode R k D} {h : Nat}
    (p : Walk k site n F ops D) (q : RigidUnary ops) (decl : Ribbon Good x h) :
    ∃ y, StockLazyUnifiedFront.unary p x = some y ∧ Ribbon Good y (h+ops.length) := by
  induction p with
  | done => exact ⟨x,rfl,decl⟩
  | @more F D n move rest a p ih =>
    cases q with
    | cons yes tail =>
      obtain ⟨y,e,owned⟩ := ih tail decl
      rcases move with ⟨op,i⟩
      cases op <;> try contradiction
      all_goals
        simp only [StockLazyUnifiedFront.unary,StockLazyUnifiedFront.sleeve,Option.bind_eq_bind,
          Option.bind_some,e,pure,List.length_cons]
        refine ⟨_,rfl,?_⟩
      case notT => exact .notT _ owned
      case notF => exact .notF _ owned
      case andT => exact .andT _ owned

def HeadPresent {R : Root} {k : Nat} {F : Frame} (p : SCode R k F) :=
  ∃ hd, StockLazyUnifiedFront.generatedHead p = some hd

theorem Ribbon.hasHead {R : Root} {k : Nat} {F : Frame}
    {Good : ∀ {D : Frame}, Handle R k D → Prop}
    {x : SCode R k F} {n : Nat} (r : Ribbon Good x n) (hk : 1 < k) :
    StockLazyUnifiedFront.generatedHead x = some (revealHead hk x) := by
  cases r <;> rfl

inductive RigidJoin : List Hop → List Hop → Prop where
  | fork {a b : Form} {i : Option Nat} {xs ys : List Hop} :
      RigidUnary xs → RigidUnary ys → RigidJoin (⟨.andF1 a b,i⟩::xs) (⟨.andF2 a b,i⟩::ys)
  | shared {h : Hop} {xs ys : List Hop} :
      RigidOp h.op → RigidJoin xs ys → RigidJoin (h::xs) (h::ys)

theorem rigidJoined {R : Root} {k : Nat} {site : Site} {n : Nat} {F D P : Frame} {ls rs : List Hop}
    {Good : ∀ {F : Frame}, Handle R k F → Prop}
    (l : Walk k site n F ls D) (r : Walk k site n F rs P)
    (L : SCode R k D) (K : SCode R k P)
    (u : Ribbon Good L 1) (v : Ribbon Good K 1) (ok : RigidJoin ls rs) :
    ∃ q, StockLazyUnifiedFront.merge l r L K = some q ∧
      Ribbon Good q (max ls.length rs.length+1) := by
  have lengthStep (a b : Nat) : max (a+1) (b+1)+1 = (max a b+1)+1 := by
    simp [Nat.max_def]; split <;> rfl
  induction ok generalizing n F with
  | @fork a b i xs ys admL admR =>
    cases l with
    | more p tail =>
      cases r with
      | more q rest =>
        obtain ⟨x,left,hx⟩ := rigidUnary tail admL u
        obtain ⟨y,right,hy⟩ := rigidUnary rest admR v
        let read := StockLazyRouteEnv.principalRead p.focus (m:=neg (.conj a b)) rfl
        refine ⟨.fork a b _ _ read.2 x y,?_,?_⟩
        · simp [StockLazyUnifiedFront.merge,left,right,Option.bind_eq_bind,StockLazyUnifiedFront.joinFork,read]
        · change Ribbon Good (.fork a b _ _ read.2 x y) (max (xs.length+1) (ys.length+1)+1)
          rw [Nat.add_comm xs.length 1,Nat.add_comm ys.length 1]
          exact .fork _ hx hy
  | @shared h ls rs adm _ ih =>
    cases l with
    | more p tail =>
      cases r with
      | more q rest =>
        obtain ⟨c,joined,e⟩ := ih tail rest
        rcases h with ⟨op,i⟩
        cases op <;> try contradiction
        all_goals simp only [List.length_cons,lengthStep]
        case notT a =>
          let read := StockLazyRouteEnv.principalRead p.focus (m:=pos (.neg a)) rfl
          exact ⟨.sleeve (.notT a _ read.2) c,
            by simp [StockLazyUnifiedFront.merge,joined,Option.bind_eq_bind,StockLazyUnifiedFront.sleeve,read] <;> rfl,
            .notT _ e⟩
        case notF a =>
          let read := StockLazyRouteEnv.principalRead p.focus (m:=neg (.neg a)) rfl
          exact ⟨.sleeve (.notF a _ read.2) c,
            by simp [StockLazyUnifiedFront.merge,joined,Option.bind_eq_bind,StockLazyUnifiedFront.sleeve,read] <;> rfl,
            .notF _ e⟩
        case andT a b =>
          let read := StockLazyRouteEnv.principalRead p.focus (m:=pos (.conj a b)) rfl
          exact ⟨.sleeve (.andT a b _ _ read.2) c,
            by simp [StockLazyUnifiedFront.merge,joined,Option.bind_eq_bind,StockLazyUnifiedFront.sleeve,read] <;> rfl,
            .andT _ e⟩

theorem sameHeadUses {R : Root} {k : Nat} {F : Frame}
    (hk : 1 < k) (x y : SCode R k F) (e : revealHead hk x = revealHead hk y) (i : Nat) :
    Uses hk i x = Uses hk i y := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold Uses
    generalize hh : revealHead hk y = hd
    have hx : revealHead hk x = hd := e.trans hh
    rw [compileKnown hk _ i _ hx,compileKnown hk _ i _ hh]
    cases hd with
    | rule u => cases u <;> (simp only [withHead,Option.bind_eq_bind,Option.isSome_bind,pure,Option.isSome_some] <;> rfl)
    | ident => rfl
    | demand => rfl
    | guard => rfl
    | uncompiled => rfl

#print axioms rigidUnary
#print axioms rigidJoined
#print axioms sameHeadUses
end Aperture.Tier.RigidLazyCompiler
