
import SourceProofTransport.Lazy.StockLazyUnifiedRigidLowering

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedFront (revealHead)
abbrev SCode := StockLazyUnifiedFront.Code
abbrev Instr := StockLazyUnifiedCommand.Instr

/-- Correspondence to the *actual* front end, indexed by the original
source code and carrying a typed, syntactically generated E body. No
already-rendered tree, supplied child body or evaluator is an input. -/
inductive Emits {R : Root} {k : Nat} (hk : 1 < k) : {F : Frame} → SCode R k F → Body F → Prop where
  | thin {F D : Frame} {x : SCode R k F} {y : SCode R k D} {v : Body D} (m : ThinMap F D) :
      revealHead hk x = .rule (.thin m y) → Emits hk y v → Emits hk x (v.rehost (pull m))
  | cut {F : Frame} {a : Form} {l r : Role} {x : SCode R k F}
      {L : SCode R k (⟨l,neg a⟩::F)} {R' : SCode R k (⟨r,pos a⟩::F)}
      {u : Body (⟨l,neg a⟩::F)} {v : Body (⟨r,pos a⟩::F)}
      (well : a.kind k [] = some .fm) :
      revealHead hk x = .rule (.cut a l r well L R') →
      Emits hk L u → Emits hk R' v → Emits hk x (RigidLazyCompiler.cut u v)
  | andR {F : Frame} {a b : Form} {f l m : Role} {x : SCode R k F}
      {L : SCode R k (⟨l,neg a⟩::F)} {R' : SCode R k (⟨m,neg b⟩::F)}
      {u : Body (⟨l,neg a⟩::F)} {v : Body (⟨m,neg b⟩::F)} (q : Read F f (neg (.conj a b))) :
      revealHead hk x = .rule (.andF a b l m q L R') →
      Emits hk L u → Emits hk R' v → Emits hk x (RigidLazyCompiler.andR q u v)
  | andL {F : Frame} {a b : Form} {f l m : Role} {x : SCode R k F}
      {K : SCode R k (⟨l,pos a⟩::⟨m,pos b⟩::F)}
      {v : Body (⟨l,pos a⟩::⟨m,pos b⟩::F)} (q : Read F f (pos (.conj a b))) :
      revealHead hk x = .rule (.andT a b l m q K) → Emits hk K v →
      Emits hk x (RigidLazyCompiler.andL q v)
  | notT {F : Frame} {a : Form} {f r : Role} {x : SCode R k F}
      {K : SCode R k (⟨r,neg a⟩::F)} {v : Body (⟨r,neg a⟩::F)} (q : Read F f (pos (.neg a))) :
      revealHead hk x = .rule (.notT a r q K) → Emits hk K v →
      Emits hk x (RigidLazyCompiler.notT q v)
  | notF {F : Frame} {a : Form} {f r : Role} {x : SCode R k F}
      {K : SCode R k (⟨r,pos a⟩::F)} {v : Body (⟨r,pos a⟩::F)} (q : Read F f (neg (.neg a))) :
      revealHead hk x = .rule (.notF a r q K) → Emits hk K v →
      Emits hk x (RigidLazyCompiler.notF q v)
  | identHead {F : Frame} {a : Form} {l r : Role} {x : SCode R k F}
      (p : Read F l (pos a)) (q : Read F r (neg a)) :
      revealHead hk x = .ident p q → Emits hk x (ident p q)
  | identRule {F : Frame} {a b : Form} {l r : Role} {x : SCode R k F}
      (p : Read F l (pos (.ap a b))) (q : Read F r (neg (.ap a b))) :
      revealHead hk x = .rule (.ident a b p q) → Emits hk x (ident p q)
  | bot {F : Frame} {r : Role} {x : SCode R k F} (q : Read F r (pos .bot)) :
      revealHead hk x = .rule (.bot q) → Emits hk x (RigidLazyCompiler.bot q)

abbrev Lowered {R : Root} {k : Nat} (hk : 1 < k) {F : Frame} (p : SCode R k F) :=
  {v : Body F // Emits hk p v}

/-- Independent discriminator with proof-irrelevant actual origin. This is
  an elaboration seam: the evaluator still observes the real head once. -/
def withHead {R : Root} {k : Nat} (hk : 1 < k) {F : Frame} (x : SCode R k F)
    (kid : ∀ {D : Frame} (p : SCode R k D), Option (Lowered hk p))
    (head : StockLazyUnifiedFront.Head R k F) (own : revealHead hk x = head) :
    Option (Lowered hk x) :=
  match head with
    | .rule (.thin m y) => do
      let v ← kid y
      pure ⟨_,.thin m own v.property⟩
    | .rule (.cut _ _ _ w L R') => do
      let u ← kid L
      let v ← kid R'
      pure ⟨_,.cut w own u.property v.property⟩
    | .rule (.andF _ _ _ _ q L R') => do
      let u ← kid L
      let v ← kid R'
      pure ⟨_,.andR q own u.property v.property⟩
    | .rule (.andT _ _ _ _ q K) => do
      let v ← kid K
      pure ⟨_,.andL q own v.property⟩
    | .rule (.notT _ _ q K) => do
      let v ← kid K
      pure ⟨_,.notT q own v.property⟩
    | .rule (.notF _ _ q K) => do
      let v ← kid K
      pure ⟨_,.notF q own v.property⟩
    | .ident p q => some ⟨_,.identHead p q own⟩
    | .rule (.ident _ _ p q) => some ⟨_,.identRule p q own⟩
    | .rule (.bot q) => some ⟨_,.bot q own⟩
    | _ => none

/-- Static source depth, no proof execution or provider query. -/
def compile? {R : Root} {k : Nat} (hk : 1 < k) : (n : Nat) → {F : Frame} →
    (p : SCode R k F) → Option (Lowered hk p)
  | 0,_,_ => none
  | n+1,_,x => withHead hk x (compile? hk n) (revealHead hk x) rfl
termination_by structural n => n

theorem compileKnown {R : Root} {k : Nat} (hk : 1 < k) {F : Frame} (x : SCode R k F)
    (n : Nat) (head : StockLazyUnifiedFront.Head R k F) (own : revealHead hk x = head) :
    compile? hk (n+1) x = withHead hk x (compile? hk n) head own := by
  let before : {y // revealHead hk x = y} := ⟨revealHead hk x,rfl⟩
  let after : {y // revealHead hk x = y} := ⟨head,own⟩
  have eq : before = after := Subtype.ext own
  exact congrArg (fun t : {y // revealHead hk x = y} =>
    withHead hk x (compile? hk n) t.1 t.2) eq

theorem tameOf {G : List Ty} {t : Pgm} {a : Ty} (p : HCode G t a) (g : Nat) :
    Native.Ask.simple (p.typed g) = true := by
  induction p with
  | lam p ih => exact ih
  | bind p q ih jq => exact Bool.and_eq_true_iff.mpr ⟨ih,jq⟩
  | _ => rfl

def checked {F : Frame} (p : Body F) :
    Source.Tame.Check 0 (layout F) p.1 .ground := ⟨p.2.typed 0,tameOf p.2 0⟩

#print axioms compile?
#print axioms checked
end Aperture.Tier.RigidLazyCompiler
