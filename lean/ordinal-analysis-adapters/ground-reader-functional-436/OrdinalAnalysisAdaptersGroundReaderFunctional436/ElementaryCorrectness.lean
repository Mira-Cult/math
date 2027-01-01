import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryFunctions
/-! Semantic correctness of the elementary functional compiler for all
typed terms and all oracles. The proof relates actual RPR syntax at
ground type to ordinary finite-type functions, and is stable under
arbitrary numeric-context substitutions. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace Ground.Elementary
open Aperture.Bridge

def Rel (A : Ty) {n : Nat} (f : Nat→Nat) (xs : Fin n→Nat) :
    Sem A n→Denote A→Prop :=
  match A with
  | .nat=>fun p a=>p.eval f xs=a
  | .arr a b=>fun p v=>
    ∀ (m : Nat) (σ : Fin n→RPR m) (ys : Fin m→Nat) (q : Sem a m) (u : Denote a),
      (∀ i,(σ i).eval f ys=xs i)→Rel a f ys q u→Rel b f ys (p m σ q) (v u)

theorem relSubst (A : Ty) {n m : Nat} (f : Nat→Nat)
    (xs : Fin n→Nat) (ys : Fin m→Nat) (p : Sem A n) (v : Denote A)
    (σ : Fin n→RPR m) (eq : ∀ i,(σ i).eval f ys=xs i)
    (h : Rel A f xs p v) : Rel A f ys (substSem A p σ) v := by
  cases A with
  | nat=>
    change (RPR.comp p σ).eval f ys=v
    change p.eval f (fun i=>(σ i).eval f ys)=v
    rw [show (fun i=>(σ i).eval f ys)=xs from funext eq]
    exact h
  | arr a b=>
    intro l τ zs q u eq' hu
    apply h l (fun i=>.comp (σ i) τ) zs q u
    · intro i
      rw [RPR.eval,show (fun j=>(τ j).eval f zs)=ys from funext eq']
      exact eq i
    · exact hu

theorem relCall {A B : Ty} {n : Nat} (f : Nat→Nat) (xs : Fin n→Nat)
    (p : Sem (.arr A B) n) (v : Denote (.arr A B)) (q : Sem A n) (w : Denote A)
    (hp : Rel (.arr A B) f xs p v) (hq : Rel A f xs q w) :
    Rel B f xs (call p q) (v w) :=
  hp n (idArgs n) xs q w (fun _=>rfl) hq

def EnvRel {Γ n} (f : Nat→Nat) (xs : Fin n→Nat) (c : CEnv Γ n) (d : DEnv Γ) : Prop :=
  ∀ {A} (i : Var Γ A),Rel A f xs (c i) (d i)

theorem envSubst {Γ n m} (f : Nat→Nat) (xs : Fin n→Nat) (ys : Fin m→Nat)
    (c : CEnv Γ n) (d : DEnv Γ) (σ : Fin n→RPR m)
    (eq : ∀ i,(σ i).eval f ys=xs i) (h : EnvRel f xs c d) :
    EnvRel f ys (substEnv c σ) d :=
  fun {A} i=>relSubst A f xs ys (c i) (d i) σ eq (h i)

theorem envExtend {Γ n A} (f : Nat→Nat) (xs : Fin n→Nat)
    (c : CEnv Γ n) (d : DEnv Γ) (v : Sem A n) (w : Denote A)
    (h : EnvRel f xs c d) (hw : Rel A f xs v w) :
    EnvRel f xs (extendC c v) (extendD d w) := by
  intro B i
  cases i with
  | here=>exact hw
  | there j=>exact h j

theorem recStepExact {n : Nat} (f : Nat→Nat) (xs : Fin n→Nat)
    (s : Sem (.arr .nat (.arr .nat .nat)) n) (v : Nat→Nat→Nat)
    (h : Rel (.arr .nat (.arr .nat .nat)) f xs s v) (acc i : Nat) :
    (recStep s).eval f (cons acc (cons i xs))=v acc i := by
  let ys:=cons acc (cons i xs)
  let σ : Fin n→RPR (n+2) := fun i=>.proj i.succ.succ
  have h1 : Rel (.arr .nat .nat) f ys (s (n+2) σ (.proj 0)) (v acc) :=
    h (n+2) σ ys (.proj 0) acc (fun _=>rfl) rfl
  exact relCall f ys (s (n+2) σ (.proj 0)) (v acc) (.proj 1) i h1 rfl

theorem recCodeExact {n : Nat} (f : Nat→Nat) (xs : Fin n→Nat)
    (a b : RPR n) (s : Sem (.arr .nat (.arr .nat .nat)) n)
    (v : Nat→Nat→Nat) (hv : Rel (.arr .nat (.arr .nat .nat)) f xs s v) :
    (recCode a b s).eval f xs=
      Nat.rec (motive:=fun _=>Nat) (b.eval f xs) (fun i z=>v z i) (a.eval f xs) := by
  unfold recCode
  rw [RPR.eval]
  change (RPR.recN b (recStep s)).eval f (fun j=>(Fin.cases (motive:=fun _=>RPR n) a RPR.proj j).eval f xs)=_
  have eq : (fun j=>(Fin.cases (motive:=fun _=>RPR n) a RPR.proj j).eval f xs)=cons (a.eval f xs) xs := by
    funext j
    exact Fin.cases rfl (fun _=>rfl) j
  rw [eq]
  change Nat.rec (motive:=fun _=>Nat) (b.eval f xs)
    (fun i z=>(recStep s).eval f (cons z (cons i xs))) (a.eval f xs)=_
  rw [show (fun i z=>(recStep s).eval f (cons z (cons i xs)))=(fun i z=>v z i) from
    funext (fun i=>funext (fun z=>recStepExact f xs s v hv z i))]

theorem Term.correct {Γ A} (t : Term Γ A) {n : Nat}
    (f : Nat→Nat) (xs : Fin n→Nat) (c : CEnv Γ n) (d : DEnv Γ)
    (h : EnvRel f xs c d) : Rel A f xs (t.compile c) (t.den f d) := by
  induction t generalizing n with
  | var i=>exact h i
  | zero=>rfl
  | succ=>
    intro m σ ys q u eq hq
    change (RPR.comp .succ (fun _=>q)).eval f ys=u+1
    change q.eval f ys+1=(u:Nat)+1
    rw [show q.eval f ys=u from hq]
  | ask=>
    intro m σ ys q u eq hq
    change (RPR.comp .ask (fun _=>q)).eval f ys=f u
    change f (q.eval f ys)=f u
    rw [show q.eval f ys=u from hq]
  | prim p ts ih=>
    change (RPR.comp (RPR.embed p) (fun i=>(ts i).compile c)).eval f xs=
      p.eval (fun i=>(ts i).den f d)
    change (RPR.embed p).eval f (fun i=>((ts i).compile c : RPR n).eval f xs)=_
    rw [RPR.embed_eval]
    congr
    funext i
    exact ih i xs c d h
  | lam b ih=>
    intro m σ ys q u eq hq
    exact ih ys (extendC (substEnv c σ) q) (extendD d u)
      (envExtend f ys _ _ _ _ (envSubst f xs ys c d σ eq h) hq)
  | app a b ih jh=>
    exact relCall f xs _ _ _ _ (ih xs c d h) (jh xs c d h)
  | recN a b s ia ib is=>
    change (recCode (a.compile c) (b.compile c) (s.compile c)).eval f xs=_
    have ha : (a.compile c : RPR n).eval f xs=a.den f d := ia xs c d h
    have hb : (b.compile c : RPR n).eval f xs=b.den f d := ib xs c d h
    have hs:=is xs c d h
    rw [recCodeExact _ _ _ _ _ _ hs,ha,hb]
    rfl

theorem emitExact (t : Term [] .nat) (f : Nat→Nat) :
    (emit t).eval f Fin.elim0=t.den f emptyD :=
  t.correct f Fin.elim0 (emptyC 0) emptyD (fun {_} i=>nomatch i)

theorem emitRegistersExact (t : Term [] .nat) (f : Nat→Nat) :
    (emit t).compile.eval f Fin.elim0=t.den f emptyD := by
  rw [RPR.compile_eval,emitExact]

#print axioms Term.correct
#print axioms emitExact
#print axioms emitRegistersExact
end Ground.Elementary
