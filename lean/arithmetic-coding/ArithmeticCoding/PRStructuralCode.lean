import ArithmeticCoding.Primitive
/-! Linear-size binary-tree structural comparison of finite arity-indexed PR syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Bridge
inductive PRShape where
  | leaf (tag payload : Nat)
  | fork (tag payload : Nat) (l r : PRShape)
  deriving DecidableEq

def shapeArray : {n : Nat}→(Fin n→PRShape)→PRShape
  | 0,_=>.leaf 5 0
  | n+1,gs=>.fork 5 n (gs 0) (shapeArray (fun i=>gs i.succ))
theorem shapeArrayInj {n : Nat} {a b : Fin n→PRShape}
    (h : shapeArray a=shapeArray b) : ∀ i,a i=b i := by
  induction n with
  | zero=>intro i; exact Fin.elim0 i
  | succ n ih=>
    simp only [shapeArray,PRShape.fork.injEq,true_and] at h
    exact Fin.cases h.1 (ih h.2)
def PR.shape {n : Nat} : PR n→PRShape
  | .zero=>.leaf 0 0
  | .succ=>.leaf 1 0
  | .proj i=>.leaf 2 i.val
  | @PR.comp _ m f gs=>.fork 3 m f.shape (shapeArray fun i=>(gs i).shape)
  | .recN b r=>.fork 4 0 b.shape r.shape

theorem PR.shapeInjAux {k : Nat} (p : PR k) :
    ∀ {l : Nat} (q : PR l), k=l → p.shape=q.shape → HEq p q := by
  induction p <;> intro l q arity h <;> cases q <;>
    simp (config:={decide:=true}) only [PR.shape,PRShape.leaf.injEq,PRShape.fork.injEq,false_and,true_and] at h
  all_goals try contradiction
  case zero.zero => subst_vars; rfl
  case succ.succ => rfl
  case proj.proj =>
    subst_vars
    exact heq_of_eq (congrArg PR.proj (Fin.ext h))
  case comp.comp ih ihs _ _ _ =>
    obtain ⟨a,b,c⟩:=h
    subst_vars
    have f := eq_of_heq (ih _ rfl b)
    have g := funext fun i=>eq_of_heq (ihs i _ rfl (shapeArrayInj c i))
    subst_vars
    rfl
  case recN.recN ih is _ _ _ =>
    have := Nat.succ.inj arity
    subst_vars
    have f:=eq_of_heq (ih _ rfl h.1)
    have g:=eq_of_heq (is _ rfl h.2)
    subst_vars
    rfl

theorem PR.shapeInj {n : Nat} {p q : PR n} (h : p.shape=q.shape) : p=q :=
  eq_of_heq (p.shapeInjAux q rfl h)

def PR.nodes {n : Nat} : PR n→Nat
  | .zero=>1
  | .succ=>1
  | .proj _=>1
  | .comp f gs=>f.nodes+(List.ofFn fun i=>(gs i).nodes).sum+1
  | .recN b r=>b.nodes+r.nodes+1
#print axioms PR.shapeInj
end Aperture.Bridge
