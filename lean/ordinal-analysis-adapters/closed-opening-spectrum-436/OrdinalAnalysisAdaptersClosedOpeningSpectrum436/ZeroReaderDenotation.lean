import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderInfinitary
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree

namespace ParameterFreeReaders.ZeroReader
open Aperture Aperture.Tree Aperture.InfinitaryTyped
open ParameterFreeReaders.Buchholz.ID.Candidates
set_option autoImplicit true

abbrev VD (A : SimpleTy) := Denote (valTy A)
abbrev KD (A : SimpleTy) := VD A→Tree Nat
abbrev CD (A : SimpleTy) := KD A→Tree Nat

@[simp] theorem evalWeaken {Γ a b} (t : Aperture.InfinitaryTyped.Term Γ a)
    (e : Env Γ) (x : Denote b) : t.weaken.eval (e.cons x)=t.eval e :=
  t.evalRename (fun v=>.succ v) (e.cons x)

theorem evalKeepHead {Γ a k b} (t : Aperture.InfinitaryTyped.Term (a::Γ) b)
    (e : Env Γ) (x : Denote a) (y : Denote k) :
    (t.rename keepHead).eval (Env.cons (Env.cons e y) x)=t.eval (e.cons x) := by
  rw [Aperture.InfinitaryTyped.Term.evalRename]
  congr 1
  funext _ v
  cases v <;> rfl

@[simp] theorem evalRet {Γ A} (v : VT Γ A) (e : Env Γ) (k : KD A) :
    (retT v).eval e k=k (v.eval e) := by
  change k (v.weaken.eval (Env.cons (a:=kTy A) e k))=k (v.eval e)
  rw [evalWeaken]

@[simp] theorem evalBind {Γ A B} (f : CT Γ A) (h : CT (valTy A::Γ) B) (e : Env Γ) (k : KD B) :
    (bindT f h).eval e k=f.eval e (fun x=>h.eval (e.cons x) k) := by
  change f.weaken.eval (Env.cons (a:=kTy B) e k) (fun x=>(h.rename keepHead).eval (Env.cons (a:=valTy A) (Env.cons (a:=kTy B) e k) x) k)=_
  rw [evalWeaken]
  apply congrArg (f.eval e)
  funext x
  rw [evalKeepHead]

def iterD {A : SimpleTy} (n : Nat) (f : VD (.arr .nat (.arr A A))) (z : VD A) (k : KD A) : Tree Nat :=
  match n with
  | 0=>k z
  | n+1=>f .leaf (fun g=>g z (fun y=>iterD n f y k))

@[simp] theorem evalIter {Γ A} (n : Nat) (f : VT Γ (.arr .nat (.arr A A))) (z : VT Γ A) (k : KT Γ A)
    (e : Env Γ) : (iterT n f z k).eval e=iterD n (f.eval e) (z.eval e) (k.eval e) := by
  induction n generalizing Γ with
  | zero=>rfl
  | succ n ih=>
    change f.eval e .leaf (fun g=>g (z.weaken.eval (Env.cons e g)) (fun y=>
      (iterT n f.weaken.weaken (.var .zero) k.weaken.weaken).eval (Env.cons (Env.cons e g) y)))=_
    simp only [evalWeaken,ih]
    rfl

@[simp] theorem evalChoose {Γ A} (f : Aperture.InfinitaryTyped.Var Γ (valTy (.arr .nat (.arr A A))))
    (z : Aperture.InfinitaryTyped.Var Γ (valTy A)) (e : Env Γ) (k : KD A) :
    (chooseT f z).eval e k=.node (fun n=>iterD n (e f) (e z) k) := by
  change Tree.node (fun n=>(iterT n (.var (.succ f)) (.var (.succ z)) (.var .zero)).eval (Env.cons e k))=_
  congr 1
  funext n
  rw [evalIter]
  rfl

@[simp] theorem evalDraw {Γ} (e : Env Γ) (k : KD .nat) :
    drawT.eval e k=.node (fun _=>k .leaf) := rfl

theorem simpleVarZero {Γ A} :
    simpleVar (Γ:=A::Γ) (i:=0) (A:=A) rfl=.zero := rfl

theorem simpleVarSucc {Γ A C i} (h : Γ[i]?=some A) :
    simpleVar (Γ:=C::Γ) (i:=i+1) (A:=A) (by exact h)=.succ (simpleVar h) := rfl

#print axioms evalBind
#print axioms evalIter
#print axioms evalChoose
end ParameterFreeReaders.ZeroReader
