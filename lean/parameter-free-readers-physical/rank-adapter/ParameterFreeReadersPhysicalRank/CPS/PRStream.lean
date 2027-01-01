import GradedClocks.Realization.CPS.Primitive
import GradedClocks.Realization.CPS.Simulation
import ParameterFreeReaders.StreamSemantics
namespace Aperture.Pure.LazyCPS.PRSource
set_option autoImplicit false
open ParameterFreeReaders
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

open Aperture.Bridge

def codeArgs (c : Nat) : Arg 3 :=
  Fin.cases (fun _=>numeral c) (Fin.cases (fun k=>v[k+1]) (Fin.cases (fun k=>v[k]) Fin.elim0))

def dispatchBody (p : PR 3) (c : Nat) : S := prExpr p (codeArgs c) 0

def literalOp (p : PR 3) : ParameterFreeReaders.Op := fun c a b => p.eval (cons c (cons a (cons b Fin.elim0)))

theorem codeArgsRep {g : Nat→Nat} {ρ : Nat→BValue} {a b c : Nat}
    {x y : BValue} (hx : BNum g a x) (hy : BNum g b y) :
    ArgRep g (codeArgs c) 0 (bExtend y (bExtend x ρ)) (cons c (cons a (cons b Fin.elim0))) := by
  intro k η hη i q
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun t=>Fin.elim0 t) j) j) i
  · exact ⟨_,.gen _ _ _,numeralRep _ _ _⟩
  · exact ⟨_,.var _ _ _,by simp only [cons,Fin.cases_succ,Fin.cases_zero,Nat.zero_add]; rw [hη 1]; exact hx⟩
  · exact ⟨_,.var _ _ _,by simp only [cons,Fin.cases_succ,Fin.cases_zero,Nat.zero_add]; rw [← Nat.add_zero k,hη 0]; exact hy⟩

theorem dispatchBodyRep {g : Nat→Nat} {ρ : Nat→BValue} {a b c q : Nat}
    {x y : BValue} (p : PR 3) (hx : BNum g a x) (hy : BNum g b y) :
    ∃ v, BEval g (dispatchBody p c) (bExtend y (bExtend x ρ)) q v q ∧ BNum g (literalOp p c a b) v :=
  prExprRep p g _ _ _ _ (codeArgsRep hx hy) q

def liftName (σ : Nat→Nat) : Nat→Nat
  | 0 => 0
  | i+1 => σ i+1

/-- Church elaboration directly under a variable-index environment. The
numerical let-bindings are the literal nested bindings of the named IR;
their fresh binders shift the original source names. -/
def elaborateAt (p : PR 3) (σ : Nat→Nat) : ParameterFreeReaders.Term→S
  | .var i => .var (σ i)
  | .lam b => .lam (elaborateAt p (liftName σ) b)
  | .app f a => .app (elaborateAt p σ f) (elaborateAt p σ a)
  | .gen b => .gen (elaborateAt p σ b)
  | .spec b => .spec (elaborateAt p σ b)
  | .draw => .draw
  | .num n => numeral n
  | .recur n z s =>
      (λs ((λs ((λs loopTerm) @s elaborateAt p (fun i=>σ i+2) s)) @s
        elaborateAt p (fun i=>σ i+1) z)) @s elaborateAt p σ n
  | .prim c x y => (λs ((λs (dispatchBody p c)) @s elaborateAt p (fun i=>σ i+1) y)) @s elaborateAt p σ x

def elaborate (p : PR 3) := elaborateAt p id

inductive BRelated (p : PR 3) (g : Nat→Nat) : ParameterFreeReaders.Value→BValue→Prop where
  | num {n v} : BNum g n v → BRelated p g (.num n) v
  | lam {b e ρ σ} : (∀ i v, e[i]?=some v → BRelated p g v (ρ (σ i))) →
      BRelated p g (.lam b e) (.clos (elaborateAt p (liftName σ) b) ρ)
  | poly {b e ρ σ} : (∀ i v, e[i]?=some v → BRelated p g v (ρ (σ i))) →
      BRelated p g (.poly b e) (.poly (elaborateAt p σ b) ρ)

def EnvRel (p : PR 3) (g : Nat→Nat) (e : List ParameterFreeReaders.Value) (ρ : Nat→BValue) (σ : Nat→Nat) : Prop :=
  ∀ i v, e[i]?=some v → BRelated p g v (ρ (σ i))

theorem extendRel {p : PR 3} {g : Nat→Nat} {e : List ParameterFreeReaders.Value} {ρ : Nat→BValue} {σ : Nat→Nat}
    {a : ParameterFreeReaders.Value} {b : BValue} (h : EnvRel p g e ρ σ) (ha : BRelated p g a b) :
    EnvRel p g (a::e) (bExtend b ρ) (liftName σ) := by
  intro i v hv
  cases i with
  | zero => simp at hv; subst v; exact ha
  | succ i => exact h i v hv

theorem shiftRel {p : PR 3} {g : Nat→Nat} {e : List ParameterFreeReaders.Value} {ρ : Nat→BValue}
    {σ : Nat→Nat} (b : BValue) (h : EnvRel p g e ρ σ) :
    EnvRel p g e (bExtend b ρ) (fun i=>σ i+1) := h

theorem primElabEval {g : Nat→Nat} {x y : S} {ρ : Nat→BValue} {q r s a b c : Nat} {u v : BValue}
    (p : PR 3) (hx : BEval g x ρ q u r) (hy : BEval g y (bExtend u ρ) r v s)
    (hn : BNum g a u) (hm : BNum g b v) :
    ∃ w, BEval g ((λs ((λs dispatchBody p c) @s y)) @s x) ρ q w s ∧ BNum g (literalOp p c a b) w := by
  obtain ⟨w,hw,hr⟩ := dispatchBodyRep (ρ:=ρ) (c:=c) (q:=s) p hn hm
  exact ⟨w,.app (.lam _ _ _) hx (.beta (.app (.lam _ _ _) hy (.beta hw))),hr⟩

open ParameterFreeReaders.Stream in
theorem streamElaborate {p : PR 3} {g : Nat→Nat} {t : ParameterFreeReaders.Term}
    {e : List ParameterFreeReaders.Value} {q r : Nat} {v : ParameterFreeReaders.Value}
    (h : Eval (literalOp p) g t e q v r) :
    ∀ ρ σ, EnvRel p g e ρ σ → ∃ w, BEval g (elaborateAt p σ t) ρ q w r ∧ BRelated p g v w := by
  apply Eval.rec
    (motive_1:=fun t e q v r _ => ∀ ρ σ, EnvRel p g e ρ σ → ∃ w, BEval g (elaborateAt p σ t) ρ q w r ∧ BRelated p g v w)
    (motive_2:=fun f a q v r _ => ∀ u b, BRelated p g f u → BRelated p g a b →
      ∃ w, BApply g u b q w r ∧ BRelated p g v w)
    (motive_3:=fun f i n z q v r _ => ∀ u a, BRelated p g f u → BRelated p g z a →
      BIndexed g u i n a q (BRelated p g v) r)
    _ _ _ _ _ _ _ _ _ _ _ _ h
  · intro i e v q hv ρ σ hr
    exact ⟨_,.var _ _ _,hr i v hv⟩
  · intro n e q ρ σ he
    exact ⟨_,.gen _ _ _,.num (numeralRep _ _ _)⟩
  · intro t e q ρ σ he
    exact ⟨_,.lam _ _ _,.lam he⟩
  · intro t e q ρ σ he
    exact ⟨_,.gen _ _ _,.poly he⟩
  · intro e q ρ σ he
    exact ⟨_,.draw _ _,.num (bNumRaw _ _)⟩
  · intro f x e v a w q r s z hf hx ha ifun ix ia ρ σ he
    obtain ⟨u,hu,hur⟩:=ifun ρ σ he
    obtain ⟨b,hb,hbr⟩:=ix ρ σ he
    obtain ⟨w,hw,hwr⟩:=ia u b hur hbr
    exact ⟨w,.app hu hb hw,hwr⟩
  · intro t e b env v q r z ht hb it ib ρ σ he
    obtain ⟨u,hu,hur⟩:=it ρ σ he
    cases hur with
    | poly hr =>
      obtain ⟨w,hw,hwr⟩:=ib _ _ hr
      exact ⟨w,.spec hu (.poly hw),hwr⟩
  · intro n z s e k a f v q r u w j hn hz hs hi in' iz is ii ρ σ he
    obtain ⟨nv,hn,hnr⟩:=in' ρ σ he
    obtain ⟨av,ha,har⟩:=iz _ _ (shiftRel nv he)
    obtain ⟨fv,hf,hfr⟩:=is _ _ (shiftRel av (shiftRel nv he))
    have hv:=ii fv av hfr har
    cases hnr with
    | num hnum => exact prLoopElabEval hn ha hf hnum hv
  · intro c t u e a b q r s ht hu it iu ρ σ he
    obtain ⟨x,hx,hxr⟩:=it ρ σ he
    obtain ⟨y,hy,hyr⟩:=iu _ _ (shiftRel x he)
    cases hxr with
    | num hnum =>
      cases hyr with
      | num hnm =>
        obtain ⟨w,hw,hwr⟩:=primElabEval (c:=c) p hx hy hnum hnm
        exact ⟨w,hw,.num hwr⟩
  · intro t e a v q r h ih u b hu hb
    cases hu with
    | lam he =>
      obtain ⟨w,hw,hwr⟩:=ih _ _ (extendRel he hb)
      exact ⟨w,.beta hw,hwr⟩
  · intro f i z q u a hu ha
    exact ⟨ha,rfl⟩
  · intro f i n z a b v q r s w ha hb hi ia ib ii u x hu hx
    intro k hk
    obtain ⟨aa,haa,har⟩ := ia u k hu (.num hk)
    obtain ⟨bb,hbb,hbr⟩ := ib aa x har hx
    exact ⟨aa,bb,r,s,haa,hbb,ii u bb hu hbr⟩
/-- Actual closed source evaluator to pure CPS, exact reply index. -/
theorem sourcePureTrace {p : PR 3} {g : Nat→Nat} {t : ParameterFreeReaders.Term}
    {q r : Nat} {v : ParameterFreeReaders.Value}
    (h : ParameterFreeReaders.Stream.Eval (literalOp p) g t [] q v r) :
    Trace g (code (elaborate p t) T.var (.lam .z)) q .z r := by
  obtain ⟨w,hw,_⟩ := streamElaborate h BValue.free id (by intro i v e; simp at e)
  exact simulateSeed hw

#print axioms sourcePureTrace
#print axioms streamElaborate
end Aperture.Pure.LazyCPS.PRSource
