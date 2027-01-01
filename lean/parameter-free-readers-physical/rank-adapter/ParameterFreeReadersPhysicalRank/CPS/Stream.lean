import GradedClocks.Realization.CPS.Decode
import ParameterFreeReaders.StreamSemantics
import ParameterFreeReadersCoding.VeblenWitness.Schedule
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
open ParameterFreeReaders
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

def liftName (σ : Nat→Nat) : Nat→Nat
  | 0 => 0
  | i+1 => σ i+1

/-- Church elaboration directly under a variable-index environment. The
numerical let-bindings are the literal nested bindings of the named IR;
their fresh binders shift the original source names. -/
def elaborateAt (σ : Nat→Nat) : ParameterFreeReaders.Term→S
  | .var i => .var (σ i)
  | .lam b => .lam (elaborateAt (liftName σ) b)
  | .app f a => .app (elaborateAt σ f) (elaborateAt σ a)
  | .gen b => .gen (elaborateAt σ b)
  | .spec b => .spec (elaborateAt σ b)
  | .draw => .draw
  | .num n => numeral n
  | .recur n z s =>
      (λs ((λs ((λs loopTerm) @s elaborateAt (fun i=>σ i+2) s)) @s
        elaborateAt (fun i=>σ i+1) z)) @s elaborateAt σ n
  | .prim _ x y => (λs ((λs (decodeTerm @s v[1])) @s elaborateAt (fun i=>σ i+1) y)) @s elaborateAt σ x

def elaborate := elaborateAt id

inductive BRelated (g : Nat→Nat) : ParameterFreeReaders.Value→BValue→Prop where
  | num {n v} : BNum g n v → BRelated g (.num n) v
  | lam {b e ρ σ} : (∀ i v, e[i]?=some v → BRelated g v (ρ (σ i))) →
      BRelated g (.lam b e) (.clos (elaborateAt (liftName σ) b) ρ)
  | poly {b e ρ σ} : (∀ i v, e[i]?=some v → BRelated g v (ρ (σ i))) →
      BRelated g (.poly b e) (.poly (elaborateAt σ b) ρ)

def EnvRel (g : Nat→Nat) (e : List ParameterFreeReaders.Value) (ρ : Nat→BValue) (σ : Nat→Nat) : Prop :=
  ∀ i v, e[i]?=some v → BRelated g v (ρ (σ i))

theorem extendRel {g : Nat→Nat} {e : List ParameterFreeReaders.Value} {ρ : Nat→BValue} {σ : Nat→Nat}
    {a : ParameterFreeReaders.Value} {b : BValue} (h : EnvRel g e ρ σ) (ha : BRelated g a b) :
    EnvRel g (a::e) (bExtend b ρ) (liftName σ) := by
  intro i v hv
  cases i with
  | zero => simp at hv; subst v; exact ha
  | succ i => exact h i v hv

theorem shiftRel {g : Nat→Nat} {e : List ParameterFreeReaders.Value} {ρ : Nat→BValue}
    {σ : Nat→Nat} (b : BValue) (h : EnvRel g e ρ σ) :
    EnvRel g e (bExtend b ρ) (fun i=>σ i+1) := h

theorem loopElabEval {g : Nat→Nat} {n z s : S} {ρ : Nat→BValue} {q r u w j k : Nat}
    {a f nv : BValue} {P : BValue→Prop}
    (hn : BEval g n ρ q nv r) (hz : BEval g z (bExtend nv ρ) r a u) (hs : BEval g s (bExtend a (bExtend nv ρ)) u f w)
    (hnum : BNum g k nv) (hi : BIndexed g f 0 k a w P j) :
    ∃ v, BEval g ((λs ((λs ((λs loopTerm) @s s)) @s z)) @s n) ρ q v j ∧ P v := by
  obtain ⟨v,hv,hP⟩ := loopTermEval (ρ:=bExtend f (bExtend a (bExtend nv ρ))) hnum hi
  exact ⟨v,.app (.lam _ _ _) hn (.beta (.app (.lam _ _ _) hz (.beta (.app (.lam _ _ _) hs (.beta hv))))),hP⟩

theorem primElabEval {g : Nat→Nat} {x y : S} {ρ : Nat→BValue} {q r s a : Nat} {u v : BValue}
    (hx : BEval g x ρ q u r) (hy : BEval g y (bExtend u ρ) r v s) (hn : BNum g a u) :
    ∃ w, BEval g ((λs ((λs (decodeTerm @s v[1])) @s y)) @s x) ρ q w s ∧ BNum g (Aperture.Batch.decode a).1 w := by
  obtain ⟨w,hw,hr⟩ := decodeEval (.var 1 (bExtend v (bExtend u ρ)) s) hn
  exact ⟨w,.app (.lam _ _ _) hx (.beta (.app (.lam _ _ _) hy (.beta hw))),hr⟩

open ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream in
theorem streamElaborate {g : Nat→Nat} {t : ParameterFreeReaders.Term}
    {e : List ParameterFreeReaders.Value} {q r : Nat} {v : ParameterFreeReaders.Value}
    (h : Eval recurringOp g t e q v r) :
    ∀ ρ σ, EnvRel g e ρ σ → ∃ w, BEval g (elaborateAt σ t) ρ q w r ∧ BRelated g v w := by
  apply Eval.rec
    (motive_1:=fun t e q v r _ => ∀ ρ σ, EnvRel g e ρ σ → ∃ w, BEval g (elaborateAt σ t) ρ q w r ∧ BRelated g v w)
    (motive_2:=fun f a q v r _ => ∀ u b, BRelated g f u → BRelated g a b →
      ∃ w, BApply g u b q w r ∧ BRelated g v w)
    (motive_3:=fun f i n z q v r _ => ∀ u a, BRelated g f u → BRelated g z a →
      BIndexed g u i n a q (BRelated g v) r)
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
    | num hnum => exact loopElabEval hn ha hf hnum hv
  · intro c t u e a b q r s ht hu it iu ρ σ he
    obtain ⟨x,hx,hxr⟩:=it ρ σ he
    obtain ⟨y,hy,hyr⟩:=iu _ _ (shiftRel x he)
    cases hxr with
    | num hnum =>
      obtain ⟨w,hw,hwr⟩:=primElabEval hx hy hnum
      exact ⟨w,hw,.num (by simpa only [recurringExact] using hwr)⟩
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
#print axioms streamElaborate
end Aperture.Pure.LazyCPS
