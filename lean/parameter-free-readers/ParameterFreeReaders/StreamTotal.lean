import ParameterFreeReaders.StreamSemantics
import ParameterFreeReaders.Semantics

namespace ParameterFreeReaders.Stream
set_option autoImplicit false

/-- A computation realizes a candidate when its actual big-step
stream execution returns a member, at every starting reply index. -/
def Realizes (op : Op) (g : Nat → Nat) (C : Candidate) (t : Term) (e : List Value) : Prop :=
  ∀ q, ∃ v r, Eval op g t e q v r ∧ C v

def resultAt (op : Op) (g : Nat → Nat) : Ty → Assignment → Candidate
  | .nat, _ => numerals
  | .var i, ρ => ρ i
  | .arr a b, ρ => fun v => ∃ t e, v = .lam t e ∧
      ∀ x, resultAt op g a ρ x → Realizes op g (resultAt op g b ρ) t (x::e)
  | .all b, ρ => fun v => ∃ t e, v = .poly t e ∧
      ∀ C, Realizes op g (resultAt op g b (extend C ρ)) t e

theorem resultRename (op : Op) (g : Nat→Nat) (a : Ty) (r : Nat→Nat) (ρ : Assignment) :
    resultAt op g (a.rename r) ρ = resultAt op g a (fun i=>ρ (r i)) := by
  induction a generalizing r ρ with
  | nat | var => rfl
  | arr a b ia ib => simp only [Ty.rename,resultAt,ia,ib]
  | all b ih =>
    simp only [Ty.rename,resultAt,ih,extend_rename]

theorem resultLiftSub (op : Op) (g : Nat→Nat) (C : Candidate) (ρ : Assignment) (s : Nat→Ty) :
    (fun i=>resultAt op g (Ty.liftSub s i) (extend C ρ)) =
      extend C (fun i=>resultAt op g (s i) ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ n => simp only [Ty.liftSub,resultRename,extend]

theorem resultSubst (op : Op) (g : Nat→Nat) (a : Ty) (s : Nat→Ty) (ρ : Assignment) :
    resultAt op g (a.subst s) ρ = resultAt op g a (fun i=>resultAt op g (s i) ρ) := by
  induction a generalizing s ρ with
  | nat | var => rfl
  | arr a b ia ib => simp only [Ty.subst,resultAt,ia,ib]
  | all b ih => simp only [Ty.subst,resultAt,ih,resultLiftSub]

theorem resultInstantiate (op : Op) (g : Nat→Nat) (a b : Ty) (ρ : Assignment) :
    resultAt op g (b.instantiate a) ρ = resultAt op g b (extend (resultAt op g a ρ) ρ) := by
  unfold Ty.instantiate
  rw [resultSubst]
  congr 1
  funext i
  cases i <;> rfl

def EnvRealizes (op : Op) (g : Nat→Nat) (ρ : Assignment) (Γ : List Ty) (e : List Value) : Prop :=
  ∀ (i : Nat) (a : Ty), Γ[i]? = some a → ∃ v, e[i]?=some v ∧ resultAt op g a ρ v

theorem envRealizesCons {op g ρ Γ e a v} (h : EnvRealizes op g ρ Γ e)
    (hv : resultAt op g a ρ v) : EnvRealizes op g ρ (a::Γ) (v::e) := by
  intro i b hb
  cases i with
  | zero => simp at hb; subst b; exact ⟨v,rfl,hv⟩
  | succ i => exact h i b hb

theorem envRealizesLift {op g ρ Γ e} (h : EnvRealizes op g ρ Γ e) (C : Candidate) :
    EnvRealizes op g (extend C ρ) (Γ.map (Ty.rename Nat.succ)) e := by
  intro i a ha
  rw [List.getElem?_map] at ha
  cases hG : Γ[i]? with
  | none => simp [hG] at ha
  | some b =>
    simp [hG] at ha
    subst a
    obtain ⟨v,hv,hval⟩:=h i b hG
    refine ⟨v,hv,?_⟩
    rw [resultRename]
    exact hval

theorem realizedApply {op g ρ a b f x q}
    (hf : resultAt op g (.arr a b) ρ f) (hx : resultAt op g a ρ x) :
    ∃ v r, Apply op g f x q v r ∧ resultAt op g b ρ v := by
  obtain ⟨t,e,rfl,h⟩:=hf
  obtain ⟨v,r,he,hv⟩:=h x hx q
  exact ⟨v,r,.beta he,hv⟩

theorem realizedIterate {op g ρ a f}
    (hf : resultAt op g (.arr .nat (.arr a a)) ρ f)
    (i n : Nat) (z : Value) (q : Nat) (hz : resultAt op g a ρ z) :
    ∃ v r, Iterate op g f i n z q v r ∧ resultAt op g a ρ v := by
  induction n generalizing i z q with
  | zero => exact ⟨z,q,.zero,hz⟩
  | succ n ih =>
    obtain ⟨a',r,ha,hva⟩:=realizedApply (q:=q) hf (show numerals (.num i) from ⟨i,rfl⟩)
    obtain ⟨b,s,hb,hvb⟩:=realizedApply (q:=r) hva hz
    obtain ⟨v,w,hv,hvv⟩:=ih (i+1) b s hvb
    exact ⟨v,w,.succ ha hb hv,hvv⟩

theorem fundamentalEval {Γ t a} (h : Typed Γ t a) (op : Op) (g : Nat→Nat)
    (ρ : Assignment) (e : List Value) (he : EnvRealizes op g ρ Γ e) :
    Realizes op g (resultAt op g a ρ) t e := by
  induction h generalizing ρ e with
  | var lookup pf =>
    obtain ⟨v,hv,hval⟩:=he _ _ lookup
    intro q
    exact ⟨v,q,.var hv,hval⟩
  | num => intro q; exact ⟨_,q,.num,⟨_,rfl⟩⟩
  | lam pf ht ih =>
    intro q
    exact ⟨_,q,.lam,⟨_,_,rfl,fun v hv=>ih ρ (v::e) (envRealizesCons he hv)⟩⟩
  | app hf hx ihf ihx =>
    intro q
    obtain ⟨f,r,hf,hvf⟩:=ihf ρ e he q
    obtain ⟨x,s,hx,hvx⟩:=ihx ρ e he r
    obtain ⟨v,z,ha,hv⟩:=realizedApply (q:=s) hvf hvx
    exact ⟨v,z,.app hf hx ha,hv⟩
  | gen closed ht ih =>
    intro q
    exact ⟨_,q,.gen,⟨_,_,rfl,fun C=>ih (extend C ρ) e (envRealizesLift he C)⟩⟩
  | spec pf pfi ht ih =>
    rw [resultInstantiate]
    intro q
    obtain ⟨w,r,hw,t',e',rfl,hv⟩:=ih ρ e he q
    obtain ⟨v,z,hb,hvb⟩:=hv _ r
    exact ⟨v,z,.spec hw hb,hvb⟩
  | draw => intro q; exact ⟨_,q+1,.draw,⟨_,rfl⟩⟩
  | recur hn hz hs ihn ihz ihs =>
    intro q
    obtain ⟨_,r,hn,n,rfl⟩:=ihn ρ e he q
    obtain ⟨z,u,hz,hvz⟩:=ihz ρ e he r
    obtain ⟨f,w,hf,hvf⟩:=ihs ρ e he u
    obtain ⟨v,j,hi,hv⟩:=realizedIterate hvf 0 n z w hvz
    exact ⟨v,j,.recur hn hz hf hi,hv⟩
  | prim ht hu iht ihu =>
    intro q
    obtain ⟨_,r,ht,a,rfl⟩:=iht ρ e he q
    obtain ⟨_,s,hu,b,rfl⟩:=ihu ρ e he r
    exact ⟨_,s,.prim ht hu,⟨_,rfl⟩⟩

/-- Actual big-step evaluation totality of every admitted closed reader,
without a supplied terminating run or semantic dispatcher condition. -/
theorem typedEvalTotal {t a} (h : Typed [] t a) (op : Op) (g : Nat→Nat) (q : Nat) :
    ∃ v r, Eval op g t [] q v r := by
  have he : EnvRealizes op g (fun _=>numerals) [] [] := by
    intro i b hb
    simp at hb
  obtain ⟨v,r,hev,_⟩:=fundamentalEval h op g _ _ he q
  exact ⟨v,r,hev⟩
#print axioms typedEvalTotal
end ParameterFreeReaders.Stream
