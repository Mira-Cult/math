import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalWeakening
/-! Capture-avoiding substitution of an actual finite-type term for
a bound variable, with exact semantic substitution. Quantifier rules
use this operation rather than rerunning a proof on semantic values. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary
abbrev Sub (Γ Δ : List Ty) := ∀ {A}, Var Γ A→Term Δ A

def Sub.under {Γ Δ : List Ty} {A : Ty} (s : Sub Γ Δ) : Sub (A::Γ) (A::Δ) :=
  fun {_} i=>match i with
  | .here=>.var .here
  | .there j=>(s j).rename (fun {_} k=>.there k)

def Term.subst {Γ Δ : List Ty} {A : Ty} (s : Sub Γ Δ) (t : Term Γ A) : Term Δ A :=
  match t with
  | .var i=>s i
  | .zero=>.zero
  | .succ=>.succ
  | .ask=>.ask
  | .prim p ts=>.prim p (fun i=>(ts i).subst s)
  | .lam t=>.lam (t.subst s.under)
  | .app t u=>.app (t.subst s) (u.subst s)
  | .recN n z k=>.recN (n.subst s) (z.subst s) (k.subst s)

def Pack.subst {Γ Δ xs : List Ty} (s : Sub Γ Δ) : Pack Γ xs→Pack Δ xs
  | .nil=>.nil
  | .cons t ts=>.cons (t.subst s) (subst s ts)

def Sub.single {Γ : List Ty} {A : Ty} (t : Term Γ A) : Sub (A::Γ) Γ :=
  fun {_} i=>match i with
  | .here=>t
  | .there j=>.var j

theorem Term.subst_den {Γ Δ : List Ty} {A : Ty} (s : Sub Γ Δ) (t : Term Γ A)
    (f : Nat→Nat) (e : DEnv Γ) (d : DEnv Δ)
    (h : ∀ {B} (i : Var Γ B),(s i).den f d=e i) :
    (t.subst s).den f d=t.den f e := by
  induction t generalizing Δ with
  | var i=>exact h i
  | zero=>rfl
  | succ=>rfl
  | ask=>rfl
  | prim p ts ih=>
    simp only [subst,den]
    congr 1
    funext i
    exact ih i s e d h
  | lam b ih=>
    funext v
    apply ih s.under (extendD e v) (extendD d v)
    intro B i
    cases i with
    | here=>rfl
    | there j=>
      change ((s j).rename (fun {_} k=>.there k)).den f (extendD d v)=e j
      exact (rename_den _ (s j) f d (extendD d v) (fun {_} _=>rfl)).trans (h j)
  | app a b ih jh=>simp [subst,den,ih s e d h,jh s e d h]
  | recN n z k ih jh kh=>simp [subst,den,ih s e d h,jh s e d h,kh s e d h]

theorem Pack.subst_den {Γ Δ xs : List Ty} (s : Sub Γ Δ) (t : Pack Γ xs)
    (f : Nat→Nat) (e : DEnv Γ) (d : DEnv Δ)
    (h : ∀ {B} (i : Var Γ B),(s i).den f d=e i) :
    (t.subst s).den f d=t.den f e := by
  induction t <;> simp_all [subst,den,Term.subst_den]

theorem Sub.single_den {Γ : List Ty} {A : Ty} (t : Term Γ A) (f : Nat→Nat) (e : DEnv Γ)
    {B : Ty} (i : Var (A::Γ) B) : ((Sub.single t) i).den f e=extendD e (t.den f e) i := by
  cases i <;> rfl

namespace Functional

def SequentCode.subst {Γ Δ ps p} (d : SequentCode Γ ps p) (s : Sub Γ Δ) : SequentCode Δ ps p :=
  ⟨d.out.subst s,d.request.subst s⟩

def Env.subst {Γ Δ : List Ty} (e : Env Γ) (s : Sub Γ Δ) : Env Δ :=
  ⟨fun n=>(e.num n).subst s,fun X=>(e.set X).subst s⟩

theorem Env.subst_den {Γ Δ : List Ty} (e : Env Γ) (s : Sub Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i) :
    (e.subst s).den f δ=e.den f ρ := by
  unfold Env.subst Env.den
  congr 1
  · funext i
    exact Term.subst_den s (e.num i) f ρ δ h
  · funext i
    exact Term.subst_den s (e.set i) f ρ δ h

theorem SequentCode.outSubst {Γ Δ ps p} (d : SequentCode Γ ps p) (s : Sub Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i) (x : Values (contextWitness ps)) :
    (d.subst s).outValue f δ x=d.outValue f ρ x := by
  unfold outValue subst
  rw [Pack.subst_den s d.out f ρ δ h]

theorem SequentCode.requestSubst {Γ Δ ps p} (d : SequentCode Γ ps p) (s : Sub Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i) (x : Values (contextWitness ps))
    (y : Values (shape p).counter) :
    (d.subst s).requestValue f δ x y=d.requestValue f ρ x y := by
  unfold requestValue subst
  rw [Pack.subst_den s d.request f ρ δ h]

theorem SequentCode.validSubst {Γ Δ ps p} (d : SequentCode Γ ps p) (e : Env Γ)
    (v : d.Valid e) (s : Sub Γ Δ) : (d.subst s).Valid (e.subst s) := by
  intro f δ x y h
  let ρ : DEnv Γ := fun {_} i=>(s i).den f δ
  have eq : ∀ {A} (i : Var Γ A),(s i).den f δ=ρ i:=fun _=>rfl
  rw [Env.subst_den e s f ρ δ eq,d.requestSubst s f ρ δ eq] at h
  rw [Env.subst_den e s f ρ δ eq,d.outSubst s f ρ δ eq]
  exact v f ρ x y h

#print axioms Term.subst_den
#print axioms SequentCode.validSubst
end Functional
end Ground.Elementary
