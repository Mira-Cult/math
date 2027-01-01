import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalFiniteSearch
/-! A decidable formula admits both an elementary witness on success
and an elementary refuter on failure, uniformly against every
candidate witness value. Decidability alone is not assumed to give
either typed program: all three pieces are explicit syntax. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

/-- Independent ordinary truth over numerical and type-one valuations. -/
def truth (e : DEnvS) : Form→Prop
  | .eq t u=>t.eval e.num=u.eval e.num
  | .lt t u=>t.eval e.num<u.eval e.num
  | .mem t X=>e.set X (t.eval e.num)=0
  | .imp p q=>truth e p→truth e q
  | .neg p=>¬truth e p
  | .all0 x p=>∀ n,truth (e.withNum x n) p
  | .all1 X p=>∀ g,truth (e.withSet X g) p

structure Decision (Γ : List Ty) (p : Form) where
  test : Term Γ .nat
  witness : Pack Γ (shape p).witness
  reject : Pack Γ ((shape p).counter.map (arrows (shape p).witness))

def Decision.refute {Γ p} (d : Decision Γ p) (w : Values (shape p).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) : Values (shape p).counter :=
  Values.call (shape p).witness (shape p).counter (d.reject.den f ρ) w

structure Decision.Valid {Γ p} (d : Decision Γ p) (e : Env Γ) : Prop where
  exact : ∀ f ρ,(d.test.den f ρ=0)↔truth (e.den f ρ) p
  good : ∀ f ρ c,d.test.den f ρ=0→holds (e.den f ρ) p (d.witness.den f ρ) c
  bad : ∀ f ρ w,d.test.den f ρ≠0→¬holds (e.den f ρ) p w (d.refute w f ρ)

def Decision.rename {Γ Δ p} (d : Decision Γ p) (r : Ren Γ Δ) : Decision Δ p :=
  ⟨d.test.rename r,d.witness.rename r,d.reject.rename r⟩
def Decision.subst {Γ Δ p} (d : Decision Γ p) (s : Sub Γ Δ) : Decision Δ p :=
  ⟨d.test.subst s,d.witness.subst s,d.reject.subst s⟩

theorem Decision.rename_valid {Γ Δ p} (d : Decision Γ p) (e : Env Γ) (h : d.Valid e) (r : Ren Γ Δ) :
    (d.rename r).Valid (e.rename r) := by
  constructor
  · intro f δ
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have v : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    change (d.test.rename r).den f δ=0 ↔ truth ((e.rename r).den f δ) p
    rw [Term.rename_den r d.test f ρ δ v,Env.rename_den e r f ρ δ v]
    exact h.exact f ρ
  · intro f δ c htest
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have v : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    change (d.test.rename r).den f δ=0 at htest
    rw [Term.rename_den r d.test f ρ δ v] at htest
    change holds ((e.rename r).den f δ) p ((d.witness.rename r).den f δ) c
    rw [Env.rename_den e r f ρ δ v,Pack.rename_den r d.witness f ρ δ v]
    exact h.good f ρ c htest
  · intro f δ w htest
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have v : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    change (d.test.rename r).den f δ≠0 at htest
    rw [Term.rename_den r d.test f ρ δ v] at htest
    change ¬holds ((e.rename r).den f δ) p w
      (Values.call (shape p).witness (shape p).counter ((d.reject.rename r).den f δ) w)
    rw [Env.rename_den e r f ρ δ v,Pack.rename_den r d.reject f ρ δ v]
    exact h.bad f ρ w htest

def atomicCode {Γ} (e : Env Γ) (p : Form) : Decision Γ p :=
  ⟨matrix e p (Pack.defaults Γ _) (Pack.defaults Γ _),Pack.defaults Γ _,Pack.defaults Γ _⟩

theorem atomicCode_valid {Γ} (e : Env Γ) (p : Form) (h : Ground.Negative.Atomic p) :
    (atomicCode e p).Valid e := by
  cases h <;> constructor
  all_goals intros
  all_goals simp_all [atomicCode,matrix,holds,truth,
    bin_den,eqTestExact,ltTestExact,term_den,Term.den,Env.den]

def Decision.neg {Γ p} (d : Decision Γ p) : Decision Γ (.neg p) :=
  ⟨unary negTest d.test,d.reject,
    Pack.abstract (shape (.neg p)).witness Γ
      (d.witness.rename (liftRen (shape (.neg p)).witness Γ))⟩

theorem Decision.neg_valid {Γ p} (d : Decision Γ p) (e : Env Γ) (h : d.Valid e) :
    d.neg.Valid e := by
  constructor
  · intro f ρ
    change (unary negTest d.test).den f ρ=0↔¬truth (e.den f ρ) p
    rw [unary_den,negTestExact]
    exact not_congr (h.exact f ρ)
  · intro f ρ c ht
    change (unary negTest d.test).den f ρ=0 at ht
    rw [unary_den,negTestExact] at ht
    change ¬holds (e.den f ρ) p c (d.refute c f ρ)
    exact h.bad f ρ c ht
  · intro f ρ w ht
    change (unary negTest d.test).den f ρ≠0 at ht
    rw [unary_den,ne_eq,negTestExact] at ht
    have test := Classical.byContradiction ht
    let W:=(shape (.neg p)).witness
    let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
    have eq : Values.call W (shape p).witness
      ((Pack.abstract W Γ (d.witness.rename r)).den f ρ) w=d.witness.den f ρ := by
      rw [Pack.abstract_den,Pack.rename_den r d.witness f ρ (bindEnv W ρ w) (fun {_} i=>liftRen_den W Γ ρ w i)]
    intro k
    change ¬holds (e.den f ρ) p
      (Values.call W (shape p).witness ((Pack.abstract W Γ (d.witness.rename r)).den f ρ) w)
      (Values.call (shape p).witness (shape p).counter w
        (Values.call W (shape p).witness ((Pack.abstract W Γ (d.witness.rename r)).den f ρ) w)) at k
    rw [eq] at k
    exact k (h.good f ρ _ test)

#print axioms Decision.rename_valid
#print axioms atomicCode_valid
#print axioms Decision.neg_valid
end Ground.Elementary.Functional
