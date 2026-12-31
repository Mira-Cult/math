import PRAL2Bridge.PRATermGraph

/-! Relational translation of actual quantifier-free PRA formulas into the
ordinary L2 Hilbert language. All fresh witnesses range over PA numbers. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm leSup)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def termNames (t : Tm) (ρ : Nat→Term) : List Nat :=
  (List.ofFn fun i : Fin t.bound=>ρ i.val).flatMap Term.vars

theorem termNames_fresh (t : Tm) (ρ : Nat→Term) (x : Nat) (hx : x∉termNames t ρ)
    (i : Fin t.bound) : x∉(ρ i.val).vars := by
  intro h
  apply hx
  exact List.mem_flatMap.mpr ⟨ρ i.val,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

def eqWitness (t u : Tm) (ρ : Nat→Term) : Nat :=
  freshVar (termNames t ρ++termNames u ρ)

def eqBody (t u : Tm) (ρ : Nat→Term) (y : Nat) : L2.Form :=
  .and (termGraph t ρ (.var y)) (termGraph u ρ (.var y))

def translate (ρ : Nat→Term) : Fm→L2.Form
  | .bot => .bot
  | .eq t u => .ex0 (eqWitness t u ρ) (eqBody t u ρ (eqWitness t u ρ))
  | .imp p q => .imp (translate ρ p) (translate ρ q)

theorem eqWitness_fresh (t u : Tm) (ρ : Nat→Term) :
    eqWitness t u ρ∉termNames t ρ ∧ eqWitness t u ρ∉termNames u ρ := by
  have h:=freshVar_not_mem (termNames t ρ++termNames u ρ)
  exact ⟨fun e=>h (List.mem_append_left _ e),fun e=>h (List.mem_append_right _ e)⟩

theorem termWitnessSubst (t : Tm) (ρ : Nat→Term) (x y : Nat) (hx : x∉termNames t ρ)
    (safe : SafeSubst0 x (.var y) (termGraph t ρ (.var x))) :
    D T Γ ((termGraph t ρ (.var x)).subst0 x (.var y)) ↔ D T Γ (termGraph t ρ (.var y)) := by
  let p:=termProgram t.bound t
  let ts : Fin t.bound→Term:=fun i=>ρ i.val
  have h : (fun i=>(ts i).subst x (.var y))=ts := by
    funext i
    exact term_subst_of_not_mem _ _ _ (termNames_fresh t ρ x hx i)
  have d:=graphSubstDerives (T:=T) (Γ:=Γ) p ts (.var x) x (.var y) safe
  rw [h] at d
  simpa only [Term.subst,ite_true,termGraph,termGraphAt,p,ts] using d

theorem eqBodySubst (t u : Tm) (ρ : Nat→Term) (x y : Nat)
    (ht : x∉termNames t ρ) (hu : x∉termNames u ρ)
    (hy : y∉boundNums (eqBody t u ρ x)) :
    D T Γ ((eqBody t u ρ x).subst0 x (.var y)) ↔ D T Γ (eqBody t u ρ y) := by
  have safe:=safeVarOfNoBind x y (eqBody t u ρ x) hy
  simp only [eqBody,L2.Form.and,SafeSubst0] at safe
  have l:=termWitnessSubst (T:=T) (Γ:=Γ) t ρ x y ht safe.1
  have r:=termWitnessSubst (T:=T) (Γ:=Γ) u ρ x y hu safe.2
  let H:=under T Γ
  constructor
  · intro d; exact H.and_intro (l.mp (H.mp (H.and_left _ _) d)) (r.mp (H.mp (H.and_right _ _) d))
  · intro d; exact H.and_intro (l.mpr (H.mp (H.and_left _ _) d)) (r.mpr (H.mp (H.and_right _ _) d))

theorem withEqValue (t u : Tm) (ρ : Nat→Term) (d : D T Γ (translate ρ (.eq t u)))
    (goal : L2.Form)
    (branch : ∀ Δ y,(∀ p∈Γ,p∈Δ)→D T Δ (termGraph t ρ (.var y))→
      D T Δ (termGraph u ρ (.var y))→D T Δ goal) : D T Γ goal := by
  let x:=eqWitness t u ρ
  change D T Γ (.ex0 x (eqBody t u ρ x)) at d
  apply withExistsFreshShadow d []
  intro y _ _ _ hy
  let Δ:=Γ++[(eqBody t u ρ x).subst0 x (.var y)]
  have both : D T Δ (eqBody t u ρ y) :=
    (eqBodySubst t u ρ x y (eqWitness_fresh t u ρ).1 (eqWitness_fresh t u ρ).2 hy).mp (hyp (by simp [Δ]))
  let H:=under T Δ
  exact branch Δ y (fun p h=>List.mem_append_left _ h)
    (H.mp (H.and_left _ _) both) (H.mp (H.and_right _ _) both)

theorem eqElim (t u : Tm) (ρ : Nat→Term) (a b : Term)
    (d : D T Γ (translate ρ (.eq t u))) (ta : D T Γ (termGraph t ρ a))
    (ub : D T Γ (termGraph u ρ b)) : D T Γ (.eq a b) := by
  apply withEqValue t u ρ d _
  intro Δ y ext tval uval
  exact eqTrans (termFunctional t ρ a (.var y) Δ (weaken ta ext) tval)
    (termFunctional u ρ (.var y) b Δ uval (weaken ub ext))

theorem eqIntro (t u : Tm) (ρ : Nat→Term) (a b : Term)
    (ta : D T Γ (termGraph t ρ a)) (ub : D T Γ (termGraph u ρ b))
    (ab : D T Γ (.eq a b)) : D T Γ (translate ρ (.eq t u)) := by
  let x:=eqWitness t u ρ
  let P:=eqBody t u ρ x
  change D T Γ (.ex0 x P)
  apply withTermValue t ρ (.ex0 x P) (boundNums P)
  intro y hy tval
  let Δ:=Γ++[termGraph t ρ (.var y)]
  have ext : ∀ p∈Γ,p∈Δ:=fun p h=>List.mem_append_left _ h
  have ay := termFunctional t ρ a (.var y) Δ (weaken ta ext) tval
  have by' := eqTrans (eqSymm (weaken ab ext)) ay
  have uval := termEqOutput u ρ by' (weaken ub ext)
  have both : D T Δ (eqBody t u ρ y):=(under T Δ).and_intro tval uval
  exact ex0Intro (safeVarOfNoBind x y P hy)
    ((eqBodySubst t u ρ x y (eqWitness_fresh t u ρ).1 (eqWitness_fresh t u ρ).2 hy).mpr both)

theorem formulaSubGraph (p : Fm) (σ : Nat→Tm) (ρ ν : Nat→Term)
    (Γ : List L2.Form) (vals : ∀ i<p.bound,D T Γ (termGraph (σ i) ρ (ν i))) :
    D T Γ (translate ρ (p.sub σ)) ↔ D T Γ (translate ν p) := by
  induction p generalizing Γ with
  | bot => rfl
  | eq t u =>
    change D T Γ (translate ρ (.eq (t.sub σ) (u.sub σ))) ↔ D T Γ (translate ν (.eq t u))
    have tv {Δ} (ext : ∀ f∈Γ,f∈Δ) (y : Nat) :=
      termSubGraph t σ ρ ν (.var y) Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))) ext)
    have uv {Δ} (ext : ∀ f∈Γ,f∈Δ) (y : Nat) :=
      termSubGraph u σ ρ ν (.var y) Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))) ext)
    constructor
    · intro d
      apply withEqValue (t.sub σ) (u.sub σ) ρ d _
      intro Δ y ext a b
      exact eqIntro t u ν (.var y) (.var y) ((tv ext y).mp a) ((uv ext y).mp b) (eqRefl _)
    · intro d
      apply withEqValue t u ν d _
      intro Δ y ext a b
      exact eqIntro (t.sub σ) (u.sub σ) ρ (.var y) (.var y) ((tv ext y).mpr a) ((uv ext y).mpr b) (eqRefl _)
  | imp p q ih jh =>
    change D T Γ (.imp (translate ρ (p.sub σ)) (translate ρ (q.sub σ))) ↔
      D T Γ (.imp (translate ν p) (translate ν q))
    constructor
    · intro d
      apply introImp
      let Δ:=Γ++[translate ν p]
      have ext : ∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a := (ih Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))) ext)).mpr
        (hyp (by simp [Δ]))
      exact (jh Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))) ext)).mp
        (mp (weaken d ext) a)
    · intro d
      apply introImp
      let Δ:=Γ++[translate ρ (p.sub σ)]
      have ext : ∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
      have a := (ih Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))) ext)).mp
        (hyp (by simp [Δ]))
      exact (jh Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))) ext)).mpr
        (mp (weaken d ext) a)

#print axioms formulaSubGraph
#print axioms eqElim
#print axioms eqIntro
#print axioms eqBodySubst
end L2Logic.ACA0.Context
