import L2Logic.PRGraphCoherence
import PRALogic.Syntax

/-! Compile actual free-variable PRA terms to ordinary PA PR graph formulas. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm leSup)
variable {T : L2.Form→Prop}

def termProgram (k : Nat) : Tm → PR k
  | .var i => if h : i<k then .proj ⟨i,h⟩ else .zero
  | .op f v => .comp f (fun i=>termProgram k (v i))

def termGraphAt (k : Nat) (t : Tm) (ρ : Nat→Term) (out : Term) : L2.Form :=
  graph (termProgram k t) (fun i=>ρ i.val) out

def termGraph (t : Tm) (ρ : Nat→Term) (out : Term) : L2.Form :=
  termGraphAt t.bound t ρ out

theorem termGraphWiden (t : Tm) (k l : Nat) (hk : t.bound≤k) (hl : t.bound≤l)
    (ρ : Nat→Term) (out : Term) (Γ : List L2.Form)
    (d : D T Γ (termGraphAt k t ρ out)) : D T Γ (termGraphAt l t ρ out) := by
  induction t generalizing k l out Γ with
  | var i =>
    have h1 : i<k := hk
    have h2 : i<l := hl
    simpa [termGraphAt,termProgram,h1,h2,graph,compile] using d
  | op f v ih =>
    change D T Γ (graph (.comp f (fun i=>termProgram k (v i))) (fun i=>ρ i.val) out) at d
    change D T Γ (graph (.comp f (fun i=>termProgram l (v i))) (fun i=>ρ i.val) out)
    apply withComposition f (fun i=>termProgram k (v i)) (fun i=>ρ i.val) out d _ []
    intro lo zs _ _ ds result
    apply graphCompIntro f (fun i=>termProgram l (v i)) (fun i=>ρ i.val) zs out _ result
    intro i
    have h : (v i).bound ≤ (Tm.op f v).bound := leSup (fun j=>(v j).bound) i
    exact ih i k l (Nat.le_trans h hk) (Nat.le_trans h hl) (zs i) _ (ds i)

theorem termGraphEquiv (t : Tm) (k : Nat) (hk : t.bound≤k)
    (ρ : Nat→Term) (out : Term) (Γ : List L2.Form) :
    D T Γ (termGraphAt k t ρ out) ↔ D T Γ (termGraph t ρ out) :=
  ⟨termGraphWiden t k _ hk (Nat.le_refl _) ρ out Γ,
    termGraphWiden t _ k (Nat.le_refl _) hk ρ out Γ⟩

theorem termFunctional (t : Tm) (ρ : Nat→Term) (a b : Term) (Γ : List L2.Form)
    (d : D T Γ (termGraph t ρ a)) (e : D T Γ (termGraph t ρ b)) :
    D T Γ (.eq a b) := compileFunctional (termProgram t.bound t) Γ _ a b d e

theorem termEqOutput (t : Tm) (ρ : Nat→Term) {a b : Term} {Γ : List L2.Form}
    (e : D T Γ (.eq a b)) (d : D T Γ (termGraph t ρ a)) :
    D T Γ (termGraph t ρ b) := graphEqOutput (termProgram t.bound t) _ e d

theorem withTermValue (t : Tm) (ρ : Nat→Term) (goal : L2.Form) (avoid : List Nat)
    {Γ : List L2.Form}
    (branch : ∀ y, y∉avoid → D T (Γ++[termGraph t ρ (.var y)]) (termGraph t ρ (.var y)) →
      D T (Γ++[termGraph t ρ (.var y)]) goal) : D T Γ goal :=
  withGraphValue (termProgram t.bound t) (fun i=>ρ i.val) goal avoid branch

theorem termVar (i : Nat) (ρ : Nat→Term) (out : Term) (Γ : List L2.Form) :
    D T Γ (termGraph (.var i) ρ out) ↔ D T Γ (.eq (ρ i) out) := by
  simp [termGraph,termGraphAt,termProgram,graph,compile,Tm.bound,ofPA]

theorem termOpIntro {k : Nat} (f : PR k) (v : Fin k→Tm) (ρ : Nat→Term)
    (zs : Fin k→Term) (out : Term) {Γ : List L2.Form}
    (ds : ∀ i,D T Γ (termGraph (v i) ρ (zs i)))
    (result : D T Γ (graph f zs out)) : D T Γ (termGraph (.op f v) ρ out) := by
  let n:=(Tm.op f v).bound
  change D T Γ (graph (.comp f (fun i=>termProgram n (v i))) (fun i=>ρ i.val) out)
  apply graphCompIntro f (fun i=>termProgram n (v i)) (fun i=>ρ i.val) zs out _ result
  intro i
  exact (termGraphEquiv (v i) n (leSup (fun j=>(v j).bound) i) ρ (zs i) Γ).mpr (ds i)

theorem withTermOp {k : Nat} (f : PR k) (v : Fin k→Tm) (ρ : Nat→Term)
    (out : Term) {Γ : List L2.Form} (d : D T Γ (termGraph (.op f v) ρ out))
    (goal : L2.Form) (avoid : List Nat)
    (branch : ∀ (Δ : List L2.Form) (zs : Fin k→Term),
      (∀ p∈Γ,p∈Δ) → (∀ i,D T Δ (termGraph (v i) ρ (zs i))) →
      D T Δ (graph f zs out) → D T Δ goal) : D T Γ goal := by
  let n:=(Tm.op f v).bound
  change D T Γ (graph (.comp f (fun i=>termProgram n (v i))) (fun i=>ρ i.val) out) at d
  apply withComposition f (fun i=>termProgram n (v i)) (fun i=>ρ i.val) out d goal avoid
  intro lo zs _ _ ds result
  apply branch _ zs (fun p h=>List.mem_append_left _ h) _ result
  intro i
  exact (termGraphEquiv (v i) n (leSup (fun j=>(v j).bound) i) ρ (zs i) _).mp (ds i)

theorem termSubGraph (t : Tm) (σ : Nat→Tm) (ρ ν : Nat→Term) (out : Term)
    (Γ : List L2.Form) (vals : ∀ i<t.bound,D T Γ (termGraph (σ i) ρ (ν i))) :
    D T Γ (termGraph (t.sub σ) ρ out) ↔ D T Γ (termGraph t ν out) := by
  induction t generalizing Γ out with
  | var i =>
    have val := vals i (Nat.lt_succ_self i)
    change D T Γ (termGraph (σ i) ρ out) ↔ D T Γ (termGraph (.var i) ν out)
    rw [termVar]
    exact ⟨fun d=>termFunctional (σ i) ρ (ν i) out Γ val d,
      fun e=>termEqOutput (σ i) ρ e val⟩
  | op f v ih =>
    change D T Γ (termGraph (.op f (fun j=>(v j).sub σ)) ρ out) ↔
      D T Γ (termGraph (.op f v) ν out)
    constructor
    · intro d
      apply withTermOp f (fun j=>(v j).sub σ) ρ out d _ []
      intro Δ zs ext ds res
      apply termOpIntro f v ν zs out _ res
      intro j
      exact (ih j (zs j) Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h
        (leSup (fun z=>(v z).bound) j))) ext)).mp (ds j)
    · intro d
      apply withTermOp f v ν out d _ []
      intro Δ zs ext ds res
      apply termOpIntro f (fun j=>(v j).sub σ) ρ zs out _ res
      intro j
      exact (ih j (zs j) Δ (fun i h=>weaken (vals i (Nat.lt_of_lt_of_le h
        (leSup (fun z=>(v z).bound) j))) ext)).mpr (ds j)

#print axioms termSubGraph
#print axioms withTermOp
#print axioms termOpIntro
#print axioms termGraphEquiv
#print axioms termFunctional
end L2Logic.ACA0.Context
