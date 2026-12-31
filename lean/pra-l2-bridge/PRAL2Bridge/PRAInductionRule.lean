import PRAL2Bridge.PRATranslatedInduction
import PRAL2Bridge.PRANumericRules
import PRALogic.Derives

/-! Translation of the literal PRA induction rule, including its exact
source eigenvariable freshness and translated context preservation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm scope covers cut extend)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def trContext (ρ : Nat→Term) (Δ : List Fm) : List L2.Form := Δ.map (translate ρ)

theorem plugEquiv (p : Fm) (t : Tm) (ρ : Nat→Term) (a : Term)
    (d : D T Γ (termGraph t ρ a)) :
    D T Γ (translate ρ (p.plug t)) ↔ D T Γ (translate (extend a ρ) p) := by
  apply formulaSubGraph p (extend t Tm.var) ρ (extend a ρ) Γ
  intro i _
  cases i with
  | zero=>exact d
  | succ i=>exact (termVar i ρ (ρ i) Γ).mpr (eqRefl _)

theorem trContextEnv (Δ : List Fm) (ρ ν : Nat→Term) (h : ∀ i<scope Δ,ρ i=ν i) :
    trContext ρ Δ=trContext ν Δ := by
  unfold trContext
  apply List.map_congr_left
  intro p hp
  exact translateEnv p ρ ν (fun i hi=>h i (Nat.lt_of_lt_of_le hi (covers hp)))

theorem inductionRule (Δ : List Fm) (p : Fm) (t : Tm) (k : Nat) (fresh : cut Δ p≤k) (ρ : Nat→Term)
    (base : ∀ ρ,D T (trContext ρ Δ) (translate ρ (p.plug .zero)))
    (step : ∀ ρ,D T (trContext ρ (p.plug (.var k)::Δ)) (translate ρ (p.plug (.succ (.var k))))) :
    D T (trContext ρ Δ) (translate ρ (p.plug t)) := by
  apply withTermValue t ρ _ []
  intro y _ d
  let E:=trContext ρ Δ++[termGraph t ρ (.var y)]
  let used:=(List.ofFn fun i : Fin p.bound=>ρ i.val).flatMap Term.vars++E.flatMap L2.Form.freeNumVars
  let x:=freshVar used
  have xf : x∉used:=freshVar_not_mem used
  have xρ (i : Nat) (hi : i<p.bound) : x∉(ρ i).vars := by
    intro h
    apply xf
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨ρ i,List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩,h⟩)
  have xE : ∀ f∈E,x∉f.freeNumVars := by
    intro f hf h
    exact xf (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,h⟩))
  let ν:=updateEnv ρ k (.var x)
  have ctx : trContext ν Δ=trContext ρ Δ := by
    apply trContextEnv
    intro i hi
    have ne : i≠k:=by unfold cut at fresh; omega
    simp [ν,updateEnv,ne]
  have ee (i : Nat) (hi : i<p.bound) : ν i=ρ i:=by
    have ne : i≠k:=by unfold cut at fresh; omega
    simp [ν,updateEnv,ne]
  have ext : ∀ f∈trContext ρ Δ,f∈E:=fun f h=>List.mem_append_left _ h
  have e0 : D T E (translate (extend .zero ρ) p):=
    (plugEquiv p Tm.zero ρ .zero (termZeroGraph ρ)).mp (weaken (base ρ) ext)
  let P:=translate (extend (.var x) ρ) p
  let S:=translate (extend (.succ (.var x)) ρ) p
  have eP : translate (extend (.var x) ν) p=P := by
    apply translateEnv
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>exact ee i (by omega)
  have eS : translate (extend (.succ (.var x)) ν) p=S := by
    apply translateEnv
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>exact ee i (by omega)
  have eVar : D T (E++[P]) (termGraph (.var k) ν (.var x)) :=
    (termVar k ν (.var x) _).mpr (by simpa [ν,updateEnv] using (eqRefl (T:=T) (Γ:=E++[P]) (.var x)))
  have prem : D T (E++[P]) (translate ν (p.plug (.var k))) :=
    (plugEquiv p (.var k) ν (.var x) eVar).mpr (by rw [eP]; exact hyp (by simp))
  have st : D T (E++[P]) (translate ν (p.plug (.succ (.var k)))) := by
    have raw : D T (trContext ν Δ++[translate ν (p.plug (.var k))])
        (translate ν (p.plug (.succ (.var k)))) :=
      weaken (step ν) (fun f hf=>by
        change f∈translate ν (p.plug (.var k))::trContext ν Δ at hf
        rcases List.mem_cons.mp hf with h|h
        · subst f; simp
        · exact List.mem_append_left _ h)
    have imp := introImp raw
    rw [ctx] at imp
    exact mp (weaken imp (fun f h=>List.mem_append_left _ (ext f h))) prem
  have ss : D T (E++[P]) S := by
    rw [← eS]
    exact (plugEquiv p (.succ (.var k)) ν (.succ (.var x)) (termSuccGraph ν (.var k) (.var x) eVar)).mp st
  have substEq (a : Term) (i : Nat) (hi : i<p.bound) :
      (extend (.var x) ρ i).subst x a=extend a ρ i := by
    cases i with
    | zero=>simp [extend,Term.subst]
    | succ i=>exact term_subst_of_not_mem _ _ _ (xρ i (by omega))
  have b0 : D T E (translate (fun i=>(extend (.var x) ρ i).subst x .zero) p) := by
    rw [translateEnv p _ _ (substEq .zero)]
    exact e0
  have bs : D T (E++[P]) (translate (fun i=>(extend (.var x) ρ i).subst x (.succ (.var x))) p) := by
    rw [translateEnv p _ _ (substEq (.succ (.var x)))]
    exact ss
  have result := translateInduction p (extend (.var x) ρ) x (.var y) xE b0 bs
  rw [translateEnv p _ _ (substEq (.var y))] at result
  exact (plugEquiv p t ρ (.var y) d).mpr result

#print axioms inductionRule
end L2Logic.ACA0.Context
