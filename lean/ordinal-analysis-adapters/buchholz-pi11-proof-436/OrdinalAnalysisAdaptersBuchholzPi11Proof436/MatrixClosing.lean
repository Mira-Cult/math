import OrdinalAnalysisAdaptersBuchholzPi11Proof436.WitnessClosing
import OrdinalAnalysisAdaptersBuchholzPRA436.TraceReady
import PRAL2Bridge.PRALiteralTransfer

/-! Uniform literal transfer of the actual finite-ID arithmetic matrices,
including their selected numerical witnesses. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.PRA.Object (Tm Fm)
open ParameterFreeReaders.ObjectID.PRAModel
variable {T : F→Prop} {Γ : List F}

def shiftedEnv (n : Nat) (e : E) (i : Nat) : NTerm :=
  if i<n then .zero else atArg (.var (i-n)) e

theorem witnessValueAt (ρ : Nat→NTerm) (ws : List Tm) (ys : E)
    (hv : termValues (T:=T) ρ Γ ws ys) (i : Nat) (hi : i<ws.length) :
    D T Γ (termGraph (ws[i]?.getD (.var i)) ρ (ys[i]?.getD .zero)) := by
  induction ws generalizing ys i with
  | nil=>simp at hi
  | cons w ws ih=>
    cases ys with
    | nil=>exact False.elim hv
    | cons y ys=>
      cases i with
      | zero=>exact hv.1
      | succ i=>
        have h':i<ws.length:=by simpa using hi
        have d:=ih ys hv.2 i h'
        simpa only [List.getElem?_cons_succ,List.getElem?_eq_getElem h',Option.getD_some] using d

theorem witnessEnvironment (ws : List Tm) (ys e : E)
    (hv : termValues (T:=T) (shiftedEnv ws.length e) Γ ws ys) :
    ∀ i,D T Γ (termGraph (matrixEnv ws i) (shiftedEnv ws.length e) (atArg (.var i) (ys++e))) := by
  have len:=termValuesLength (T:=T) _ Γ ws ys hv
  intro i
  by_cases hi:i<ws.length
  · have hy:i<ys.length:=by omega
    simpa only [matrixEnv,atArg,List.getElem?_append_left hy] using witnessValueAt _ ws ys hv i hi
  · have hy:ys.length≤i:=by omega
    rw [matrixEnv,List.getElem?_eq_none (by omega),Option.getD_none]
    apply (termVar _ _ _ _).mpr
    simp only [shiftedEnv,ite_eq_right hi]; simp only [atArg,List.getElem?_append_right hy,len]; exact eqRefl _

/-- A matrix-level literal bridge may be used under any context and any
environment of proven numerical values, including existential witnesses. -/
def MatrixBridge (p : Formula) : Prop :=
  ∀ (T : F→Prop) (Γ : List F) (e : E) (ρ : Nat→NTerm) (σ : Nat→Tm) (P : F),
    good e → Tr actualAtoms e p P →
    (∀ i,D T Γ (termGraph (σ i) ρ (atArg (.var i) e))) →
    (D T Γ (L2Logic.ACA0.Context.translate ρ (matrixFm σ p)) ↔ D T Γ P)

theorem matrixBotBridge : MatrixBridge .bot := by
  intro T Γ e ρ σ P ge h vals
  cases h
  rfl

theorem matrixImpBridge {p q : Formula} (hp : MatrixBridge p) (hq : MatrixBridge q) :
    MatrixBridge (.imp p q) := by
  intro T Γ e ρ σ P ge h vals
  cases h with
  | imp ha hb =>
    rename_i A B
    change D T Γ (.imp (L2Logic.ACA0.Context.translate ρ (matrixFm σ p)) (L2Logic.ACA0.Context.translate ρ (matrixFm σ q))) ↔ D T Γ (.imp A B)
    constructor
    · intro d
      apply introImp
      let Δ:=Γ++[A]
      have ext : ∀ v∈Γ,v∈Δ:=fun v h=>List.mem_append_left _ h
      have hs:=fun i=>weaken (vals i) ext
      have a: D T Δ A := hyp (by simp [Δ])
      exact (hq T Δ e ρ σ B ge hb hs).mp
        (mp (weaken d ext) ((hp T Δ e ρ σ A ge ha hs).mpr a))
    · intro d
      apply introImp
      let Δ:=Γ++[L2Logic.ACA0.Context.translate ρ (matrixFm σ p)]
      have ext : ∀ v∈Γ,v∈Δ:=fun v h=>List.mem_append_left _ h
      have hs:=fun i=>weaken (vals i) ext
      have a:D T Δ (L2Logic.ACA0.Context.translate ρ (matrixFm σ p)):=hyp (by simp [Δ])
      exact (hq T Δ e ρ σ B ge hb hs).mpr
        (mp (weaken d ext) ((hp T Δ e ρ σ A ge ha hs).mp a))

theorem matrixClosed (n : Nat) (ws : List Tm) (p : Formula)
    (h : MatrixBridge p)
    (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (matrixFm (matrixEnv ws) p))
    {e P} (ge : good e) (hP : Tr actualAtoms e (allClose n (existsClose ws.length p)) P) :
    L2Logic.ACA0.Derives T P := by
  apply allCloseDerives T n _ _ ge hP
  intro e ge Q hQ
  apply show D T [] Q from ?_
  apply withTermValues (shiftedEnv ws.length e) ws Q (names e)
  intro Δ ys ext gy hv
  have len:=termValuesLength (T:=T) _ Δ ws ys hv
  rw [len] at hQ
  apply existsCloseIntro ys gy ge hQ
  intro R hR
  have gy' : good (ys++e):=by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact gy t ht
    · exact ge t ht
  apply (h T Δ (ys++e) _ _ R gy' hR (witnessEnvironment ws ys e hv)).mp
  exact weaken (praLiteralTransfer (T:=T) d (shiftedEnv ws.length e)) (fun _ h=>False.elim (List.not_mem_nil h))

#print axioms matrixClosed
end ParameterFreeReaders.ObjectID.Named
