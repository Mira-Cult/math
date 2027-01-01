import OrdinalAnalysisAdaptersBuchholzPi11Proof436.CompressedLiteralTopProgress
import L2Logic.PRGraphSuccessor
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context
variable {T : L2Form→Prop} {Γ : List L2Form}

def vec2 (a b : PATerm) : Fin 2→PATerm:=Fin.cases a (fun _=>b)
def vec3 (a b c : PATerm) : Fin 3→PATerm:=Fin.cases a (vec2 b c)

def selectorPR : PR 3 := .recN (.proj (0:Fin 2)) (.proj (3:Fin 4))

theorem selectorZero (y z : PATerm) :
    Deriv T Γ (graph selectorPR (vec3 .zero y z) y) := by
  exact graphRecZeroIntro (.proj 0) (.proj 3) (vec2 y z) y (eqRefl _)

theorem selectorSucc (a y z : PATerm) :
    Deriv T Γ (graph selectorPR (vec3 (.succ a) y z) z) := by
  apply withGraphValue selectorPR (vec3 a y z) _ []
  intro u hu g
  exact graphRecSuccIntro (.proj 0) (.proj 3) (vec2 y z) a (.var u) z g (eqRefl _)

theorem chooseZeroGraphZero {n : Nat} (x y z : PR n) (ts : Fin n→PATerm) (out : PATerm)
    (hx : Deriv T Γ (graph x ts .zero)) :
    Deriv T Γ (graph (chooseZero x y z) ts out) ↔ Deriv T Γ (graph y ts out) := by
  constructor
  · intro d
    apply withGraphValue y ts _ []
    intro b hb hy
    let Δ:=Γ++[graph y ts (.var b)]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have g : Deriv T Δ (graph (chooseZero x y z) ts (.var b)) := by
      apply withGraphValue z ts _ []
      intro c hc hz
      let Ψ:=Δ++[graph z ts (.var c)]
      have ex : ∀ f∈Δ,f∈Ψ:=fun _ hf=>List.mem_append_left _ hf
      have hx' := weaken (weaken hx ext) ex
      have hy' := weaken hy ex
      exact graphCompIntro selectorPR (Fin.cases x (Fin.cases y (fun _=>z))) ts
        (vec3 .zero (.var b) (.var c)) (.var b)
        (fun i=>Fin.cases hx' (fun j=>Fin.cases hy' (fun _=>hz) j) i) (selectorZero _ _)
    exact graphEqOutput y ts (compileFunctional _ Δ ts (.var b) out g (weaken d ext)) hy
  · intro d
    apply withGraphValue z ts _ []
    intro c hc hz
    let Δ:=Γ++[graph z ts (.var c)]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    exact graphCompIntro selectorPR (Fin.cases x (Fin.cases y (fun _=>z))) ts
      (vec3 .zero out (.var c)) out (fun i=>Fin.cases (weaken hx ext) (fun j=>Fin.cases (weaken d ext) (fun _=>hz) j) i)
      (selectorZero _ _)

theorem chooseZeroGraphSucc {n : Nat} (x y z : PR n) (ts : Fin n→PATerm) (a out : PATerm)
    (hx : Deriv T Γ (graph x ts (.succ a))) :
    Deriv T Γ (graph (chooseZero x y z) ts out) ↔ Deriv T Γ (graph z ts out) := by
  constructor
  · intro d
    apply withGraphValue z ts _ []
    intro b hb hz
    let Δ:=Γ++[graph z ts (.var b)]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have g : Deriv T Δ (graph (chooseZero x y z) ts (.var b)) := by
      apply withGraphValue y ts _ []
      intro c hc hy
      let Ψ:=Δ++[graph y ts (.var c)]
      have ex : ∀ f∈Δ,f∈Ψ:=fun _ hf=>List.mem_append_left _ hf
      have hx' := weaken (weaken hx ext) ex
      have hz' := weaken hz ex
      exact graphCompIntro selectorPR (Fin.cases x (Fin.cases y (fun _=>z))) ts
        (vec3 (.succ a) (.var c) (.var b)) (.var b)
        (fun i=>Fin.cases hx' (fun j=>Fin.cases hy (fun _=>hz') j) i) (selectorSucc _ _ _)
    exact graphEqOutput z ts (compileFunctional _ Δ ts (.var b) out g (weaken d ext)) hz
  · intro d
    apply withGraphValue y ts _ []
    intro c hc hy
    let Δ:=Γ++[graph y ts (.var c)]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    exact graphCompIntro selectorPR (Fin.cases x (Fin.cases y (fun _=>z))) ts
      (vec3 (.succ a) (.var c) out) out (fun i=>Fin.cases (weaken hx ext) (fun j=>Fin.cases hy (fun _=>weaken d ext) j) i)
      (selectorSucc _ _ _)

#print axioms chooseZeroGraphZero
#print axioms chooseZeroGraphSucc
end ParameterFreeReaders.Buchholz.ID.Candidates
