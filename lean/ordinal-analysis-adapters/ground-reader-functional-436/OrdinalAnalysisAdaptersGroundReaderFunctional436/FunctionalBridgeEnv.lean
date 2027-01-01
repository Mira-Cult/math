import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPiSound
/-! Numeric bridge correctness depends only on free source symbols;
changing the interpretation of the new comprehension set leaves
both number presentations valid. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem truthCongr (p : Form) (a b : DEnvS)
    (hn : ∀ x∈p.freeNumVars,a.num x=b.num x)
    (hs : ∀ X∈p.freeSetVars,a.set X=b.set X) : truth a p↔truth b p := by
  induction p generalizing a b with
  | eq t u=>
    simp only [truth]
    rw [termCongr t a.num b.num (fun x hx=>hn x (List.mem_append_left _ hx)),
      termCongr u a.num b.num (fun x hx=>hn x (List.mem_append_right _ hx))]
  | lt t u=>
    simp only [truth]
    rw [termCongr t a.num b.num (fun x hx=>hn x (List.mem_append_left _ hx)),
      termCongr u a.num b.num (fun x hx=>hn x (List.mem_append_right _ hx))]
  | mem t X=>simp only [truth]; rw [termCongr t a.num b.num hn,hs X (by simp [Form.freeSetVars])]
  | imp p q ip iq=>
    simp only [truth]
    exact imp_congr (ip a b
      (fun x hx=>hn x (List.mem_append_left _ hx)) (fun X hx=>hs X (List.mem_append_left _ hx)))
      (iq a b (fun x hx=>hn x (List.mem_append_right _ hx)) (fun X hx=>hs X (List.mem_append_right _ hx)))
  | neg p ih=>exact not_congr (ih a b hn hs)
  | all0 x p ih=>
    apply forall_congr'
    intro n
    apply ih
    · intro j hj
      by_cases eq : x=j
      · simp [DEnvS.withNum,eq]
      · simp [DEnvS.withNum,eq]
        exact hn j (by simp [Form.freeNumVars,hj,Ne.symm eq])
    · exact hs
  | all1 X p ih=>
    apply forall_congr'
    intro g
    apply ih
    · exact hn
    · intro J hj
      by_cases eq:X=J
      · simp [DEnvS.withSet,eq]
      · simp [DEnvS.withSet,eq]
        exact hs J (by simp [Form.freeSetVars,hj,Ne.symm eq])

theorem SigmaBridge.changeEnv {Γ p} (a : SigmaBridge Γ p) (e e' : Env Γ) (h : a.Valid e)
    (hn : ∀ f ρ x, x∈p.freeNumVars→(e.den f ρ).num x=(e'.den f ρ).num x)
    (hs : ∀ f ρ X, X∈p.freeSetVars→(e.den f ρ).set X=(e'.den f ρ).set X) :
    a.Valid e' := by
  constructor
  · intro f ρ; exact (h.truthExact f ρ).trans (truthCongr p _ _ (hn f ρ) (hs f ρ))
  · intro f ρ w ok
    exact h.extractCorrect f ρ w ((holdsCongr p _ _ (hn f ρ) (hs f ρ) _ _).mpr ok)
  · intro f ρ n c ok
    exact (holdsCongr p _ _ (hn f ρ) (hs f ρ) _ _).mp (h.synthCorrect f ρ n c ok)

theorem PiBridge.changeEnv {Γ p} (a : PiBridge Γ p) (e e' : Env Γ) (h : a.Valid e)
    (hn : ∀ f ρ x, x∈p.freeNumVars→(e.den f ρ).num x=(e'.den f ρ).num x)
    (hs : ∀ f ρ X, X∈p.freeSetVars→(e.den f ρ).set X=(e'.den f ρ).set X) :
    a.Valid e' := by
  constructor
  · intro f ρ; exact (h.truthExact f ρ).trans (not_congr (truthCongr p _ _ (hn f ρ) (hs f ρ)))
  · intro f ρ c bad
    exact h.extractCorrect f ρ c (fun hp=>bad ((holdsCongr p _ _ (hn f ρ) (hs f ρ) _ _).mp hp))
  · intro f ρ n w ok hp
    exact h.refuteCorrect f ρ n w ok ((holdsCongr p _ _ (hn f ρ) (hs f ρ) _ _).mpr hp)

theorem SigmaBridge.rename_valid {Γ Δ p} (a : SigmaBridge Γ p) (e : Env Γ) (h : a.Valid e) (r : Ren Γ Δ) :
    (a.rename r).Valid (e.rename r) := by
  constructor
  · intro f δ
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    rw [(a.rename_exact r f ρ δ eq).1,Env.rename_den e r f ρ δ eq]
    exact h.truthExact f ρ
  · intro f δ w ok
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    have b:=a.rename_exact r f ρ δ eq
    unfold SigmaBridge.counter at ok
    rw [Env.rename_den e r f ρ δ eq,b.2.2.1] at ok
    unfold SigmaBridge.answer
    rw [b.1,b.2.1]
    exact h.extractCorrect f ρ w ok
  · intro f δ n c ok
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    have b:=a.rename_exact r f ρ δ eq
    unfold SigmaBridge.synthValue
    rw [b.1] at ok
    rw [Env.rename_den e r f ρ δ eq,b.2.2.2]
    exact h.synthCorrect f ρ n c ok

theorem PiBridge.rename_valid {Γ Δ p} (a : PiBridge Γ p) (e : Env Γ) (h : a.Valid e) (r : Ren Γ Δ) :
    (a.rename r).Valid (e.rename r) := by
  constructor
  · intro f δ
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    rw [(a.rename_exact r f ρ δ eq).1,Env.rename_den e r f ρ δ eq]
    exact h.truthExact f ρ
  · intro f δ c bad
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    have b:=a.rename_exact r f ρ δ eq
    rw [Env.rename_den e r f ρ δ eq,b.2.1] at bad
    unfold PiBridge.answer
    rw [b.1,b.2.2.1]
    exact h.extractCorrect f ρ c bad
  · intro f δ n w ok
    let ρ : DEnv Γ:=fun {_} i=>δ (r i)
    have eq : ∀ {A} (i : Var Γ A),δ (r i)=ρ i:=fun _=>rfl
    have b:=a.rename_exact r f ρ δ eq
    unfold PiBridge.counter
    rw [b.1] at ok
    rw [Env.rename_den e r f ρ δ eq,b.2.2.2]
    exact h.refuteCorrect f ρ n w ok

#print axioms truthCongr
#print axioms SigmaBridge.changeEnv
#print axioms PiBridge.changeEnv
#print axioms SigmaBridge.rename_valid
#print axioms PiBridge.rename_valid
end Ground.Elementary.Functional
