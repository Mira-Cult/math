import FirstOrderTranslate

/-! Open-sequent form of the literal first-order translation. The
context is the exact supplied list; no antecedent sorting or changing
the theorem is required. -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Named
open Scoped L2Logic.L2 L2Logic.ACA0.FirstOrder
variable {n r:Nat}

def typedClose (G:List (F n r))(a:F n r):F n r:=
  match G with
  | []=>a
  | q::H=>.imp q (typedClose H a)

theorem typedCloseFlat (G:List (F n r))(a:F n r)
    (hf:∀ f∈G,f.flat)(ha:a.flat):(typedClose G a).flat:=by
  induction G with
  | nil=>exact ha
  | cons f H ih=>exact (flatImp.mpr ⟨hf f (.head _),ih (fun q h=>hf q (.tail _ h))⟩)

theorem formulaClose (Γ:List Form)(p:Form)(ρ:Nat→N n)(σ:Nat→Fin r):
    formula ρ σ (L2Logic.ACA0.FirstOrder.close (fun _=>False) Γ p)=
      typedClose (Γ.map (formula ρ σ)) (formula ρ σ p):=by
  induction Γ with
  | nil=>rfl
  | cons a Γ ih=>
    change F.imp (formula ρ σ a) (formula ρ σ (L2Logic.ACA0.FirstOrder.close (fun _=>False) Γ p))=_
    simp [typedClose,ih]

theorem contextArith (Γ:List Form)(p:Form)(h:∀ a∈Γ,IsArith a)(hp:IsArith p):
    IsArith (L2Logic.ACA0.FirstOrder.close (fun _=>False) Γ p):=by
  induction Γ with
  | nil=>exact hp
  | cons a Γ ih=>exact ⟨h a (.head _),ih (fun b hb=>h b (.tail _ hb))⟩

abbrev OpenFirstCertificate (G:List (F n r))(p:F n r):Type:=
  {q:Typed G p // FirstTyped q}

noncomputable def peelTypedClose (G H:List (F n r))(p:F n r)
    (sub:∀ f∈G,f∈H)(flat:∀ f∈G,f.flat)(hp:p.flat)
    (d:OpenFirstCertificate H (typedClose G p)):OpenFirstCertificate H p:=by
  induction G with
  | nil=>exact d
  | cons a G ih=>
    let tail:=typedClose G p
    have ha:a.flat:=flat a (.head _)
    have ht:tail.flat:=typedCloseFlat G p (fun f hf=>flat f (.tail _ hf)) hp
    let q:Typed H a:=assumption (sub a (.head _))
    have qFirst:FirstTyped q:=firstAssumption _
    let step:OpenFirstCertificate H tail:=⟨applyImp d.val q,
      (firstApplyImp _ _).mpr ⟨⟨ha,ht⟩,d.property,qFirst⟩⟩
    exact ih (fun f hf=>sub f (.tail _ hf)) (fun f hf=>flat f (.tail _ hf)) step

theorem firstOpenDerives (Γ:List Form)(p:Form)
    (h:L2Logic.ACA0.FirstOrder.D (fun _=>False) Γ p)
    (ha:∀ a∈Γ,IsArith a)(hp:IsArith p)
    (ρ:Nat→N n)(σ:Nat→Fin r):
    Nonempty (OpenFirstCertificate (Γ.map (formula ρ σ)) (formula ρ σ p)):=by
  let G:=Γ.map (formula ρ σ)
  have flat:∀ f∈G,f.flat:=by
    intro f hf
    obtain ⟨a,h,rfl⟩:=List.mem_map.mp hf
    exact formulaArith _ _ _ (ha a h)
  have hf: (formula ρ σ p).flat:=formulaArith _ _ _ hp
  obtain ⟨d⟩:=firstDerives h (contextArith Γ p ha hp) ρ σ
  rw [formulaClose] at d
  let q:OpenFirstCertificate G (typedClose G (formula ρ σ p)):=
    ⟨closedHyp d.val G,(firstClosedHyp _ _).mpr d.property⟩
  exact ⟨peelTypedClose G G (formula ρ σ p) (fun _ h=>h) flat hf q⟩

#print axioms firstOpenDerives
end ArithmeticCalculusL2.Named
