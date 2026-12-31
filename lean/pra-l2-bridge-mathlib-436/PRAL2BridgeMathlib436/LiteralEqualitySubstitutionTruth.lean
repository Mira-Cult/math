import PRAL2BridgeMathlib436.LiteralSubstitutionSound

/-! Literal equality substitution follows from capture-safe semantic
substitution and the actual equation between evaluated replacement terms. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable
local notation "pair" => Aperture.Code.pair

def equalitySubCode {m : Nat} (x t u p : PR m) :=
  code2 3 (code2 0 t u) (code2 3 (subResult true p x t) (subResult true p x u))

theorem equalReplacementPayload {M : Type} [Ops M] [Model M] {m : Nat} (x t u p a b : PR m) (xs : Fin m→M)
    (h:eval (atomTest 0 a t u) xs=O) :
    eval (pair p (pair (subAProg true x t a) b)) xs=eval (pair p (pair (subAProg true x u a) b)) xs := by
  have e:termEvalM (eval a xs) (eval t xs)=termEvalM (eval a xs) (eval u xs):=by
    simp only [atomTest,ite_true,eqIfE',termEvalPR,twoE,constE,Equations.zero] at h
    by_contra ne
    change at2 evalTermLiteral (eval a xs) (eval t xs) ≠ at2 evalTermLiteral (eval a xs) (eval u xs) at ne
    rw [ite_eq_right ne] at h
    exact Equations.nz Z h.symm
  simp only [pairE,subAProg,ite_true,L2Logic.Arithmetized.push,incE,termEvalPR,twoE]
  change pairN (eval p xs) (pairN (S (pairN (pairN (eval x xs) (termEvalM (eval a xs) (eval t xs))) (eval a xs))) (eval b xs)) = _
  rw [e]
  rfl

theorem computedEqualitySubstitution {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S)
    (x t u p a b : PR m) (ts : Fin m→Term)
    (vt:D T Γ ((termValid t).compile ts)) (vu:D T Γ ((termValid u).compile ts))
    (gt:D T Γ (graph (subGuard true p x t) ts (.num 1)))
    (gu:D T Γ (graph (subGuard true p x u) ts (.num 1))) :
    D T Γ ((satCode S (equalitySubCode x t u p) a b).compile ts) := by
  have st:=(subGuardValid true p x t ts gt).2
  have su:=(subGuardValid true p x u ts gu).2
  apply computedImpIntro h _ _ a b ts (modelFormAtomicValid 0 (Or.inl rfl) t u ts vt vu)
    (modelFormImpValid _ _ ts st su)
  apply introImp
  let Δ:=Γ++[(satCode S (code2 0 t u) a b).compile ts]
  have E : ∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
  have et:D T Δ (graph (atomTest 0 a t u) ts (.num 1)):=
    (computedAtomTruth (h.weaken E) 0 (Or.inl rfl) a b t u ts (weaken vt E) (weaken vu E)).mp
      (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  apply computedImpIntro (h.weaken E) _ _ a b ts (weaken st E) (weaken su E)
  apply introImp
  let J:=Δ++[(satCode S (subResult true p x t) a b).compile ts]
  have JE:∀ f∈Δ,f∈J:=fun f hf=>List.mem_append_left _ hf
  have ext:∀ f∈Γ,f∈J:=fun f hf=>JE _ (E _ hf)
  have d:D T J ((satCode S p (subAProg true x t a) b).compile ts):=
    (computedSubstitutionIff (h.weaken ext) true p x t a b ts (weaken gt ext)).mp
      (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  apply (computedSubstitutionIff (h.weaken ext) true p x u a b ts (weaken gu ext)).mpr
  exact (memConditionalEq S (atomTest 0 a t u) _ _ ts (weaken et JE)
    (fun M _ _ xs he=>equalReplacementPayload x t u p a b xs he)).mp d

#print axioms computedEqualitySubstitution
end L2Logic.CodedOmega.Literal.L2Transfer
