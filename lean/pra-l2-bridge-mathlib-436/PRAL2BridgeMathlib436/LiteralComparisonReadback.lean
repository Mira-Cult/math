import PRAL2BridgeMathlib436.LiteralFixedSyntaxModel
import PRAL2Bridge.PredicateCaseTransfer
import PRAL2Bridge.PredicateOrderTransfer
import L2Logic.BetaCRTBase

/-! The literal numeric equality and order tests read back to precisely
the original object arithmetic atoms, in both directions. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

def eqFlag {m : Nat} (f g : PR m) := eqIf f g (constant 1) .zero
def ltFlag {m : Nat} (f g : PR m) := ltIf f g (constant 1) .zero

theorem eqFlagIff {M : Type} [Ops M] [Model M] {m : Nat} (f g : PR m) (xs : Fin m→M) :
    eval (eqFlag f g) xs=O ↔ eval f xs=eval g xs := by
  rw [eqFlag,eqIfE',constE,Equations.zero]
  by_cases h:eval f xs=eval g xs <;> simp [h,O,show (Z:M)≠S Z from fun h=>Equations.nz Z h.symm]; rfl

theorem ltFlagIff {M : Type} [Ops M] [Model M] {m : Nat} (f g : PR m) (xs : Fin m→M) :
    eval (ltFlag f g) xs=O ↔ eval f xs<ₚeval g xs := by
  rcases leOrLt (eval g xs) (eval f xs) with no|yes
  · rw [ltFlag,ltIfNo _ _ _ _ _ no,Equations.zero]
    exact ⟨fun h=>False.elim (Equations.nz Z h.symm),fun h=>False.elim (notLT _ (leTrans h no))⟩
  · rw [ltFlag,ltIfYes _ _ _ _ _ yes,constE]
    exact ⟨fun _=>yes,fun _=>rfl⟩

theorem compareFlags {M : Type} [Ops M] [Model M] {m : Nat} (f g : PR m) (xs : Fin m→M) :
    ∃ p∈[eqFlag f g,ltFlag f g,ltFlag g f],eval p xs=O := by
  rcases leOrLt (eval f xs) (eval g xs) with a|b
  · rcases leOrLt (eval g xs) (eval f xs) with c|d
    · have h:=invSub (eval g xs) (eval f xs) c
      rw [show eval f xs⊖ₚeval g xs=Z from a,addZ] at h
      exact ⟨_,List.mem_cons_self,(eqFlagIff f g xs).mpr h.symm⟩
    · exact ⟨_,by simp,(ltFlagIff f g xs).mpr d⟩
  · exact ⟨_,by simp,(ltFlagIff g f xs).mpr b⟩

theorem eqFlagRead {m : Nat} (f g : PR m) (ts : Fin m→Term) (x y : Term)
    (df:D T Γ (graph f ts x)) (dg:D T Γ (graph g ts y)) :
    D T Γ (graph (eqFlag f g) ts (.num 1)) ↔ D T Γ (.eq x y) := by
  constructor
  · intro h
    exact graphConditionalEqValues _ f g (fun _ _ _ xs h=>(eqFlagIff f g xs).mp h) ts x y h df dg
  · intro eq
    have one:D T Γ (graph (constant 1) ts (.num 1)):=graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
    apply graphFiniteCaseSplit (constant 1) [eqFlag f g,ltFlag f g,ltFlag g f] (fun _ _ _ xs _=>compareFlags f g xs) ts one
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact hyp (List.mem_append_right _ (List.mem_singleton_self _))
    · let Δ:=Γ++[graph (ltFlag f g) ts (.num 1)]
      have E:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have h:D T Δ (graph (ltFlag f g) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
      have lt:=graphConditionalLtValues _ f g (fun _ _ _ xs h=>(ltFlagIff f g xs).mp h) ts x y h (weaken df E) (weaken dg E)
      -- Rewrite in the opposite direction to obtain the strict self-order.
      have bad':D T Δ (.lt x x):=mp (ltRwRight x (eqSymm (weaken eq E))) lt
      exact mp (mp ((under T Δ).ex_falso _ _) (notLtSelf x)) bad'
    · let Δ:=Γ++[graph (ltFlag g f) ts (.num 1)]
      have E:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have h:D T Δ (graph (ltFlag g f) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
      have lt:=graphConditionalLtValues _ g f (fun _ _ _ xs h=>(ltFlagIff g f xs).mp h) ts y x h (weaken dg E) (weaken df E)
      have bad:D T Δ (.lt y y):=mp (ltRwRight y (weaken eq E)) lt
      exact mp (mp ((under T Δ).ex_falso _ _) (notLtSelf y)) bad

theorem ltFlagRead {m : Nat} (f g : PR m) (ts : Fin m→Term) (x y : Term)
    (df:D T Γ (graph f ts x)) (dg:D T Γ (graph g ts y)) :
    D T Γ (graph (ltFlag f g) ts (.num 1)) ↔ D T Γ (.lt x y) := by
  constructor
  · intro h
    exact graphConditionalLtValues _ f g (fun _ _ _ xs h=>(ltFlagIff f g xs).mp h) ts x y h df dg
  · intro lt
    have one:D T Γ (graph (constant 1) ts (.num 1)):=graphCompIntro .succ (fun _=>.zero) ts (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _)
    apply graphFiniteCaseSplit (constant 1) [eqFlag f g,ltFlag f g,ltFlag g f] (fun _ _ _ xs _=>compareFlags f g xs) ts one
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · let Δ:=Γ++[graph (eqFlag f g) ts (.num 1)]
      have E:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have h:D T Δ (graph (eqFlag f g) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
      have eq:=(eqFlagRead f g ts x y (weaken df E) (weaken dg E)).mp h
      have bad:D T Δ (.lt x x):=mp (ltRwRight x (eqSymm eq)) (weaken lt E)
      exact mp (mp ((under T Δ).ex_falso _ _) (notLtSelf x)) bad
    · exact hyp (List.mem_append_right _ (List.mem_singleton_self _))
    · let Δ:=Γ++[graph (ltFlag g f) ts (.num 1)]
      have E:∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
      have h:D T Δ (graph (ltFlag g f) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
      have r:=graphConditionalLtValues _ g f (fun _ _ _ xs h=>(ltFlagIff g f xs).mp h) ts y x h (weaken dg E) (weaken df E)
      have bad:D T Δ (.lt x x):=ltTrans (weaken lt E) r
      exact mp (mp ((under T Δ).ex_falso _ _) (notLtSelf x)) bad

#print axioms eqFlagRead
#print axioms ltFlagRead
end L2Logic.CodedOmega.Literal.L2Transfer
