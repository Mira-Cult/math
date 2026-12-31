import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralImage
set_option autoImplicit false
namespace ClassicalBuchholz.Generalized
open Ordinal Order
open Indexed hiding Principal
open scoped Ordinal
variable {κ : Ord} [Countable (Index κ)] [Fact (0<κ)]

/-- Every admitted tag, including the greatest tag, embeds in the
countable block via the exact term D₀(Dⱼ0). -/
noncomputable def tagTerm (i : Index κ) : CountableTerm κ := by
  let t : Term (Index κ) := .cons (zeroTag κ) (.cons i .zero .zero) .zero
  refine ⟨t,?_,?_⟩
  · change Legal (.cons (zeroTag κ) (.cons i .zero .zero) .zero)
    refine ⟨⟨trivial,trivial,by simp [O,G],trivial⟩,trivial,?_,trivial⟩
    intro a ha
    have hn : ¬i<zeroTag κ := not_lt_of_ge (zeroTag_le i)
    simp [G,hn] at ha
    subst a
    exact LT.zero
  · exact ⟨rfl,trivial⟩

theorem tagTerm_mono : StrictMono (fun i : Index κ=>value (tagTerm i).val) := by
  intro a b h
  apply semantic_lt (semantic_of_legal (tagTerm a).property.1)
    (semantic_of_legal (tagTerm b).property.1)
  exact LT.arg (LT.index h)

theorem benchmark_strict : κ<benchmark κ := by
  let v:=value (tagTerm (⊤ : Index κ)).val
  have hv : v<benchmark κ := countable_lt (tagTerm ⊤)
  let e : ((· < ·) : κ.ToType → κ.ToType → Prop) ↪r
      ((· < ·) : v.ToType → v.ToType → Prop) := {
    toFun := fun i=>Ordinal.ToType.mk ⟨value (tagTerm (some i : Index κ)).val,
      tagTerm_mono (WithTop.coe_lt_top i)⟩
    inj' := by
      intro a b h
      have e := congrArg Subtype.val (Ordinal.ToType.mk.injective h)
      have he : (some a : Index κ)=some b := (tagTerm_mono (κ:=κ)).injective e
      exact Option.some.inj he
    map_rel_iff' := by
      intro a b
      change Ordinal.ToType.mk (o:=v) ⟨value (tagTerm (some a : Index κ)).val,_⟩ <
        Ordinal.ToType.mk (o:=v) ⟨value (tagTerm (some b : Index κ)).val,_⟩ ↔ a < b
      rw [Ordinal.ToType.mk.lt_iff_lt]
      exact (tagTerm_mono (κ:=κ)).lt_iff_lt.trans WithTop.coe_lt_coe
  }
  have h := e.ordinal_type_le
  rw [Ordinal.type_toType,Ordinal.type_toType] at h
  exact h.trans_lt hv

#print axioms benchmark_strict
end ClassicalBuchholz.Generalized
