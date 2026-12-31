import ParameterFreeReaders.BuchholzUMinimal
import OrdinalAnalysisAdaptersBuchholzMathlib436.UFiniteBoundary

/-! Concrete finite constructor-generated suborder of the paper's
U_N, with exact ordinary least-collapse order type. -/
set_option autoImplicit false
namespace ClassicalBuchholz.UBoundary
open Ordinal Order Set
open scoped Ordinal
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative

abbrev GeneratedU (N : Nat) := GeneratedCarrier (finiteUpper N)
def generatedULT {N : Nat} : GeneratedU N→GeneratedU N→Prop := generatedLT (finiteUpper N)

instance generatedUWO (N : Nat) : IsWellOrder (GeneratedU N) (@generatedULT N) where
  trichotomous a b hab hba := by
    rcases trichotomy a.val.val b.val.val with h|h|h
    · exact False.elim (hab h)
    · exact Subtype.ext (Subtype.ext h)
    · exact False.elim (hba h)
  wf := generatedWF (finiteUpper N) (cutWF _)

noncomputable def generatedType (N : Nat) : Ord := Ordinal.type (@generatedULT N)

noncomputable def generatedIntervalCollapse (N : Nat) :
    FiniteCollapse (fun x y : Set.Iio (generatedType N)=>x.val<y.val) N :=
  let e:=Ordinal.enum (@generatedULT N)
  finiteTransport (generatedCollapse (finiteUpper N)) e.symm e
    (fun x=>e.symm_apply_apply x) (fun x=>e.apply_symm_apply x) (fun _ _=>e.symm.map_rel_iff.symm)

theorem generatedUExact (N : Nat) (hn : 0<N) :
    generatedType N=finiteBHOrdinal N := by
  apply le_antisymm
  · obtain ⟨C⟩:=finiteHasCollapse N
    let f:=evalGenerated (finiteUpper N) (cutWF _) hn C
    apply interval_le (fun x=>f ((Ordinal.enum (@generatedULT N)) x))
    intro x y h
    exact evalGenerated_strict (finiteUpper N) (cutWF _) hn C
      (fun a=>ParameterFreeReaders.Buchholz.irrefl a.val)
      (fun h h'=>ParameterFreeReaders.Buchholz.trans h h')
      (fun a b=>by
        rcases ParameterFreeReaders.Buchholz.trichotomy a.val b.val with h|h|h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inr h))
      (fun h h'=>h.trans h') _ _ ((Ordinal.enum (@generatedULT N)).map_rel_iff.mpr h)
  · exact csInf_le' (s := {o | HasFiniteCollapse N o}) ⟨generatedIntervalCollapse N⟩

/-- The actual generated finite U_N suborder embeds in the literal
finite Buchholz cut at index 2N+3 and tower height one. The target is
exactly the cut previously proved in object Pi11-CA0, not a semantic
ordinal bound with no corresponding notation. -/
def generatedCut (N : Nat) (a : GeneratedU N) :
    {t : Term // Legal t ∧ LT t (D 0 (B (finiteIndex N+1) 1))} := by
  let t := D 0 a.val.val
  refine ⟨t,a.val.property.1,LT.arg ?_⟩
  cases e:a.val.val with
  | zero => exact LT.zero
  | cons i b c =>
    have hb:=a.val.property.2
    rw [e] at hb
    exact LT.index (by have := hb.1; omega)

theorem generatedCutStrict (N : Nat) (a b : GeneratedU N) (h : generatedULT a b) :
    LT (generatedCut N a).val (generatedCut N b).val := LT.arg h

theorem generatedCutExact (N : Nat) (a b : GeneratedU N) :
    LT (generatedCut N a).val (generatedCut N b).val ↔ generatedULT a b := by
  constructor
  · intro h
    change LT (D 0 a.val.val) (D 0 b.val.val) at h
    rcases ParameterFreeReaders.Buchholz.trichotomy a.val.val b.val.val with e|e|e
    · exact e
    · exact False.elim ((ParameterFreeReaders.Buchholz.irrefl (D 0 b.val.val)) (e ▸ h))
    · exact False.elim ((ParameterFreeReaders.Buchholz.irrefl (D 0 b.val.val))
        (ParameterFreeReaders.Buchholz.trans (LT.arg e) h))
  · exact generatedCutStrict N a b

theorem generatedCutInjective (N : Nat) : Function.Injective (generatedCut N) := by
  intro a b h
  have e := congrArg Subtype.val h
  change D 0 a.val.val=D 0 b.val.val at e
  have e' := congrArg (fun t : Term=>match t with | .zero=>Term.zero | .cons _ a _=>a) e
  exact Subtype.ext (Subtype.ext e')

#print axioms generatedUExact
#print axioms generatedCutExact
end ClassicalBuchholz.UBoundary
