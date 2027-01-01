import OrdinalAnalysis.Transport

/-! Search terms · partial compiler | fragment restriction | checked output | launch

Use the domain and soundness of a dependent compiler to discharge the
fragment obligation of a machine. The machine may erase proof annotations.
Only the successful branch has to agree, at the actual translated input.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Transport
open Operational Capability.Reduction

theorem fragment_of_checked {S : Signature} {D : TransportSource S}
    {T : Target S} {M : Machine S} {F : SourceTranslation D}
    {Out : S.Source → Type} {valid : ∀ p, Out p → Prop}
    (C : CheckedCompiler S.Source Out T.source valid)
    (emit : ∀ p, Out p → S.Program)
    (matchSuccess : ∀ p o, C.compile p = some o → M.compile p = emit p o)
    (adm : SourceAdmissionPreserved D T F)
    (fragment : D.Proof → S.Program → Prop)
    (bound : ∀ p o, D.admitted p → valid (F.proof p) o → fragment p (emit (F.proof p) o)) :
    FragmentPreservingCompilation D M F fragment := by
  intro p h
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp ((C.exact _).mpr (adm p h))
  rw [matchSuccess _ _ ho]
  exact bound p o h (C.sound _ _ ho)

/-- Compose two genuine restrictions. The inner translation must preserve
admission for the first restriction. Access to an inner fragment alone
does not say which outputs of the outer compiler it covers. -/
theorem fragment_trans {S : Signature} {D : TransportSource S}
    {E : TransportSource D.signature} {M : Machine S}
    {F : SourceTranslation D} {G : SourceTranslation E}
    {P : RuntimePolicy S}
    {outer : D.Proof → S.Program → Prop}
    {inner : E.Proof → D.signature.Program → Prop}
    (a : ∀ p, E.admitted p → D.admitted (G.proof p))
    (f : FragmentPreservingCompilation D M F outer)
    (g : FragmentPreservingCompilation E (machine D M F P) G inner) :
    FragmentPreservingCompilation E (machine D M F P) G
      (fun p w => outer (G.proof p) w ∧ inner p w) :=
  fun p h => ⟨f _ (a p h), g p h⟩

end OrdinalAnalysis.Transport
