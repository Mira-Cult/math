import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixTarget
import OrdinalAnalysisAdaptersPAClockReflection436.MacroPrefixBounds
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.PairedPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- The actual state guard admits exactly the indicated finite prefix
phases, even for an arbitrary nonstandard model. -/
theorem prefixCases (s d:M)(h:Valid s d):
    (tag (frame s)=lit 7 ∧ (stage s=Z∨stage s=O∨stage s=lit 2)) ∨
    (tag (frame s)=lit 9 ∧ (stage s=Z∨stage s=O∨stage s=lit 2∨stage s=lit 3∨
      stage s=lit 4∧F (eq9M (frame s))=Z)):=by
  rcases h.2.2.1 with ⟨t,p⟩|⟨t,p⟩
  · obtain ⟨i,hi,e⟩:=MacroPrefix.belowLit 3 _ p
    have c:i=0∨i=1∨i=2:=by omega
    rcases c with rfl|rfl|rfl
    · exact .inl ⟨t,.inl e⟩
    · exact .inl ⟨t,.inr (.inl e)⟩
    · exact .inl ⟨t,.inr (.inr e)⟩
  · rcases p with p|p
    · obtain ⟨i,hi,e⟩:=MacroPrefix.belowLit 4 _ p
      have c:i=0∨i=1∨i=2∨i=3:=by omega
      rcases c with rfl|rfl|rfl|rfl
      · exact .inr ⟨t,.inl e⟩
      · exact .inr ⟨t,.inr (.inl e)⟩
      · exact .inr ⟨t,.inr (.inr (.inl e))⟩
      · exact .inr ⟨t,.inr (.inr (.inr (.inl e)))⟩
    · exact .inr ⟨t,.inr (.inr (.inr (.inr p)))⟩

#print axioms prefixCases
end PALogic.Spec.PA.Signed.PairedPrefix
