import OrdinalAnalysisAdaptersPAClockReflection436.ActualSourceTagRoster
import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

/-- Each actual original PA checker rule is assigned to exactly an
implemented source family. The arithmetic group uses the original
fixed nine arithmetic/equality leaf tags, not arbitrary axioms. -/
def SourceTagFamily (t:M):Prop:=
  t=Z∨t=O∨(∃ m:SourceMacro,t=lit m.sourceTag)∨
    (t=lit 8∨t=lit 10∨t=lit 11∨t=lit 12∨t=lit 13∨t=lit 14∨t=lit 15∨t=lit 16∨t=lit 17)∨
    (t=lit 7∨t=lit 9)∨t=lit 18

theorem sourceTagFamily (s:M)(h:VProof (MP.proofM s) (MP.formM s)):SourceTagFamily (F (G (MP.proofM s))):=by
  obtain ⟨t,ht,eq⟩:=acceptedSourceTag h
  rw [eq];unfold SourceTagFamily
  have cases:t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10∨t=11∨t=12∨t=13∨t=14∨t=15∨t=16∨t=17∨t=18:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨.k1,rfl⟩))
  · exact .inr (.inr (.inl ⟨.k2,rfl⟩))
  · exact .inr (.inr (.inl ⟨.k3,rfl⟩))
  · exact .inr (.inr (.inl ⟨.allDist,rfl⟩))
  · exact .inr (.inr (.inl ⟨.allVacuous,rfl⟩))
  · exact .inr (.inr (.inr (.inr (.inl (.inl rfl)))))
  · exact .inr (.inr (.inr (.inl (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inl (.inr rfl)))))
  · exact .inr (.inr (.inr (.inl (.inr (.inl rfl)))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inl rfl))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))
#print axioms sourceTagFamily
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
