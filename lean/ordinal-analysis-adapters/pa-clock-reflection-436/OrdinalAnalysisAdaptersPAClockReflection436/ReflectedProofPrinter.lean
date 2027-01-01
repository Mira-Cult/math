import OrdinalAnalysisAdaptersPAClockReflection436.ReflectedFamilyCompiler
import OrdinalAnalysisAdaptersPAClockReflection436.FamilyNormalizedTarget
import OrdinalAnalysisAdaptersPAClockReflection436.TemplateInstantiation
import OrdinalAnalysisAdaptersPAClockReflection436.DynamicReceiptTop
import OrdinalAnalysisAdaptersPAModel436.PALogicalAlphaTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (freeOnlyPR sentencePR formValidPR formCode)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- The same actual finite source certificates are reused for all inputs.
All three dynamic arguments are original numerical codes. -/
def reflectedProofProgram (d:FamilySourceData)(f c r:PR k):PR k:=
  let n:=inc (inc (inc (one second f)))
  let y:=inc n
  let target:=one templateCodePR f
  let o:=inc (Aperture.Code.pair (constant d.offset) (Aperture.Code.pair y (raw target)))
  let source:=reflectedFamilyProof d o n n y f r c
  mpProof (normalizedFamily o f) target (logicalAlphaNormBackward o target) source

theorem reflectedProofProgramValid (d:FamilySourceData)(f c r:PR k)(v:Fin k→M)(hd:d.Valid)
    (hs:at3 syntaxPR (eval f v) Z (eval r v)=O)
    (hfree:at1 freeOnlyPR (Aperture.PRA.Packed.G (eval f v))=O)
    (hc:VProof (eval c v) (at1 sentencePR (eval f v))):
    VProof (eval (reflectedProofProgram d f c r) v) (at1 templateCodePR (eval f v)):=by
  let n:=inc (inc (inc (one second f)))
  let y:=inc n
  let target:=one templateCodePR f
  let o:=inc (Aperture.Code.pair (constant d.offset) (Aperture.Code.pair y (raw target)))
  have hn:eval n v=S (S (S (Aperture.PRA.Packed.G (eval f v)))):=by unfold n inc; simp only [oneE,gE];rfl
  have hy:eval y v=S (eval n v):=by unfold y inc; rw [oneE];rfl
  have ho:eval o v=S (pairN (lit d.offset) (pairN (eval y v) (Aperture.PRA.Packed.G (eval target v)))):=by unfold o inc; rw [oneE,pairE,pairE,constE,rawModel];rfl
  have hoff:lit d.offset≤ₚeval o v:=by rw [ho];exact leTrans (fstSmall _ _) (leStep _)
  have hyo:eval y v≤ₚeval o v:=by rw [ho];exact leTrans (fstSmall _ _) (leTrans (sndSmall _ _) (leStep _))
  have hto:Aperture.PRA.Packed.G (eval target v)<ₚeval o v:=by rw [ho];exact leSucc (leTrans (sndSmall _ _) (sndSmall _ _))
  have hny:eval n v<ₚeval y v:=by rw [hy];exact leR _
  have hno:eval n v≤ₚeval o v:=by rw [hy] at hyo; exact leTrans (leStep _) hyo
  have h2:lit 2≤ₚeval n v:=by rw [hn];exact leSucc (leSucc (leZ _))
  have hraw:Aperture.PRA.Packed.G (eval f v)<ₚeval n v:=by rw [hn];exact leTrans (leStep _) (leStep _)
  obtain ⟨hf,_,hform,_,hr⟩:=(syntaxDynamicExact _ _ _).mp hs
  have hh:VProof (eval c v) (eval (one sentencePR f) v):=by rw [oneE];exact hc
  have source:=reflectedFamilyProofValid d o n n y f r c v hd (familyDataBounded d _ hoff) hno hno hyo (leR _) (by rw [hy];exact leStep _) (Ne.symm (ltNe hny)) h2 hf hfree hr hform hraw hh
  have htarget:VForm (eval target v):=by unfold target;rw [oneE];exact targetCodeValid _
  have hfresh:lit (formCode templatePA)<ₚeval o v:=familyLimitBound d _ hoff _ (familyTargetMember d)
  have hpos:Z<ₚeval o v:=by have h:=hyo;rw [hy] at h;exact leTrans (leSucc (leZ _)) h
  have eq:=familyNormalizedTarget o f v hfresh hpos
  have back:=(logicalAlphaNormProofs o target v htarget hto).2
  rw [←impCodeCongr v eq (rfl:eval target v=eval target v)] at back
  have res:=mpProofValid _ _ _ _ v back source htarget
  change VProof (eval (reflectedProofProgram d f c r) v) (eval target v) at res
  unfold target at res;rw [oneE] at res;exact res

/-- A single genuine PR program transforms original reflected PA source
proofs into original receipt-family PA proofs in every PRA model. The
finite certificate constants are selected once, not during execution. -/
theorem reflectedProofPrinterExists : ∃ p:PR 3, ∀ (M:Type) [Ops M] [Aperture.PRA.Model M] (f c r:M),
    at3 syntaxPR f Z r=O → at1 freeOnlyPR (Aperture.PRA.Packed.G f)=O → VProof c (at1 sentencePR f) →
    VProof (at3 p f c r) (at1 templateCodePR f):=by
  obtain ⟨d,hd⟩:=familySourceDataExists
  refine ⟨reflectedProofProgram d (.proj 0) (.proj 1) (.proj 2),?_⟩
  intro M _ _ f c r hs hfree hc
  let v:Fin 3→M:=push f (push c (push r Fin.elim0))
  have h:=reflectedProofProgramValid d (.proj 0) (.proj 1) (.proj 2) v hd
  simp only [Equations.proj, v, push] at h
  exact h hs hfree hc
#print axioms reflectedProofProgramValid
#print axioms reflectedProofPrinterExists
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
