import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphRelation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open PALogic.Schematic.Numeric (NoMem)
open L2Logic.Arithmetized
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
local notation "⟦" f "," n "⟧" => at1 f n

/-- Explicit initial-environment and raw-formula outputs, with the
original receipt-family source consequent kept literally unchanged. -/
def rawFamilyDirect : GraphMacro 1 := .all (exG (exG (exG
  (andG (oneG second (v 4) (v 1))
    (andG (twoG (packTwoPR (.proj 0) (.proj 1)) (v 3) (v 2) (v 0))
      (rawDirect true (v 1) (v 0)))))))
-- 0=e, 1=raw, 2=w, 3=n, 4=f.
def familyDirectBody : GraphMacro 1:=(.imp
  (andG (oneG formValidPR (v 0) (.succ .zero)) rawFamilyDirect)
  (ofRelation receiptFamily))
def familyDirectLaw : GraphMacro 0 := .all familyDirectBody
theorem receiptFamilyNoMem:NoMem receiptFamily:=by simp [receiptFamily,Relation.ex,NoMem]
theorem rawFamilyDirectExact (f:M):holds rawFamilyDirect (fun _=>f) ↔
    ∀ n:M,∃ w:M,RawWitnessM true (Aperture.PRA.Packed.G f) (packTwoM n w) := by
  unfold rawFamilyDirect
  simp only [holds,holdsEx,holdsAnd,holdsOne,holdsTwo,rawDirectExact,Arg.val]
  constructor
  · intro h n
    obtain ⟨w,raw,e,hr,he,hw⟩:=h n
    have hr':Aperture.PRA.Packed.G f=raw:=hr
    have he':packTwoM n w=e:=by
      change eval (packTwoPR (.proj 0) (.proj 1)) (push n (push w Fin.elim0))=e at he
      rw [packTwoExact,Equations.proj,Equations.proj] at he
      exact he
    exact ⟨w,hr' ▸ he' ▸ hw⟩
  · intro h n
    obtain ⟨w,hw⟩:=h n
    refine ⟨w,Aperture.PRA.Packed.G f,packTwoM n w,rfl,?_,hw⟩
    change eval (packTwoPR (.proj 0) (.proj 1)) (push n (push w Fin.elim0))=_
    rw [packTwoExact,Equations.proj,Equations.proj]
    rfl
theorem familyDirectValid (B:Nat→M→Prop):holds (M:=M) familyDirectLaw Fin.elim0 := by
  unfold familyDirectLaw familyDirectBody
  simp only [holds,holdsAnd,holdsOne,Arg.val]
  intro f
  rintro ⟨hf,h⟩
  have e:(Fin.cases f Fin.elim0:Fin 1→M)=(fun _=>f):=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [e] at h ⊢
  apply (ofRelationHolds B receiptFamily receiptFamilyNoMem _).mpr
  apply (familyExact B f).mpr
  intro n
  obtain ⟨w,r,ar,rm,rf,re⟩:=(rawFamilyDirectExact f).mp h n
  refine ⟨pairN w r,(verifyDynamicExact _ _ _).mpr ⟨hf,?_,?_,?_⟩⟩
  · rw [sndPair];exact rm
  · rw [sndPair];exact rf
  · rw [sndPair,fstPair];exact ⟨re rfl,ar⟩
theorem familyDirectDerives:Derives (L2Logic.PAOnly.erase (compile familyDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ B _=>familyDirectValid B)
theorem familyConsequentExact (ts:Fin 1→PALogic.Spec.PA.Term):
    compile (ofRelation receiptFamily) ts=receiptFamily.compile ts :=
  ofRelationCompile receiptFamily receiptFamilyNoMem ts
#print axioms familyDirectDerives
#print axioms familyConsequentExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
