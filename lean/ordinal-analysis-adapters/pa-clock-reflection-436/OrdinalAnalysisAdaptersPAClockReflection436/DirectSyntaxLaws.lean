import OrdinalAnalysisAdaptersPAClockReflection436.DirectBoundedLaws
import OrdinalAnalysisAdaptersPAClockReflection436.SyntaxReceiptConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
local notation "⟦" f "," n "⟧" => at1 f n
def atomSyntaxDirectBody (l neg:Bool):GraphMacro 3 := (.imp
  (andG (twoG (atomRaw l neg (.proj 0) (.proj 1)) (v 0) (v 1) (v 2))
    (andG (positiveHeightG (v 0)) (positiveHeightG (v 1))))
  (rawDirect false (v 2) .zero))
def atomSyntaxDirectLaw (l neg:Bool):GraphMacro 0 := closeG 3 (atomSyntaxDirectBody l neg)
def binSyntaxDirectBody (d:Bool):GraphMacro 3 := (.imp
  (andG (twoG (binRaw d (.proj 0) (.proj 1)) (v 0) (v 1) (v 2))
    (andG (rawDirect false (v 0) .zero) (rawDirect false (v 1) .zero)))
  (rawDirect false (v 2) .zero))
def binSyntaxDirectLaw (d:Bool):GraphMacro 0 := closeG 3 (binSyntaxDirectBody d)
def exSyntaxDirectBody :GraphMacro 3 := (.imp
  (andG (twoG (exRaw (.proj 0) (.proj 1)) (v 0) (v 1) (v 2)) (rawDirect false (v 1) .zero))
  (rawDirect false (v 2) .zero))
def exSyntaxDirectLaw :GraphMacro 0 := closeG 3 (exSyntaxDirectBody )
def allSyntaxDirectBody :GraphMacro 4 := (.imp
  (andG (threeG (allRaw (.proj 0) (.proj 1) (.proj 2)) (v 0) (v 1) (v 2) (v 3))
    (andG (positiveHeightG (v 1)) (andG (twoG varPR (v 1) (v 0) .zero) (rawDirect false (v 2) .zero))))
  (rawDirect false (v 3) .zero))
def allSyntaxDirectLaw :GraphMacro 0 := closeG 4 (allSyntaxDirectBody )
theorem atomSyntaxDirectValid (l neg:Bool):holds (M:=M) (atomSyntaxDirectLaw l neg) Fin.elim0 := by
  rw [atomSyntaxDirectLaw,closeHolds,atomSyntaxDirectBody]
  simp only [holds,holdsAnd,holdsTwo,heightGExact,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,ht,hu⟩
  let r:=syntaxAtomM l neg (xs 0) (xs 1) Z
  refine ⟨r,admitAtomSyntax _ _ _ _ _ ht hu,?_,?_,by simp⟩
  · unfold r syntaxAtomM;rw [nodeMode];rfl
  · unfold r syntaxAtomM;rw [nodeForm,←hp]
    cases l <;> cases neg <;> simp only [atomRawM,atomRaw,at2,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
theorem binSyntaxDirectValid (d:Bool):holds (M:=M) (binSyntaxDirectLaw d) Fin.elim0 := by
  rw [binSyntaxDirectLaw,closeHolds,binSyntaxDirectBody]
  simp only [holds,holdsAnd,holdsTwo,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,⟨a,aa,am,af,ae⟩,⟨b,ba,bm,bf,be⟩⟩
  let r:=syntaxBinM d Z a b
  refine ⟨r,admitBinSyntax _ _ _ _ aa ba,?_,?_,by simp⟩
  · unfold r syntaxBinM;rw [nodeMode];rfl
  · unfold r syntaxBinM;rw [nodeForm,af,bf,←hp]
    cases d <;> simp only [binRawM,binRaw,at2,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
theorem exSyntaxDirectValid :holds (M:=M) exSyntaxDirectLaw Fin.elim0 := by
  rw [exSyntaxDirectLaw,closeHolds,exSyntaxDirectBody]
  simp only [holds,holdsAnd,holdsTwo,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,⟨a,aa,am,af,ae⟩⟩
  let r:=syntaxExM (xs 0) Z Z a
  refine ⟨r,admitExSyntax _ _ _ _ aa,?_,?_,by simp⟩
  · unfold r syntaxExM;rw [nodeMode];rfl
  · unfold r syntaxExM;rw [nodeForm,af,←hp]
    simp only [exRaw,at2,pairE,constE,Equations.proj];rfl
theorem allSyntaxDirectValid :holds (M:=M) allSyntaxDirectLaw Fin.elim0 := by
  rw [allSyntaxDirectLaw,closeHolds,allSyntaxDirectBody]
  simp only [holds,holdsAnd,holdsThree,heightGExact,holdsTwo,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,ht,hfresh,⟨a,aa,am,af,ae⟩⟩
  let r:=syntaxAllM (xs 0) (xs 1) a Z Z
  refine ⟨r,admitAllSyntax _ _ _ _ _ ht hfresh aa,?_,?_,by simp⟩
  · unfold r syntaxAllM;rw [nodeMode];rfl
  · unfold r syntaxAllM;rw [nodeForm,af,←hp]
    simp only [at3,allRaw,allRawM,pairE,constE,Equations.proj,Equations.zero];rfl
theorem atomSyntaxDirectDerives (l neg:Bool):Derives (L2Logic.PAOnly.erase (compile (atomSyntaxDirectLaw l neg) Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>atomSyntaxDirectValid l neg)
theorem binSyntaxDirectDerives (d:Bool):Derives (L2Logic.PAOnly.erase (compile (binSyntaxDirectLaw d) Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>binSyntaxDirectValid d)
theorem exSyntaxDirectDerives :Derives (L2Logic.PAOnly.erase (compile exSyntaxDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>exSyntaxDirectValid)
theorem allSyntaxDirectDerives :Derives (L2Logic.PAOnly.erase (compile allSyntaxDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>allSyntaxDirectValid)
#print axioms atomSyntaxDirectDerives
#print axioms allSyntaxDirectDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
