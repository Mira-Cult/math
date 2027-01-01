import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMacroShape
import OrdinalAnalysisAdaptersPAClockReflection436.K2MacroStep
import OrdinalAnalysisAdaptersPAClockReflection436.K3MacroStep
import OrdinalAnalysisAdaptersPAClockReflection436.AllDistMacroStep
import OrdinalAnalysisAdaptersPAClockReflection436.AllVacuousMacro
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}

/-- Actual fields are selected from the *already grounded original
conclusion*. No guessed formula, proof search, or proof-existence
choice enters the entry program. Input order: original canonical
source formula f, packed environment e, retained side sequent w. -/
def groundRootPR :PR 3:=groundPR (one second (.proj 0)) (.proj 1)
def lP :PR 1:=one first second
def rP :PR 1:=one second second
def rawL (a:M):M:=F (G a)
def rawR (a:M):M:=G (G a)
theorem leftRead (a:PR k)(v:Fin k→M):eval (one lP a) v=rawL (eval a v):=by unfold lP rawL;rw [oneE];unfold at1;rw [oneE];simp only [fE,gE];rfl
theorem rightRead (a:PR k)(v:Fin k→M):eval (one rP a) v=rawR (eval a v):=by unfold rP rawR;rw [oneE];unfold at1;rw [oneE];simp only [gE];rfl
theorem groundRootRead (f e w:M):at3 groundRootPR f e w=ground (G f) e:=by unfold groundRootPR at3;rw [groundPrinter,oneE,Equations.proj,gE,Equations.proj];rfl
theorem leftImp (a b:M):rawL (impN a b)=a:=by unfold rawL impN;rw [sndPair,fstPair]
theorem rightImp (a b:M):rawR (impN a b)=b:=by unfold rawR impN;rw [sndPair,sndPair]
theorem leftAll (x a:M):rawL (allN x a)=x:=by unfold rawL allN;rw [sndPair,fstPair]
theorem rightAll (x a:M):rawR (allN x a)=a:=by unfold rawR allN;rw [sndPair,sndPair]

namespace K2
def entryPR :PR 3:=macroNode .zero (one lP (one lP groundRootPR))
  (one lP (one rP (one lP groundRootPR))) (one rP (one rP (one lP groundRootPR))) (.proj 2) .zero
theorem entryExact (f e w a b c:M)(h:ground (G f) e=impN (impN a (impN b c)) (impN (impN a b) (impN a c))):
    at3 entryPR f e w=macroNodeM Z a b c w Z:=by
  unfold entryPR at3
  simp only [macroNodeRead,leftRead,rightRead,Equations.proj,Equations.zero]
  change macroNodeM Z (rawL (rawL (at3 groundRootPR f e w))) (rawL (rawR (rawL (at3 groundRootPR f e w)))) (rawR (rawR (rawL (at3 groundRootPR f e w)))) w Z=_
  simp only [groundRootRead,h,leftImp,rightImp]
theorem entryValid (d f e w:M)(h:VProof d f)(tag:F (G d)=lit 3)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 entryPR f e w
    Valid p∧endWord p=w∧principal p=rawPos (ground (G f) e):=by
  obtain ⟨a,b,c,ha,hb,hc,eq⟩:=groundedK2Shape d f e h tag
  dsimp only;rw [entryExact f e w a b c eq]
  let p:=macroNodeM Z a b c w Z
  obtain ⟨st,ea,eb,ec,ew,es⟩:=macroFields (Z:M) a b c w Z
  have rr:root p=ground (G f) e:=by unfold root Am Bm Cm;rw [ea,eb,ec,eq]
  refine ⟨(guardExact _).mpr ?_,?_,?_⟩
  · rw [st,rr,ew,ea,eb,ec];exact ⟨macroStageLt 0 6 (by decide),hm,ha,hb,hc⟩
  · have ee:endWord p=base p:=endRead p 0 (by decide) st
    exact ee.trans ew
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) st
    rw [pe,rr]
end K2

namespace K3
def entryPR :PR 3:=macroNode .zero (one lP (one rP groundRootPR)) (one rP (one rP groundRootPR)) .zero (.proj 2) .zero
theorem entryExact (f e w a b:M)(h:ground (G f) e=impN (impN (negN b) (negN a)) (impN a b)):
    at3 entryPR f e w=macroNodeM Z a b Z w Z:=by
  unfold entryPR at3
  simp only [macroNodeRead,leftRead,rightRead,Equations.proj,Equations.zero]
  change macroNodeM Z (rawL (rawR (at3 groundRootPR f e w))) (rawR (rawR (at3 groundRootPR f e w))) Z w Z=_
  simp only [groundRootRead,h,leftImp,rightImp]
theorem entryValid (d f e w:M)(h:VProof d f)(tag:F (G d)=lit 4)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 entryPR f e w
    Valid p∧endWord p=w∧principal p=rawPos (ground (G f) e):=by
  obtain ⟨a,b,ha,hb,eq⟩:=groundedK3Shape d f e h tag
  dsimp only;rw [entryExact f e w a b eq]
  let p:=macroNodeM Z a b Z w Z
  obtain ⟨st,ea,eb,ec,ew,es⟩:=macroFields (Z:M) a b Z w Z
  have rr:root p=ground (G f) e:=by unfold root Am Bm;rw [ea,eb,eq]
  refine ⟨(guardExact _).mpr ?_,?_,?_⟩
  · rw [st,rr,ew,ea,eb];exact ⟨macroStageLt 0 4 (by decide),hm,ha,hb⟩
  · have ee:endWord p=base p:=endRead p 0 (by decide) st
    exact ee.trans ew
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) st
    rw [pe,rr]
end K3

namespace AllDist
def entryPR :PR 3:=macroNode .zero (one lP (one lP (one rP groundRootPR)))
  (one rP (one lP (one rP groundRootPR))) (one rP (one rP (one rP groundRootPR))) (.proj 2) .zero
theorem entryExact (f e w x a b:M)(h:ground (G f) e=impN (allN x (impN a b)) (impN (allN x a) (allN x b))):
    at3 entryPR f e w=macroNodeM Z x a b w Z:=by
  unfold entryPR at3
  simp only [macroNodeRead,leftRead,rightRead,Equations.proj,Equations.zero]
  change macroNodeM Z (rawL (rawL (rawR (at3 groundRootPR f e w)))) (rawR (rawL (rawR (at3 groundRootPR f e w)))) (rawR (rawR (rawR (at3 groundRootPR f e w)))) w Z=_
  simp only [groundRootRead,h,leftImp,rightImp,leftAll,rightAll]
theorem entryValid (d f e w:M)(h:VProof d f)(tag:F (G d)=lit 5)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 entryPR f e w
    Valid p∧endWord p=w∧principal p=rawPos (ground (G f) e):=by
  obtain ⟨x,a,b,ha,hb,eq⟩:=groundedAllDistShape d f e h tag
  dsimp only;rw [entryExact f e w x a b eq]
  let p:=macroNodeM Z x a b w Z
  obtain ⟨st,ea,eb,ec,ew,es⟩:=macroFields (Z:M) x a b w Z
  have rr:root p=ground (G f) e:=by unfold root Am Bm Cm;rw [ea,eb,ec,eq]
  refine ⟨(guardExact _).mpr ?_,?_,?_⟩
  · rw [st,rr,ew,eb,ec];exact ⟨macroStageLt 0 6 (by decide),hm,ha,hb⟩
  · have ee:endWord p=base p:=endRead p 0 (by decide) st
    exact ee.trans ew
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) st
    rw [pe,rr]
end AllDist

namespace AllVacuous
def entryPR :PR 3:=macroNode .zero (one lP (one rP groundRootPR)) (one lP groundRootPR) .zero (.proj 2) .zero
theorem entryExact (f e w x a:M)(h:ground (G f) e=impN a (allN x a)):
    at3 entryPR f e w=macroNodeM Z x a Z w Z:=by
  unfold entryPR at3
  simp only [macroNodeRead,leftRead,rightRead,Equations.proj,Equations.zero]
  change macroNodeM Z (rawL (rawR (at3 groundRootPR f e w))) (rawL (at3 groundRootPR f e w)) Z w Z=_
  simp only [groundRootRead,h,leftImp,rightImp,leftAll]
theorem entryValid (d f e w:M)(h:VProof d f)(tag:F (G d)=lit 6)(hm:member (rawPos (ground (G f) e)) w):
    let p:=at3 entryPR f e w
    Valid p∧endWord p=w∧principal p=rawPos (ground (G f) e):=by
  obtain ⟨x,a,ha,hf,eq⟩:=groundedAllVacuousShape d f e h tag
  dsimp only;rw [entryExact f e w x a eq]
  let p:=macroNodeM Z x a Z w Z
  obtain ⟨st,ea,eb,ec,ew,es⟩:=macroFields (Z:M) x a Z w Z
  have rr:root p=ground (G f) e:=by unfold root Cm;rw [ea,eb,eq]
  refine ⟨(guardExact _).mpr ?_,?_,?_⟩
  · rw [st,rr,ew,eb,ea];exact ⟨macroStageLt 0 2 (by decide),hm,ha,hf⟩
  · have ee:endWord p=base p:=endRead p 0 (by decide) st
    exact ee.trans ew
  · have pe:principal p=rawPos (root p):=principalRead p 0 (by decide) st
    rw [pe,rr]
end AllVacuous
#print axioms K2.entryValid
#print axioms K3.entryValid
#print axioms AllDist.entryValid
#print axioms AllVacuous.entryValid
end PALogic.Spec.PA.Signed.MacroPrefix
