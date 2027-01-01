import OrdinalAnalysisAdaptersPAClockReflection436.StackControlledSelection
import OrdinalAnalysisAdaptersPAClockReflection436.ForwardPlumbing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.PRA.Packed Aperture.PRA.LiteralDiagonal Aperture.PRA.LiteralDiagonal.Model
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open OrdinalProperties.Goodstein.Model BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] syntaxPR verifyPR checkedPR sentencePR freeOnlyPR remainingPR packedTwo
def sourceInput (f c s n:M):M:=pairN f (pairN c (pairN s n))
def candidateCheck (w r:PR 2):PR 2 :=
  let q:=PR.proj (1:Fin 2)
  let f:=one first q
  let n:=one second (one second (one second q))
  three verifyPR f (two packedTwo n (two w (.proj 0) q)) (two r (.proj 0) q)
theorem candidateCheckExact (w r:PR 2)(i f c s n:M):
    at2 (candidateCheck w r) i (sourceInput f c s n)=
      at3 verifyPR f (at2 packedTwo n (at2 w i (sourceInput f c s n))) (at2 r i (sourceInput f c s n)) := by
  unfold candidateCheck at2
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,twoE,oneE,Equations.proj,fE,gE]
  change at3 verifyPR (F (sourceInput f c s n)) (at2 packedTwo (G (G (G (sourceInput f c s n)))) _) _=_
  unfold sourceInput
  rw [fstPair,sndPair,sndPair,sndPair]
  rfl
def challengeCode (path:PR 2)(base:PR 1):PR 1 :=
  two challengeForPR (two path .zero (.proj 0)) base
theorem challengeCodeExact (path:PR 2)(base:PR 1)(q:M):
    at1 (challengeCode path base) q=challengeFor (at2 path Z q) (at1 base q) := by
  unfold challengeCode at1
  rw [twoE,twoE,Equations.zero,Equations.proj]
  rfl
def boundIndexCode (path:PR 2)(base:PR 1):PR 2 :=
  sub (one second (two runPR (.proj 1) (one (challengeCode path base) (.proj 0)))) (one (challengeCode path base) (.proj 0))
def selectedIndexCode (path w r:PR 2)(base:PR 1):PR 2 :=
  two (selectWithin (candidateCheck w r)) (boundIndexCode path base) (.proj 0)
def outputCode (path w r out:PR 2)(base:PR 1):PR 2 :=
  two out (selectedIndexCode path w r base) (.proj 0)
theorem selectedIndexExact (path w r:PR 2)(base:PR 1)(q t:M):
    at2 (selectedIndexCode path w r base) q t=
      at2 (selectWithin (candidateCheck w r)) (diagonalIndex (at1 (challengeCode path base) q) t) q := by
  unfold selectedIndexCode boundIndexCode at2
  simp only [twoE,oneE,Aperture.PRA.subE,Equations.proj,gE]
  rfl
theorem outputCodeExact (path w r out:PR 2)(base:PR 1)(q t:M):
    at2 (outputCode path w r out base) q t=at2 out (at2 (selectedIndexCode path w r base) q t) q := by
  unfold outputCode at2
  rw [twoE,Equations.proj]
  rfl
/-- The precise remaining local source construction: a primitive-recursive
path through proper proof-state codes and candidate witness receipt
programs, with validity/norm and descent under bounded rejection. No
clock-totality or witness-bound premise is included. -/
structure ControlledSource (path w r:PR 2)(base:PR 1):Prop where
  initial : ∀ (M:Type) [Ops M] [Model M] (f c s n:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
    validM (at2 path Z (sourceInput f c s n))=O
  guard : ∀ (M:Type) [Ops M] [Model M] (f c s n i:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
    (∀ j:M,j≤ₚi→at2 (candidateCheck w r) j (sourceInput f c s n)≠O)→
    validM (at2 path i (sourceInput f c s n))=O∧
    normM (at2 path i (sourceInput f c s n))≤ₚat1 base (sourceInput f c s n)⊕ₚi
  descending : ∀ (M:Type) [Ops M] [Model M] (f c s n i:M),
    at3 syntaxPR f Z s=O→at1 freeOnlyPR (G f)=O→at2 checkedPR c (at1 sentencePR f)=O→
    (∀ j:M,j≤ₚS i→at2 (candidateCheck w r) j (sourceInput f c s n)≠O)→
    lessM (at2 path (S i) (sourceInput f c s n)) (at2 path i (sourceInput f c s n))=O

theorem controlledSourceModel (path w r:PR 2)(base:PR 1)(A:ControlledSource path w r base)
    (f c s n t:M)(hs:at3 syntaxPR f Z s=O)(hf:at1 freeOnlyPR (G f)=O)(hc:at2 checkedPR c (at1 sentencePR f)=O)
    (ht:at2 remainingPR (at1 (challengeCode path base) (sourceInput f c s n)) t=Z):
    let q:=sourceInput f c s n
    at3 verifyPR f (at2 packedTwo n (at2 (outputCode path w r w base) q t)) (at2 (outputCode path w r r base) q t)=O := by
  dsimp only
  let q:=sourceInput f c s n
  let x:=at1 (challengeCode path base) q
  have hx:x=challengeFor (at2 path Z q) (at1 base q):=challengeCodeExact _ _ _
  have ini:lessM (at2 path Z q) (diagonalRank x Z)=O:=by
    rw [hx];exact challengeInitial _ _ (A.initial M f c s n hs hf hc)
  have h:=controlledSelect path (candidateCheck w r) q x t ht ini
    (fun i _ h=>by
      obtain ⟨v,norm⟩:=A.guard M f c s n i hs hf hc h
      refine ⟨v,leTrans norm (leAddRight ?_ i)⟩
      rw [hx];exact challengeBaseLe _ _)
    (fun i _ h=>A.descending M f c s n i hs hf hc h)
  rw [outputCodeExact,outputCodeExact,selectedIndexExact]
  change _=O
  rw [←candidateCheckExact]
  exact h

/-- Actual object-PRA matrix derivation from the explicitly named
controlled finite proof-state compiler. This theorem does not assert
that the source compiler has been supplied. -/
theorem forwardNumericalOfControlled (path w r:PR 2)(base:PR 1)(A:ControlledSource path w r base):
    ForwardNumerical (challengeCode path base) (outputCode path w r w base) (outputCode path w r r base) := by
  constructor
  apply Object.complete
  intro M _ _ _ ν h
  have hs:=h _ (List.mem_cons_self)
  have hf:=h (freeMatrix (.var 4)) (by simp)
  have hc:=h (checkedMatrix (.var 4) (.var 3)) (by simp)
  have ht:=h (stopMatrix (.one (challengeCode path base) inputVal) (.var 0)) (by simp)
  simp only [syntaxMatrix,freeMatrix,checkedMatrix,stopMatrix,truthMatrix,inputVal,inputTerm,pairTerm,
    Fm.holds,Tm.valTwo,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val] at hs hf hc ht ⊢
  -- Explicitly pin each numerical guard rather than infer it by host soundness.
  have hf':at1 freeOnlyPR (Aperture.PRA.Packed.G (ν 4))=O:=by
    unfold at1 at hf
    rw [oneE,oneE,Equations.proj,gE] at hf
    exact hf
  have pp (a b:M):at2 (Aperture.Code.pair (.proj 0) (.proj 1)) a b=pairN a b:=by
    unfold at2
    rw [pairE,Equations.proj,Equations.proj]
    rfl
  simp only [pp] at ht ⊢
  exact controlledSourceModel path w r base A (ν 4) (ν 3) (ν 2) (ν 1) (ν 0) hs hf' hc ht
#print axioms controlledSourceModel
#print axioms forwardNumericalOfControlled
end OrdinalAnalysis.PAReflection
