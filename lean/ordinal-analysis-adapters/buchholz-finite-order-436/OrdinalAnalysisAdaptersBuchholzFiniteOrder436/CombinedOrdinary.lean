import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CombinedLabelRealization
import OrdinalAnalysisAdaptersBuchholzMathlib436.ExtendedBHCollapse
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis OrdinalAnalysis.BuchholzTail OrdinalAnalysis.CountableCollapse
open FiniteTrace.ClockNative
open ClassicalBuchholz.URemainder
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
noncomputable section

def fixedSyntax (g n : Nat) (G : Grammar (Codes.combined g n)) :
    OrdinaryBH.Syntax (CutSupport g n) (A1 (Codes.combined g n) G) :=
  (fixedRawArguments g n G).asSyntax

theorem fixedSyntaxSurj (g n : Nat) (G : Grammar (Codes.combined g n)) :
    Function.Surjective (fixedSyntax g n G).label :=
  (fixedRawArguments g n G).decodeSurj

/-- The entire admitted numerical notation is isomorphic to the least
subset of the actual ordinary extended collapse closed under its
finite-support operations. -/
def fixedOrdinaryEmbedding (g n : Nat) (G : Grammar (Codes.combined g n))
    (H : CountablePreservation (fixedCutoff g n)) :
    RelationalEmbedding (A1 (Codes.combined g n) G) ambientOrd :=
  (fixedSyntax g n G).embed (extendedAmbientLeast _ (fixedCutoffDilator g n) H)

theorem fixedOrdinaryClosedImage (g n : Nat) (G : Grammar (Codes.combined g n))
    (H : CountablePreservation (fixedCutoff g n)) (x : ambientOrd.Carrier) :
    (∃ a,(fixedOrdinaryEmbedding g n G H).embed a=x)↔
      ∀ P : ambientOrd.Carrier→Prop,
      OrdinaryBH.Syntax.Closed (extendedAmbientLeast _ (fixedCutoffDilator g n) H) P→P x :=
  (fixedSyntax g n G).imageExact _ (fixedSyntaxSurj g n G) x

theorem fixedOrdinaryEval (g n : Nat) (G : Grammar (Codes.combined g n))
    (H : CountablePreservation (fixedCutoff g n)) (a : (A1 (Codes.combined g n) G).Carrier) :
    (fixedOrdinaryEmbedding g n G H).embed a=
      (extendedAmbientLeast _ (fixedCutoffDilator g n) H).theta
        (((CutFunctor g n).map (fixedOrdinaryEmbedding g n G H)).embed ((fixedSyntax g n G).label a)) :=
  (fixedSyntax g n G).embedEval _ a

private theorem countedIndex (I : RelationalOrder.{0}) (hI : Countable I.Carrier)
    (F : I.Carrier→OrderFunctor.{0}) (hF : ∀ i,CountablePreservation (F i)) :
    CountablePreservation (OrderFunctor.indexedSum I F) := by
  intro A hA
  letI := hI
  letI : ∀ i,Countable ((F i).obj A).Carrier := fun i=>hF i A hA
  change Countable (PSigma (fun i : I.Carrier=>(F i).obj A |>.Carrier))
  infer_instance

private theorem countedSum {F G : OrderFunctor.{0}} (hF : CountablePreservation F) (hG : CountablePreservation G) :
    CountablePreservation (F.binarySum G) := by
  apply countedIndex
  · change Countable (ULift Bool)
    infer_instance
  · intro i
    cases h : i.down <;> simp [hF,hG]

private theorem countedHistory (P : List Nat→Prop) : CountablePreservation (DecoratedHistory.language P) := by
  intro A hA
  letI := hA
  have hAlphabet : Countable (DecoratedHistory.Alphabet A) := by
    change Countable {l : List A.Carrier // List.Pairwise A.lt l}
    infer_instance
  letI := hAlphabet
  change Countable {w : List (DecoratedHistory.Alphabet A) // P (DecoratedHistory.digits w)}
  infer_instance

theorem fixedCutoffCountableActual (g n : Nat) : CountablePreservation (fixedCutoff g n) := by
  apply countedSum
  · intro A h
    change Countable (ULift Nat)
    infer_instance
  · apply countedIndex
    · change Countable (ULift (Fin (n+1)))
      infer_instance
    · intro d
      apply countedSum
      · exact countedHistory _
      · intro A h
        change Countable (ULift Unit)
        infer_instance

/-- No countability or well-foundedness premise is needed for the
universal minimality theorem: the actual fixed syntax is exhaustive. -/
def fixedOwnCollapse (g n : Nat) :
    OrdinaryBH.Collapse (CutSupport g n) (A1 (Codes.combined g n) (combinedGrammar g n)) :=
  (fixedSyntax g n (combinedGrammar g n)).asCollapse (fixedSyntaxSurj g n (combinedGrammar g n))

def fixedMinimal (g n : Nat) (A : RelationalOrder.{0})
    (C : OrdinaryBH.Collapse (CutSupport g n) A) :
    RelationalEmbedding (A1 (Codes.combined g n) (combinedGrammar g n)) A :=
  (fixedSyntax g n (combinedGrammar g n)).embed C

open scoped Ordinal
theorem fixedSeparatorValue (g n : Nat) (G : Grammar (Codes.combined g n))
    (H : CountablePreservation (fixedCutoff g n)) :
    (Ordinal.ToType.mk.symm ((fixedOrdinaryEmbedding g n G H).embed
      ((fixedRawArguments g n G).code Extended.separator))).val=ClassicalBuchholz.unionBenchmark := by
  rw [fixedOrdinaryEval]
  have e : (fixedSyntax g n G).label ((fixedRawArguments g n G).code Extended.separator)=Extended.separator :=
    (fixedRawArguments g n G).decodeCode _
  rw [e]
  exact extendedAmbientMarker _ (fixedCutoffDilator g n) H

abbrev FixedNumerical (g n : Nat) := A1 (Codes.combined g n) (combinedGrammar g n)

def fixedAmbient (g n : Nat) : OrdinaryBH.Collapse (CutSupport g n) ambientOrd :=
  extendedAmbientLeast _ (fixedCutoffDilator g n) (fixedCutoffCountableActual g n)

def fixedImageOrder (g n : Nat) : RelationalOrder.{0} :=
  ambientOrd.suborder (fun x=>∀ P : ambientOrd.Carrier→Prop,
    OrdinaryBH.Syntax.Closed (fixedAmbient g n) P→P x)

def fixedOrdinaryActual (g n : Nat) : RelationalEmbedding (FixedNumerical g n) ambientOrd :=
  fixedOrdinaryEmbedding g n (combinedGrammar g n) (fixedCutoffCountableActual g n)

theorem fixedOrdinaryActualImage (g n : Nat) (x : ambientOrd.Carrier) :
    (∃ a,(fixedOrdinaryActual g n).embed a=x)↔
      ∀ P : ambientOrd.Carrier→Prop,OrdinaryBH.Syntax.Closed (fixedAmbient g n) P→P x :=
  fixedOrdinaryClosedImage g n (combinedGrammar g n) (fixedCutoffCountableActual g n) x

/-- The literal admitted codes, with the original comparator, and the
least closed ordinary collapse image are genuinely order-isomorphic. -/
def fixedOrdinaryIso (g n : Nat) :
    Capability.Notation.OrderIsomorphism (OrdinaryBH.Syntax.totalOrder (FixedNumerical g n))
      (OrdinaryBH.Syntax.totalOrder (fixedImageOrder g n)) where
  forward := {
    embed:=fun a=>⟨⟨(fixedOrdinaryActual g n).embed a.val,
      (fixedOrdinaryActualImage g n _).mp ⟨a.val,rfl⟩⟩,trivial⟩
    injective:=by
      intro a b h
      apply Subtype.ext
      apply (fixedOrdinaryActual g n).injective
      exact congrArg (fun z=>z.val.val) h
    exact:=fun a b=>(fixedOrdinaryActual g n).exact a.val b.val }
  inverse:=fun x=>⟨Classical.choose ((fixedOrdinaryActualImage g n x.val.val).mpr x.val.property),trivial⟩
  leftInverse:=by
    intro a
    apply Subtype.ext
    apply (fixedOrdinaryActual g n).injective
    exact Classical.choose_spec ((fixedOrdinaryActualImage g n ((fixedOrdinaryActual g n).embed a.val)).mpr
      ((fixedOrdinaryActualImage g n _).mp ⟨a.val,rfl⟩))
  rightInverse:=by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact Classical.choose_spec ((fixedOrdinaryActualImage g n x.val.val).mpr x.val.property)

def fixedSeparatorCode (g n : Nat) : (FixedNumerical g n).Carrier :=
  (fixedRawArguments g n (combinedGrammar g n)).code Extended.separator

theorem fixedSeparatorCodeValue (g n : Nat) :
    (fixedSeparatorCode g n).val=Aperture.Batch.encode 1 0 := rfl

theorem fixedSeparatorActual (g n : Nat) :
    (Ordinal.ToType.mk.symm ((fixedOrdinaryActual g n).embed (fixedSeparatorCode g n))).val=
      ClassicalBuchholz.unionBenchmark :=
  fixedSeparatorValue g n (combinedGrammar g n) (fixedCutoffCountableActual g n)

#print axioms fixedOrdinaryIso
#print axioms fixedSeparatorActual
#print axioms fixedMinimal
#print axioms fixedSeparatorValue
#print axioms fixedOrdinaryClosedImage
#print axioms fixedOrdinaryEval
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
