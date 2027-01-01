import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLWitness
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.WKLFinite
open Ground.Elementary Ground.Elementary.Functional Ground.Negative.WKLSimple
open L2Logic.L2

abbrev BranchWitnessType := Ty.arr FTy (.arr FTy (.arr HType FTy))
abbrev RequestWitnessType := Ty.arr FTy (.arr FTy (.arr HType .nat))
abbrev WTypes := [BranchWitnessType,BranchWitnessType,RequestWitnessType]
abbrev CTypes := [FTy,FTy,HType]

theorem simpleWitnessTypes : (shape simpleSentence).witness=WTypes := rfl
theorem simpleCounterTypes : (shape simpleSentence).counter=CTypes := rfl

noncomputable def semanticWitness : Values (shape simpleSentence).witness :=
  .cons (fun T a h=>(payload T a h).B)
    (.cons (fun T a h=>(payload T a h).g)
      (.cons (fun T a h=>(payload T a h).request) .nil))

private theorem negativeOr (p q : Prop) : (¬p→q)↔p∨q := by
  classical
  constructor
  · intro h
    by_cases hp:p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun hp'=>False.elim (hp hp')) id

theorem matrixReadback (e : DEnvS) (T a : F) (h : H)
    (B g : Denote BranchWitnessType) (q : Denote RequestWitnessType) :
    holds e simpleSentence (.cons B (.cons g (.cons q .nil))) (.cons T (.cons a (.cons h .nil))) ↔
      (antecedent T a (q T a h) → consequent T (B T a h) (g T a h) (h (B T a h) (g T a h))) := by
  classical
  change ((¬¬holds (((e.withSet 0 T).withNum 0 (q T a h)).withNum 1 (a (q T a h)))
      (.and (treeAt 0) (reachAt 0)) .nil .nil) →
    ¬¬¬¬holds ((((e.withSet 0 T).withSet 1 (B T a h)).withNum 0 (h (B T a h) (g T a h))).withNum 1 (g T a h (h (B T a h) (g T a h))))
      (localBranchAt 1 0) .nil .nil) ↔ _
  simp [treeAt,zeroAt,edgeAt,reachAt,localBranchAt,subsetAt,noForkAt,Form.and,Form.or,
    holds,DEnvS.withNum,DEnvS.withSet,PALogic.Spec.PA.Term.eval,L2Logic.WKL0.left,L2Logic.WKL0.right,
    antecedent,consequent,treeCheck,reachCheck,negativeOr,and_assoc]

theorem selectedWitnessValid (e : DEnvS)
    (c cs : Values (shape simpleSentence).counter) (hc : StrongValues c cs) :
    holds e simpleSentence semanticWitness c := by
  change Values CTypes at c cs
  cases c with
  | cons T rest=>
    cases rest with
    | cons a rest=>
      cases rest with
      | cons h tail=>
        cases tail
        cases cs with
        | cons Ts rest=>
          cases rest with
          | cons as rest=>
            cases rest with
            | cons hs tail=>
              cases tail
              exact (matrixReadback e T a h _ _ _).mpr (payloadCorrect T a h hs hc.2.2.1)

#print axioms selectedWitnessValid
end Ground.Elementary.WKLFinite
