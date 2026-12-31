import OrdinalAnalysisAdaptersAggregateClock436.ClockEmbedding
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS OrderFormation OrderGradedTyping OrderPotential OrdinalAnalysis
open NativeQuery.NativeAnnotationErasure NativeQuery.NativeProofReaderRuntime NativeQuery.NativeProofReaderGrade

def padShape (t : NativeQuery.NativeAnnotationErasure.Shape) :
    NativeQuery.NativeAnnotationErasure.Shape :=
  .app (.app (.var 2) (.app (.var 5) (.lam (.var 2)))) t

theorem padShapeExact (t : Term) : shape (padTerm t)=padShape (shape t) := rfl

theorem fixedClockSourceShape (g d : Nat) :
    ∃ tree : Aggregate.Tree (formation g) root,
      shape (treeTerm tree)=padShape (compiledRoot (fixedSource g d)) ∧
      ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree tree))
        (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  obtain ⟨p,cp,hp,qp⟩ := closedCompilesG (fixedSourceG g d)
  have hΓ : ContextTypes g [.star] orderCtx := by
    intro i a h
    have k := orderCtxKinded i a h
    have hlt : i<6 := (List.getElem?_eq_some_iff.mp h).choose
    have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [orderCtx] at h;subst a
    all_goals first | exact focusAnswerGrade g | exact .arr (focusAnswerGrade g) (.arr (focusAnswerGrade g) (focusAnswerGrade g)) |
      exact .arr (focusAnswerGrade g) (focusAnswerGrade g) | exact .arr (.arr (cnGraded g [.star]) (focusAnswerGrade g)) (focusAnswerGrade g)
  obtain ⟨tree,htree⟩ := pureGradedTree (padTyped hp) (padPure qp) (focusCtxOK g) hΓ
  have ht : treeTerm tree=padTerm (finish p) := htree
  let a := (semanticAlgebra g).evaluateTree tree
  obtain ⟨R,hR,q,q',hq,hq',rel⟩ := GTyped.relational hp qp (focusCtxOK g) (e:=orderRelEnv) rfl orderCtxKinded primitiveRelated
  have eh : sourceValue a=Value.add padding q := (sourceEval a).unique (show Eval a.term primitiveEnv (.add padding q) by have e : a.term=padTerm (finish p) := htree; rw [e]; exact padRun hq)
  have hshape : shape (finish p)=compiledRoot (fixedSource g d) := by
    simp [finish,compiledRoot,rootContinuation,shape,cp.shapeExact rfl rfl rfl]
  have hroot := hq.erases
  change SRun (.eval (shape (finish p)) (eraseEnv primitiveEnv)) (eraseVal q) at hroot
  rw [hshape] at hroot
  refine ⟨tree,by rw [ht,padShapeExact,hshape],?_⟩
  intro n
  change Admits (sourceValue a) _
  rw [eh]
  cases h : Aperture.KB.valid (Aperture.Graded.cap g d true) (Aperture.KB.unpack n) with
  | false=>simp [paddedHistoryAddress,h];exact .left (paddingAdmits n)
  | true =>
    obtain ⟨u,v,hu,hv⟩ := fixedClockPrefixSuspends g d (Aperture.KB.unpack n) h
    have hhist := historyAddressAdmitted hu hv (fixedSourceGWeak g d) hroot
    simpa [paddedHistoryAddress,h] using (Admits.right (b:=q) (a:=padding) ((sAdmitsExact _ _).mp hhist))

/-- Type annotation choices are irrelevant to the actual structural
address domain. Two admitted formations of the same erased source
shape have exactly the same addresses. -/
theorem equalSourceShapeAdmits {g : Nat} {t u : Aggregate.Tree (formation g) root}
    (h : shape (treeTerm t)=shape (treeTerm u)) (a : Address) :
    Admits (sourceValue ((semanticAlgebra g).evaluateTree t)) a ↔
    Admits (sourceValue ((semanticAlgebra g).evaluateTree u)) a := by
  let x := sourceValue ((semanticAlgebra g).evaluateTree t)
  let y := sourceValue ((semanticAlgebra g).evaluateTree u)
  have hx : SRun (.eval (shape (treeTerm t)) (eraseEnv primitiveEnv)) (eraseVal x) :=
    (sourceEval ((semanticAlgebra g).evaluateTree t)).erases
  have hy : SRun (.eval (shape (treeTerm u)) (eraseEnv primitiveEnv)) (eraseVal y) :=
    (sourceEval ((semanticAlgebra g).evaluateTree u)).erases
  rw [h] at hx
  have e := SRun.unique hx hy
  rw [←sAdmitsExact,←sAdmitsExact,e]

theorem anyClockSourceShape {g d : Nat} {t : Aggregate.Tree (formation g) root}
    (h : shape (treeTerm t)=padShape (compiledRoot (fixedSource g d))) :
    ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree t))
      (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  obtain ⟨u,hu,hr⟩ := fixedClockSourceShape g d
  intro n
  exact (equalSourceShapeAdmits (h.trans hu.symm) _).mpr (hr n)

#print axioms fixedClockSourceShape
#print axioms equalSourceShapeAdmits
#print axioms anyClockSourceShape
end NativeLongAsk.OrderSemantic
