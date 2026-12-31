import OrdinalAnalysisAdaptersAggregateClock436.ClockStageSelection
import NativeCertificateSearch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS OrderFormation OrderGradedTyping OrderPotential OrdinalAnalysis
open NativeQuery.NativeAnnotationErasure NativeQuery.NativeProofReaderRuntime NativeQuery.NativeProofReaderGrade
open NativeQuery.NativeChronologicalOracle
open Aperture.Bridge Aperture.KB
theorem acceptedClockSourceShape (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,Aperture.Bridge.test i.code a b=if Aperture.KB.earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    ∃ tree : Aggregate.Tree (formation g) root,
      shape (treeTerm tree)=padShape (compiledRoot ((proofReader i).term)) ∧
      ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree tree))
        (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  have hg : GTyped g [] [] (proofReader i).term CN := by
    simpa using proofReaderG i
  have hgw : GTyped g [.star] [] (proofReader i).term CN := by
    have hw := hg.tyRen id (Γk:=[.star]) (fun _ _ h=>by simp at h)
    simpa [tyRenId,Ty.ren_id] using hw
  obtain ⟨p,cp,hp,qp⟩ := closedCompilesG hg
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
  have hshape : shape (finish p)=compiledRoot ((proofReader i).term) := by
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
    obtain ⟨u,v,hu,hv⟩ := clockPrefixSuspends i (Aperture.Graded.cap g d true) hexact (Aperture.KB.unpack n) h
    have hhist := historyAddressAdmitted hu hv hgw hroot
    simpa [paddedHistoryAddress,h] using (Admits.right (b:=q) (a:=padding) ((sAdmitsExact _ _).mp hhist))


theorem anyAcceptedClockSourceShape {g d : Nat} (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0)
    {t : Aggregate.Tree (formation g) root}
    (h : shape (treeTerm t)=padShape (compiledRoot (proofReader i).term)) :
    ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree t))
      (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  obtain ⟨u,hu,hr⟩ := acceptedClockSourceShape g d i hexact
  intro n
  exact (equalSourceShapeAdmits (h.trans hu.symm) _).mpr (hr n)

theorem acceptedClockShapeExists (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    ∃ tree : Aggregate.Tree (formation g) root,
      shape (treeTerm tree)=padShape (compiledRoot (proofReader i).term) := by
  obtain ⟨tree,h,_⟩ := acceptedClockSourceShape g d i hexact
  exact ⟨tree,h⟩

def acceptedClockStage (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) : Nat :=
  selectShapeStage g (padShape (compiledRoot (proofReader i).term)) (acceptedClockShapeExists g d i hexact)

def acceptedClockDerivation (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    Aggregate.Derivation (formation g) (acceptedClockStage g d i hexact) (acceptedClockStage g d i hexact) root :=
  selectShapeDerivation g (padShape (compiledRoot (proofReader i).term)) (acceptedClockShapeExists g d i hexact)

theorem acceptedClockDerivationAdmits (g d : Nat) (i : Aperture.Tier.Source.Target.Input (g+2))
    (hexact : ∀ a b,test i.code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0) :
    ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree (acceptedClockDerivation g d i hexact).tree))
      (paddedHistoryAddress (Aperture.Graded.cap g d true) n) := by
  apply anyAcceptedClockSourceShape i hexact
  exact selectShapeDerivationExact _ _ _

open Z3Source Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open NativeQuery.NativeCertificateSearch

/-- The executable proof index search is directed at the existing fixed
literal clock comparator and accepted Stock sentence. This is source
location only, not the independent aggregate operator generator. -/
theorem clockProofExists (g d : Nat) :
    ∃ f : Pf,infer (Ctx.empty (g+2)) f=some ⟨[],[WO (formula (Aperture.Graded.Code.program g d))]⟩ := by
  have he := Aperture.Names.Mixed.Numerics.BasalColours.Machine.each (g+2) (by omega) d
  exact he

def chosenClockInput (g d : Nat) : Aperture.Tier.Source.Target.Input (g+2) :=
  search (g+2) (Aperture.Graded.Code.program g d) (clockProofExists g d)

theorem chosenClockExact (g d : Nat) :
    ∀ a b,test (chosenClockInput g d).code a b=if earlier (Aperture.Graded.cap g d true) a b then 1 else 0 := by
  intro a b
  exact Aperture.Graded.Code.decides g d a b

def chosenClockStage (g d : Nat) : Nat := acceptedClockStage g d (chosenClockInput g d) (chosenClockExact g d)
def chosenClockDerivation (g d : Nat) :
    Aggregate.Derivation (formation g) (chosenClockStage g d) (chosenClockStage g d) root :=
  acceptedClockDerivation g d (chosenClockInput g d) (chosenClockExact g d)

theorem chosenClockDerivationAdmits (g d : Nat) :
    ∀ n,Admits (sourceValue ((semanticAlgebra g).evaluateTree (chosenClockDerivation g d).tree))
      (paddedHistoryAddress (Aperture.Graded.cap g d true) n) :=
  acceptedClockDerivationAdmits g d (chosenClockInput g d) (chosenClockExact g d)

#print axioms acceptedClockSourceShape
#print axioms acceptedClockDerivationAdmits
#print axioms chosenClockDerivationAdmits
end NativeLongAsk.OrderSemantic
