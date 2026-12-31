import OrdinalAnalysisAdaptersAggregate436.HistoryAddress
import OrdinalAnalysisAdaptersAggregate436.PureFormationTree
import OrdinalAnalysisAdaptersAggregate436.StageAddresses
import NativeProofReaderGrade
import NativeProofReaderSuspension
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderCPS OrderFormation OrderGradedTyping OrderPotential OrdinalAnalysis
open NativeQuery.NativeAnnotationErasure NativeQuery.NativeProofReaderRuntime NativeQuery.NativeProofReaderGrade
open Aperture.KB NativeQuery.NativeChronologicalOracle

theorem historyAddressBefore (xs ys : List Nat) :
    Address.before (historyAddress xs) (historyAddress ys)=Aperture.KB.before xs ys := by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [historyAddress,Address.before,Aperture.KB.before]
  | cons n xs ih=>
    cases ys with
    | nil=>simp [historyAddress,Address.before,Aperture.KB.before]
    | cons m ys=>
      by_cases h : n=m <;> simp [historyAddress,Address.before,Aperture.KB.before,ih,h]

def padTerm (t : Term) : Term :=
  .app (.app (.var 2) (.app (.var 5) (.lam CN (.var 2)))) t

def paddingBranch : Value := .closure (.var 2) primitiveEnv
def padding : Value := .indexed paddingBranch

theorem padRun {t : Term} {q : Value} (h : Eval t primitiveEnv q) :
    Eval (padTerm t) primitiveEnv (.add padding q) := by
  exact .app (.app (.var rfl) (.app (.var rfl) (.lam _ _ _) (.sum _)) (.plus _)) h (.plusLeft _ _)

theorem paddingAdmits (n : Nat) : Admits padding (.indexed n .unit) :=
  .indexed (.closure (.var rfl)) .one

theorem padTyped {g : Nat} {t : Term} (h : GTyped g [.star] orderCtx t answerType) :
    GTyped g [.star] orderCtx (padTerm t) answerType := by
  let r := focusAnswerGrade g
  let a := cnGraded g [.star]
  exact .app (.app (.var rfl (.arr r (.arr r r))) (.app (.var rfl (.arr (.arr a r) r)) (.lam a (.var rfl r)))) h

theorem padPure {t : Term} (h : Pure t) : Pure (padTerm t) :=
  .app (.app (.var _) (.app (.var _) (.lam (.var _)))) h

def paddedHistoryAddress (t : Aperture.Tree Nat) (n : Nat) : Address :=
  if valid t (unpack n) then .right (historyAddress (prefixTrace (unpack n))) else .left (.indexed n .unit)

theorem paddedHistoryBefore (t : Aperture.Tree Nat) (i j : Nat) :
    Address.before (paddedHistoryAddress t i) (paddedHistoryAddress t j)=earlier t i j := by
  cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
    simp [paddedHistoryAddress,earlier,hi,hj,Address.before,historyAddressBefore,prefixTraceBefore]

theorem paddedHistoryInjective (t : Aperture.Tree Nat) : Function.Injective (paddedHistoryAddress t) := by
  intro i j h
  cases hi : valid t (unpack i) <;> cases hj : valid t (unpack j) <;>
    simp [paddedHistoryAddress,hi,hj] at h
  · exact h
  · have e := prefixTraceInjective (historyAddress_injective h)
    simpa [pack_unpack] using congrArg pack e

noncomputable def fixedSource (g d : Nat) : NativeLongAsk.Term :=
  (proofReader (FiniteOrderAnalysis.TaggedPresentations.fixedPresent g d (g+2) (Nat.le_refl _)).toInput).term

theorem fixedSourceG (g d : Nat) : GTyped g [] [] (fixedSource g d) CN := by
  have h := proofReaderG (FiniteOrderAnalysis.TaggedPresentations.fixedPresent g d (g+2) (Nat.le_refl _)).toInput
  simpa [fixedSource] using h

theorem fixedSourceGWeak (g d : Nat) : GTyped g [.star] [] (fixedSource g d) CN := by
  have h := (fixedSourceG g d).tyRen id (Γk:=[.star]) (fun _ _ h=>by simp at h)
  simpa [tyRenId,Ty.ren_id] using h

/-- The padded history comparator embeds into exactly the ordinary
pure CPS source expression at the original finite kind grade. This
finite structural map is defined before any stage embedding. -/
theorem fixedClockSourceAddresses (g d : Nat) :
    ∃ tree : Aggregate.Tree (formation g) root,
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
  refine ⟨tree,?_⟩
  intro n
  change Admits (sourceValue a) _
  rw [eh]
  cases h : valid (Aperture.Graded.cap g d true) (unpack n) with
  | false=>simp [paddedHistoryAddress,h];exact .left (paddingAdmits n)
  | true =>
    obtain ⟨u,v,hu,hv⟩ := fixedClockPrefixSuspends g d (unpack n) h
    have hhist := historyAddressAdmitted hu hv (fixedSourceGWeak g d) hroot
    simpa [paddedHistoryAddress,h] using (Admits.right (b:=q) (a:=padding) ((sAdmitsExact _ _).mp hhist))

/-- Actual full aggregate stage domination of the literal padded
clock-history comparator. The chosen final embedding is host-level;
the direct source address map above is structural. -/
theorem fixedClockAggregateEmbedding (g d : Nat) :
    ∃ b p, (semanticAlgebra g).synth b b root=some p ∧
      ∃ f : Nat→Address, Function.Injective f ∧ (∀ n,Admits (potentialValue p) (f n)) ∧
        ∀ i j,Address.before (f i) (f j)=earlier (Aperture.Graded.cap g d true) i j := by
  obtain ⟨tree,ht⟩ := fixedClockSourceAddresses g d
  obtain ⟨b,p,hp,⟨e⟩⟩ := everyAddressOrderEmbeds tree
  let source : Nat→(sourceAddresses ((semanticAlgebra g).evaluateTree tree)).order.Carrier :=
    fun n=>⟨paddedHistoryAddress (Aperture.Graded.cap g d true) n,ht n⟩
  let f : Nat→Address := fun n=>(e.embed (source n)).val
  refine ⟨b,p,hp,f,?_,fun n=>(e.embed (source n)).property,?_⟩
  · intro i j hij
    exact paddedHistoryInjective _ (congrArg Subtype.val (e.injective _ _ (Subtype.ext hij)))
  · intro i j
    have h := e.exact (source i) (source j)
    change Address.before (f i) (f j)=true ↔ Address.before (paddedHistoryAddress _ i) (paddedHistoryAddress _ j)=true at h
    rw [paddedHistoryBefore] at h
    cases a : Address.before (f i) (f j) <;> cases c : earlier (Aperture.Graded.cap g d true) i j <;> simp_all

#print axioms fixedClockSourceAddresses
#print axioms fixedClockAggregateEmbedding
end NativeLongAsk.OrderSemantic