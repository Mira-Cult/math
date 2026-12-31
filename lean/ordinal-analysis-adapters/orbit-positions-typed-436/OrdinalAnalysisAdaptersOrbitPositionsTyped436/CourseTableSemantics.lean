import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericUtilitiesSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Bridge
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

def rawEqZero (x y : Term) : Term :=
  rawCompile (n:=2) (Ops.eqIf (.proj 0) (.proj 1) .zero (Ops.inc .zero))
    (.lam CN (NativeLongAsk.numeral 0)) (.lam CN (.lam CN (NativeLongAsk.numeral 0)))
    (Fin.cases x (fun _=>y))

theorem rawEqZeroRep (x y : Term) {a b : Nat} (hx : NumRep a x) (hy : NumRep b y) :
    NumRep (if a=b then 0 else 1) (rawEqZero x y) := by
  let p : Expr 2:=Ops.eqIf (.proj 0) (.proj 1) .zero (Ops.inc .zero)
  have h:=rawCompileRep p _ _ (fun _=>0) (fun _ _=>0) zeroMaskRawRep zeroCmpRawRep
    (Fin.cases x (fun _=>y)) (cons a (cons b Fin.elim0))
    (fun i=>Fin.cases hx (fun j=>Fin.cases hy (fun k=>Fin.elim0 k) j) i)
  have e:=evalSpecialize p (.zero : PR 1) (.zero : PR 2) (cons a (cons b Fin.elim0))
  simp only [p,Ops.specializeEq,Ops.specializeInc,specialize,Aperture.Code.runEq,Aperture.Code.runInc,
    PR.eval,cons,Fin.cases_zero] at e
  change (if a=b then 0 else 1) = eval p (fun _=>0) (fun _ _=>0) (cons a (cons b Fin.elim0)) at e
  rw [←e] at h
  exact h

theorem rawEqZeroSub (x y : Term) (s : Nat→Term) :
    (rawEqZero x y).sub s=rawEqZero (x.sub s) (y.sub s) := by
  unfold rawEqZero
  rw [rawCompileSub]
  simp only [Term.sub,canonicalNumeralSub]
  congr 1
  funext i
  exact Fin.cases rfl (fun _=>rfl) i

theorem rawChooseSub (A : Ty) (n z s : Term) (f : Nat→Term) :
    (rawChooseLazy A n z s).sub f=rawChooseLazy A (n.sub f) (z.sub f) (s.sub f) := by
  simp only [rawChooseLazy,rawThunkA,rawUnit,Term.sub,termSubLift]
  rfl

def rawCourseLookup (A : Ty) (step n old : Term) : Term :=
  .lam CN (rawChooseLazy A (rawEqZero (.var 0) (n.ren (·+1)))
    (.app (.app (step.ren (·+1)) (n.ren (·+1))) (old.ren (·+1)))
    (.app (old.ren (·+1)) (.var 0)))

theorem rawCourseLookupSub (A : Ty) (step n old : Term) (f : Nat→Term) :
    (rawCourseLookup A step n old).sub f=rawCourseLookup A (step.sub f) (n.sub f) (old.sub f) := by
  simp only [rawCourseLookup,Term.sub,rawChooseSub,rawEqZeroSub,termSubLift]
  rfl

def rawCourseStep (A : Ty) (step : Term) : Term :=
  let n:=pairFstTerm CN (.arr CN A) (.var 0)
  let old:=pairSndTerm CN (.arr CN A) (.var 0)
  .lam (PairType CN (.arr CN A)) (rawPair CN (.arr CN A)
    (rawSucc n) (rawCourseLookup A (step.ren (·+1)) n old))

theorem courseStepTerm (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (ha : Graded g Δ A .star) : (courseStep step ha).term=rawCourseStep A step.term := by
  unfold courseStep rawCourseStep courseIndex courseValues courseMk
  simp only [Tm.lam,Tm.app,Tm.var,Tm.weak,Tm.rename,Tm.spec,castTerm,project,chooseNumeral]
  rfl

theorem courseAtTerm (init : Tm g Δ Γ A) (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (n : Tm g Δ Γ CN) (ha : Graded g Δ A .star) :
    (courseAt init step n ha).term =
      .app (pairSndTerm CN (.arr CN A) (.app (.app (.spec (rawSucc n.term) (PairType CN (.arr CN A)))
        (rawCourseStep A step.term)) (rawPair CN (.arr CN A) (NativeLongAsk.numeral 0)
          (.lam CN (init.term.ren (·+1)))))) n.term := by
  unfold courseAt
  let initial := courseMk (cn 0) (Tm.lam (cnGraded _ _) (init.weak CN)) ha
  let table:=cnIter (cnSucc n) (courseG ha) (courseStep step ha) initial
  change Term.app (courseValues table ha).term n.term = _
  have e : (courseValues table ha).term=pairSndTerm CN (.arr CN A) table.term := by
    unfold courseValues project
    simp only [Tm.app,castTerm,Tm.spec]
    rfl
  rw [e]
  dsimp only [table]
  rw [cnIterTerm,cnSuccTerm,courseStepTerm]
  have h : initial.term=rawPair CN (.arr CN A) (NativeLongAsk.numeral 0)
      (.lam CN (init.term.ren (·+1))) := by
    dsimp only [initial,courseMk]
    change rawPair CN (.arr CN A) (cn 0 (g:=g) (Δ:=Δ) (Γ:=Γ)).term
      (.lam CN (init.term.ren (·+1))) = _
    rw [cnTerm]
  rw [h]
  rfl

theorem rawCourseStepApply (A : Ty) (step p : Term) (vp : Value p) :
    Silent (.app (rawCourseStep A step) p)
      (rawPair CN (.arr CN A) (rawSucc (pairFstTerm CN (.arr CN A) p))
        (rawCourseLookup A step (pairFstTerm CN (.arr CN A) p) (pairSndTerm CN (.arr CN A) p))) := by
  let n:=pairFstTerm CN (.arr CN A) (.var 0)
  let old:=pairSndTerm CN (.arr CN A) (.var 0)
  have h:=silentBeta (PairType CN (.arr CN A)) (rawPair CN (.arr CN A) (rawSucc n)
    (rawCourseLookup A (step.ren (·+1)) n old)) vp
  unfold Term.plug at h
  simp only [n,old,rawPairSub,rawSuccSub,rawCourseLookupSub,pairFstSub,pairSndSub,Term.sub] at h
  rw [termSubRen,termSubId] at h
  exact h

/-- The finite table represents only evaluated answers, with the
chosen branch evaluated under the actual selected CBV relation. -/
def AnswerRep {X : Type} (R : X→Term→Prop) (x : X) (t : Term) : Prop :=
  ∃ v, Silent t v ∧ Value v ∧ R x v

theorem answerPrefix {X : Type} {R : X→Term→Prop} {x : X} {t u : Term}
    (h : Silent t u) (r : AnswerRep R x u) : AnswerRep R x t := by
  obtain ⟨v,hv,hh,hr⟩:=r
  exact ⟨v,silentTrans h hv,hh,hr⟩

def LookupRep {X : Type} (R : X→Term→Prop) (f : Nat→X) (t : Term) : Prop :=
  ∀ i x, NumRep i x → AnswerRep R (f i) (.app t x)

theorem lookupPrefix {X : Type} {R : X→Term→Prop} {f : Nat→X} {t u : Term}
    (h : Silent t u) (r : LookupRep R f u) : LookupRep R f t := by
  intro i x hx
  exact answerPrefix (silentAppL h x) (r i x hx)

theorem rawCourseLookupRun {X : Type} {R : X→Term→Prop} {f : Nat→X}
    (A : Ty) (step n old : Term) (i : Nat) (ni : NumRep i n) (r : LookupRep R f old)
    (new : X) (hn : AnswerRep R new (.app (.app step n) old)) :
    LookupRep R (fun j=>if j=i then new else f j) (rawCourseLookup A step n old) := by
  intro j x hx
  obtain ⟨v,hv,vr⟩:=hx
  have ex : Silent (.app (rawCourseLookup A step n old) v)
      (rawChooseLazy A (rawEqZero v n) (.app (.app step n) old) (.app old v)) := by
    have e:=silentBeta CN (rawChooseLazy A (rawEqZero (.var 0) (n.ren (·+1)))
      (.app (.app (step.ren (·+1)) (n.ren (·+1))) (old.ren (·+1)))
      (.app (old.ren (·+1)) (.var 0))) vr.1
    unfold Term.plug at e
    simp only [rawChooseSub,rawEqZeroSub,Term.sub,termSubRen] at e
    simp only [termSubId] at e
    exact e
  have xv : NumRep j v := ⟨v,.refl _,vr⟩
  have hchoose:=rawChooseLazyRun A (rawEqZero v n) (.app (.app step n) old) (.app old v) (rawEqZeroRep v n xv ni)
  refine answerPrefix (silentAppR hv (.lam _ _)) (answerPrefix ex ?_)
  by_cases eq:j=i
  · simp [eq] at hchoose
    simpa [eq] using answerPrefix hchoose hn
  · simp [eq] at hchoose
    simpa [eq] using answerPrefix hchoose (r j v xv)

def CourseState {X : Type} (R : X→Term→Prop) (A : Ty) (i : Nat) (f : Nat→X) (p : Term) : Prop :=
  Value p ∧ NumRep i (pairFstTerm CN (.arr CN A) p) ∧ LookupRep R f (pairSndTerm CN (.arr CN A) p)

theorem courseStateMk {X : Type} {R : X→Term→Prop} {f : Nat→X} (A : Ty) (n old : Term)
    (i : Nat) (hn : NumRep i n) (ho : LookupRep R f old) (vn : Value n) (vo : Value old) :
    CourseState R A i f (rawPair CN (.arr CN A) n old) := by
  refine ⟨.gen _ _,?_,?_⟩
  · have h := rawPairUnroll CN (.arr CN A) n old CN
      (f:=.lam CN (.lam (.arr CN A) (.var 1))) (.lam _ _)
    exact numRepPrefix (silentTrans h (selectFst (.refl _) vn (.refl _) vo)) hn
  · have h := rawPairUnroll CN (.arr CN A) n old (.arr CN A)
      (f:=.lam CN (.lam (.arr CN A) (.var 0))) (.lam _ _)
    exact lookupPrefix (silentTrans h (selectSnd (.refl _) vn (.refl _) vo)) ho

theorem rawCourseIteration {X : Type} {R : X→Term→Prop}
    (A : Ty) (init step : Term) (base : X) (next : Nat→(Nat→X)→X)
    (hinit : AnswerRep R base init)
    (hstep : ∀ i f n old, NumRep i n→LookupRep R f old→AnswerRep R (next i f) (.app (.app step n) old)) :
    ∀ k, ∃ p, ValueIteration (rawCourseStep A step) k
      (rawPair CN (.arr CN A) (NativeLongAsk.numeral 0) (.lam CN (init.ren (·+1)))) p ∧
      CourseState R A k (Nat.rec (motive:=fun _=>Nat→X) (fun _=>base) (fun i f j=>if j=i then next i f else f j) k) p := by
  intro k
  induction k with
  | zero=>
    refine ⟨_,.zero _ (.gen _ _),courseStateMk A _ _ 0 (canonicalNumRep 0) ?_ (.gen _ _) (.lam _ _)⟩
    intro i x hx
    obtain ⟨v,hv,vr⟩:=hx
    have e:=silentBeta CN (init.ren (·+1)) vr.1
    rw [plugLift] at e
    exact answerPrefix (silentTrans (silentAppR hv (.lam _ _)) e) hinit
  | succ k ih=>
    obtain ⟨p,hp,h⟩:=ih
    let n:=pairFstTerm CN (.arr CN A) p
    let old:=pairSndTerm CN (.arr CN A) p
    let q:=rawPair CN (.arr CN A) (rawSucc n) (rawCourseLookup A step n old)
    refine ⟨q,.succ hp (rawCourseStepApply A step p h.1) (.gen _ _),?_⟩
    exact courseStateMk A _ _ (k+1) (rawSuccRep n h.2.1)
      (rawCourseLookupRun A step n old k h.2.1 h.2.2 _ (hstep _ _ _ _ h.2.1 h.2.2)) (.gen _ _) (.lam _ _)

theorem courseAtRep {X : Type} {R : X→Term→Prop}
    (init : Tm g Δ Γ A) (step : Tm g Δ Γ (arrows [CN,.arr CN A] A))
    (n : Tm g Δ Γ CN) (ha : Graded g Δ A .star) (k : Nat) (hn : NumRep k n.term)
    (base : X) (next : Nat→(Nat→X)→X)
    (hinit : AnswerRep R base init.term)
    (hstep : ∀ i f c old, NumRep i c→LookupRep R f old→AnswerRep R (next i f) (.app (.app step.term c) old)) :
    AnswerRep R ((Nat.rec (motive:=fun _=>Nat→X) (fun _=>base) (fun i f j=>if j=i then next i f else f j) (k+1)) k)
      (courseAt init step n ha).term := by
  rw [courseAtTerm]
  obtain ⟨p,hp,h⟩:=rawCourseIteration A init.term step.term base next hinit hstep (k+1)
  have e:=numEliminate (rawSuccRep n.term hn) (PairType CN (.arr CN A)) (.lam _ _) (.gen _ _) hp
  have ep : Silent (pairSndTerm CN (.arr CN A) _) (pairSndTerm CN (.arr CN A) p) :=
    silentAppL (silentSpec e _) _
  exact answerPrefix (silentAppL ep n.term) (h.2.2 k n.term hn)

#print axioms courseAtRep
#print axioms rawEqZeroRep
#print axioms rawChooseSub
#print axioms courseStepTerm
#print axioms courseAtTerm
#print axioms rawCourseStepApply
end NativeLongAsk.IterativeCollapseTerms
