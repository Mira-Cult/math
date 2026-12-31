import OrdinalAnalysisAdaptersAggregate436.PurePrimitiveSyntax
import OrdinalAnalysisAdaptersAggregate436.PrimitiveRelation
import OrdinalAnalysisAdaptersAggregate436.Generation
import OrdinalAnalysisAdaptersAggregate436.ErasedSubstitutionAdmission
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeSelectedSemantics
open OrderGradedTyping OrderPotential OrderFormation Aperture.Bridge OrdinalAnalysis
open NativeQuery.NativeAnnotationErasure NativeLongAsk.OrderTraversalShape
open NativeLazyReceipt

/-- Literal pure binary primitive recursion with the fixed numerical
parameter installed and the current Church numeral bound at slot zero.
No query term or historical reader is used in this construction. -/
def binaryPRAt (p : PR 2) (c : Nat) : Term :=
  rawPR p (Fin.cases (NativeLongAsk.numeral c) (Fin.cases (.var 0) Fin.elim0))

def switchBody (p : PR 2) (c : Nat) (t : Term) : Term :=
  .app (.app (.var 3) (orderIfZero I (binaryPRAt p c) (.var 1) (t.ren (·+1)))) (.var 2)
def switchSum (p : PR 2) (c : Nat) (t : Term) : Term :=
  .app (.var 5) (.lam CN (switchBody p c t))

theorem rootIGraded (g : Nat) : Graded g [.star] I .star := .var rfl (allowedStar g)

theorem switchG {g : Nat} {t : Term} (ht : GTyped g [.star] primitiveContext t I)
    (p : PR 2) (c : Nat) : GTyped g [.star] primitiveContext (switchSum p c t) I := by
  have hI:=rootIGraded g
  have hCN:=cnGraded g [.star]
  have hc : GTyped g [.star] (CN::primitiveContext) (binaryPRAt p c) CN := by
    apply rawPRG
    intro i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact OrderTraversal.numeralG _ _ _ _
    · exact .var rfl hCN
  exact .app (.var rfl (.arr (.arr hCN hI) hI)) (.lam hCN (.app (.app (.var rfl (.arr hI (.arr hI hI)))
    (orderIfG hI hc (.var rfl hI) (ht.weakTerm CN))) (.var rfl hI)))

theorem switchPure {t : Term} (ht : Pure t) (p : PR 2) (c : Nat) :
    Pure (switchSum p c t) := by
  have hc : Pure (binaryPRAt p c) := by
    apply rawPRPure
    intro i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact numeralIsPure _
    · exact .var _
  exact .app (.var _) (.lam (.app (.app (.var _) (orderIfPure I hc (.var _) (ht.ren _))) (.var _)))

def switchPlug (p : PR 2) (c n : Nat) (t : Term) : Term :=
  .app (.app (.var 2) (orderIfZero I (rawPR p (Fin.cases (NativeLongAsk.numeral c)
    (Fin.cases (NativeLongAsk.numeral n) Fin.elim0))) (.var 0) t)) (.var 1)

theorem orderIfSub (I : Ty) (x y z : Term) (σ : Nat→Term) :
    (orderIfZero I x y z).sub σ=orderIfZero I (x.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [orderIfZero,Term.sub,rawThunkSub,termSubLift,canonicalNumeralSub]

theorem switchPlugExact (p : PR 2) (c n : Nat) (t : Term) :
    (switchBody p c t).plug (NativeLongAsk.numeral n)=switchPlug p c n t := by
  let σ : Nat→Term := fun |0=>NativeLongAsk.numeral n | i+1=>.var i
  have hcount : (binaryPRAt p c).sub σ=rawPR p (Fin.cases (NativeLongAsk.numeral c)
      (Fin.cases (NativeLongAsk.numeral n) Fin.elim0)) := by
    rw [binaryPRAt,rawPRSub]
    apply congrArg (rawPR p)
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact canonicalNumeralSub _ _
    · rfl
  have ht : (t.ren (·+1)).sub σ=t:=plugLift _ _
  change (switchBody p c t).sub σ=_
  unfold switchBody switchPlug
  simp only [Term.sub,orderIfSub,hcount,ht]
  rfl

theorem orderIfShape (I : Ty) (x y z : Term) : shape (orderIfZero I x y z)=shape (rawIfZero x y z) := by
  rfl

theorem eraseSilent {t u : Term} (h : Silent t u) : S.Silent (shape t) (shape u) := by
  induction h with
  | refl=>exact .refl _
  | step h _ ih=>exact .next (NativeLongAsk.OrderCPS.eraseSelected h) ih

theorem switchConditionalStep (p : PR 2) (c n : Nat) (t : Term) :
    S.Silent (shape (orderIfZero I (rawPR p (Fin.cases (NativeLongAsk.numeral c)
      (Fin.cases (NativeLongAsk.numeral n) Fin.elim0))) (.var 0) t))
      (shape (if test p c n=0 then .var 0 else t)) := by
  rw [orderIfShape]
  apply eraseSilent
  apply rawIfZeroRun
  apply rawPRRep
  intro i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
  · exact canonicalNumRep _
  · exact canonicalNumRep _
theorem numeralBodyClosed (n : Nat) : S.ClosedAt 0 (shape (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (NativeLongAsk.iterateBody n)))) := by
  change S.ClosedAt 2 (shape (NativeLongAsk.iterateBody n))
  induction n with
  | zero=>exact (by decide : 0<2)
  | succ n ih=>exact ⟨(by decide : 1<2),ih⟩

theorem numeralEnvRelation (n : Nat) (e : List SValue) :
    SValRel (eraseVal (OrderSemantic.numeral n))
      (.poly (shape (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (NativeLongAsk.iterateBody n)))) e) := by
  let B := shape (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (NativeLongAsk.iterateBody n)))
  let σ : Nat→NativeQuery.NativeAnnotationErasure.Shape := fun i=>.var (i+e.length)
  have he : B.sub σ=B:=S.subClosedZero (numeralBodyClosed n) σ
  change SValRel (.poly B []) (.poly B e)
  have h : SValRel (.poly B []) (.poly (B.sub σ) e) := by
    apply SValRel.poly σ
    · intro i;exact .var _
    · intro i
      change false=(e[i+e.length]?).isSome
      rw [List.getElem?_eq_none (by omega)]
      rfl
    · intro i v w h
      simp at h
  rw [he] at h
  exact h

theorem numeralPlugEnv (n : Nat) (e : List SValue) :
    EnvSub (fun |0=>shape (NativeLongAsk.numeral n) | i+1=>.var i)
      (eraseVal (OrderSemantic.numeral n)::e) e := by
  apply EnvSub.ofLookup
  · intro i;cases i with | zero=>exact .gen _ | succ i=>exact .var _
  · intro i
    cases i with
    | zero=>exact .some (numeralEnvRelation n e)
    | succ i=>exact (EnvSub.identity e).lookup i

def switchGenerator (p : PR 2) (c : Nat) (t : Term) : Value :=
  .closure (switchBody p c t) primitiveEnv

theorem switchEval (p : PR 2) (c : Nat) (t : Term) :
    Eval (switchSum p c t) primitiveEnv (.indexed (switchGenerator p c t)) :=
  .app (.var rfl) (.lam _ _ _) (.sum _)

theorem switchBranch {t : Term} {v : Value} (hv : Eval t primitiveEnv v)
    (p : PR 2) (c n : Nat) :
    ∃ w,SRun (.app (eraseVal (switchGenerator p c t)) (eraseVal (OrderSemantic.numeral n))) w ∧
      SValRel w (.add (if test p c n=0 then .zero else eraseVal v) .one) := by
  let e:=eraseEnv primitiveEnv
  let b:=if test p c n=0 then SValue.zero else eraseVal v
  have hchoose : SRun (.eval (shape (if test p c n=0 then Term.var 0 else t)) e) b := by
    by_cases h:test p c n=0
    · simp only [h,ite_true,b,shape]
      exact .var rfl
    · simp only [h,ite_false,b]
      exact hv.erases
  obtain ⟨w,hw,hr⟩ := hchoose.silentBackward (switchConditionalStep p c n t)
  have hplug : SRun (.eval (shape (switchPlug p c n t)) e) (.add w .one) :=
    .app (.app (.var rfl) hw (.plus _)) (.var rfl) (.plusLeft _ _)
  have hp : shape (switchPlug p c n t)=S.plug (shape (switchBody p c t)) (shape (NativeLongAsk.numeral n)) := by
    rw [←switchPlugExact,Term.plug,shapeSub,S.plug]
    congr
    funext i; cases i <;> rfl
  rw [hp] at hplug
  obtain ⟨u,hu,hrel⟩:=hplug.evalSubBackward (numeralPlugEnv n e)
  exact ⟨u,.closure hu,.trans hrel (.add hr (.refl _))⟩

def SwitchPosition (p : PR 2) (c : Nat) (v : Value) (a : Address) : Prop :=
  (∃ n,a=.indexed n (.right .unit)) ∨
  (∃ n z,a=.indexed n (.left z) ∧ test p c n≠0 ∧ Admits v z)

theorem switchAdmits {t : Term} {v : Value} (hv : Eval t primitiveEnv v)
    (p : PR 2) (c : Nat) (a : Address) :
    Admits (.indexed (switchGenerator p c t)) a ↔ SwitchPosition p c v a := by
  rw [←sAdmitsExact]
  change SAdmits (.indexed (eraseVal (switchGenerator p c t))) a ↔ _
  constructor
  · intro ha
    cases ha with
    | @indexed f w n u hw hu =>
      obtain ⟨r,hr,he⟩:=switchBranch hv p c n
      have eq := SRun.unique hw hr
      subst r
      have hu' := (he.admitsIff u).mp hu
      cases hu' with
      | right h=>cases h;exact .inl ⟨n,rfl⟩
      | left h =>
        by_cases hn:test p c n=0
        · simp [hn] at h
          cases h
        · exact .inr ⟨n,_,rfl,hn,(sAdmitsExact _ _).mp (by simpa [hn] using h)⟩
  · rintro (⟨n,rfl⟩|⟨n,z,rfl,hn,hz⟩)
    · obtain ⟨r,hr,he⟩:=switchBranch hv p c n
      exact .indexed hr ((he.admitsIff _).mpr (.right .one))
    · obtain ⟨r,hr,he⟩:=switchBranch hv p c n
      apply SAdmits.indexed hr
      apply (he.admitsIff _).mpr
      exact .left (by simpa [hn] using hz.erases)

#print axioms switchAdmits
#print axioms switchBranch
#print axioms switchG
#print axioms switchPure
#print axioms switchPlugExact
#print axioms switchConditionalStep
end NativeLongAsk.OrderSemantic
