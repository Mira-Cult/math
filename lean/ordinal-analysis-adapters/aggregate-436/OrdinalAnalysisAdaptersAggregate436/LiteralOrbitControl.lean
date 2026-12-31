import OrdinalAnalysisAdaptersAggregate436.PureSwitchSum
import OrdinalAnalysisAdaptersAggregate436.OrbitMacro
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeSelectedSemantics
open OrderGradedTyping OrderPotential OrderFormation Aperture.Bridge OrdinalAnalysis
open NativeQuery.NativeAnnotationErasure NativeLongAsk.OrderTraversalShape
open NativeLazyReceipt

/-- A literal instance of the ordinary Orbit macro: state=Church number,
seed=zero, next=successor, observation=bounded numerical test. -/
def orbitObserver (p : PR 2) (c : Nat) (t : Term) : Term :=
  .lam CN (orderIfZero I (binaryPRAt p c) (.var 1) (t.ren (·+1)))
def orbitStep : Term := .lam CN (rawSucc (.var 0))
def orbitCounter (n : Term) : Term := .app (.app (.spec n CN) orbitStep) (NativeLongAsk.numeral 0)
def orbitControlBody (p : PR 2) (c : Nat) (t : Term) : Term :=
  .app (.app (.var 3) (.app ((orbitObserver p c t).ren (·+1))
    (.app (.app (.spec (.var 0) CN) (orbitStep.ren (·+1))) ((NativeLongAsk.numeral 0).ren (·+1))))) (.var 2)
def orbitControl (p : PR 2) (c : Nat) (t : Term) : Term :=
  .app (.var 5) (.lam CN (orbitControlBody p c t))
def orbitControlInstall (p : PR 2) (c : Nat) (t : Term) : Nat→Term :=
  fun | 0=>NativeLongAsk.numeral 0 |1=>orbitStep |2=>orbitObserver p c t |3=>.var 2 |4=>.var 1 |5=>.var 5 |i+6=>.var i

theorem orbitControlExact (p : PR 2) (c : Nat) (t : Term) :
    (orbitMacro CN).sub (orbitControlInstall p c t)=orbitControl p c t := rfl

theorem orbitObserverG {g : Nat} {t : Term} (ht : GTyped g [.star] primitiveContext t I)
    (p : PR 2) (c : Nat) : GTyped g [.star] primitiveContext (orbitObserver p c t) (.arr CN I) := by
  have hI:=rootIGraded g
  have hCN:=cnGraded g [.star]
  have hq : GTyped g [.star] (CN::primitiveContext) (binaryPRAt p c) CN := by
    apply rawPRG
    intro i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact OrderTraversal.numeralG _ _ _ _
    · exact .var rfl hCN
  exact .lam hCN (orderIfG hI hq (.var rfl hI) (ht.weakTerm CN))

theorem orbitStepG (g : Nat) (Γ : List Ty) : GTyped g [.star] Γ orbitStep (.arr CN CN) :=
  .lam (cnGraded _ _) (rawSuccG (.var rfl (cnGraded _ _)))
theorem orbitControlG {g : Nat} {t : Term} (ht : GTyped g [.star] primitiveContext t I)
    (p : PR 2) (c : Nat) : GTyped g [.star] primitiveContext (orbitControl p c t) I := by
  have hI:=rootIGraded g
  have hCN:=cnGraded g [.star]
  exact .app (.var rfl (.arr (.arr hCN hI) hI)) (.lam hCN (.app
    (.app (.var rfl (.arr hI (.arr hI hI))) (.app ((orbitObserverG ht p c).weakTerm CN)
      (.app (.app (.spec (.var rfl hCN) hCN) ((orbitStepG g primitiveContext).weakTerm CN))
        ((OrderTraversal.numeralG g [.star] primitiveContext 0).weakTerm CN)))) (.var rfl hI)))

theorem orbitObserverPure {t : Term} (ht : Pure t) (p : PR 2) (c : Nat) :
    Pure (orbitObserver p c t) := by
  have hc : Pure (binaryPRAt p c) := by
    apply rawPRPure
    intro i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact numeralIsPure _
    · exact .var _
  exact .lam (orderIfPure I hc (.var _) (ht.ren _))
theorem orbitStepPure : Pure orbitStep := .lam (rawSuccPure (.var _))
theorem orbitControlPure {t : Term} (ht : Pure t) (p : PR 2) (c : Nat) :
    Pure (orbitControl p c t) :=
  .app (.var _) (.lam (.app (.app (.var _) (.app ((orbitObserverPure ht p c).ren _)
    (.app (.app (.spec (.var _)) (orbitStepPure.ren _)) ((numeralIsPure 0).ren _)))) (.var _)))

def counterValue : Nat→Term
  | 0=>NativeLongAsk.numeral 0
  | n+1=>rawSucc (counterValue n)

theorem counterNumValue (n : Nat) : NumValue n (counterValue n) := by
  induction n with
  | zero=>exact canonicalNumValue _
  | succ n ih=>
    have h := rawSuccRep (counterValue n) (show NumRep n (counterValue n) from ⟨_,.refl _,ih⟩)
    obtain ⟨v,hv,hnum⟩:=h
    have e:=silentValueSelf hv (.gen _ _)
    rw [←e] at hnum
    exact hnum

theorem counterIteration (n : Nat) : ValueIteration orbitStep n (NativeLongAsk.numeral 0) (counterValue n) := by
  induction n with
  | zero=>exact .zero _ (.gen _ _)
  | succ n ih=>
    have h:=silentBeta CN (rawSucc (.var 0)) (counterNumValue n).1
    have e : (rawSucc (.var 0)).plug (counterValue n)=rawSucc (counterValue n) := by
      unfold Term.plug
      rw [rawSuccSub]
      rfl
    rw [e] at h
    exact .succ ih h (counterNumValue (n+1)).1

theorem counterRep (n : Nat) : NumRep n (orbitCounter (NativeLongAsk.numeral n)) :=
  ⟨_,numEliminate (canonicalNumRep n) CN (.lam _ _) (.gen _ _) (counterIteration n),counterNumValue n⟩

theorem orbitObserverPlug (p : PR 2) (c : Nat) (t v : Term) :
    (orderIfZero I (binaryPRAt p c) (.var 1) (t.ren (·+1))).plug v=
      orderIfZero I (rawPR p (Fin.cases (NativeLongAsk.numeral c) (Fin.cases v Fin.elim0))) (.var 0) t := by
  let σ : Nat→Term := fun |0=>v |i+1=>.var i
  have hcount : (binaryPRAt p c).sub σ=rawPR p (Fin.cases (NativeLongAsk.numeral c) (Fin.cases v Fin.elim0)) := by
    rw [binaryPRAt,rawPRSub]
    apply congrArg (rawPR p)
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact canonicalNumeralSub _ _
    · rfl
  have ht : (t.ren (·+1)).sub σ=t:=plugLift _ _
  change (orderIfZero I (binaryPRAt p c) (.var 1) (t.ren (·+1))).sub σ=_
  simp only [orderIfSub,hcount,ht]
  rfl

theorem orbitControlPlug (p : PR 2) (c n : Nat) (t : Term) :
    (orbitControlBody p c t).plug (NativeLongAsk.numeral n)=
      .app (.app (.var 2) (.app (orbitObserver p c t) (orbitCounter (NativeLongAsk.numeral n)))) (.var 1) := by
  let σ : Nat→Term := fun |0=>NativeLongAsk.numeral n |i+1=>.var i
  have h₁ : ((orbitObserver p c t).ren (·+1)).sub σ=orbitObserver p c t:=plugLift _ _
  have h₂ : (orbitStep.ren (·+1)).sub σ=orbitStep:=plugLift _ _
  have h₃ : ((NativeLongAsk.numeral 0).ren (·+1)).sub σ=NativeLongAsk.numeral 0:=plugLift _ _
  change (orbitControlBody p c t).sub σ=_
  simp only [orbitControlBody,Term.sub,h₁,h₂,h₃,orbitCounter]
  rfl

theorem orbitConditionalStep (p : PR 2) (c n : Nat) (t : Term) :
    S.Silent (shape (.app (orbitObserver p c t) (orbitCounter (NativeLongAsk.numeral n))))
      (shape (if test p c n=0 then Term.var 0 else t)) := by
  obtain ⟨v,hv,hn⟩:=counterRep n
  apply S.Silent.trans (eraseSilent (silentAppR (f:=orbitObserver p c t) hv (.lam _ _)))
  have hk := silentBeta CN (orderIfZero I (binaryPRAt p c) (.var 1) (t.ren (·+1))) hn.1
  rw [orbitObserverPlug] at hk
  apply S.Silent.trans (eraseSilent hk)
  have hc : NumRep (test p c n) (rawPR p (Fin.cases (NativeLongAsk.numeral c) (Fin.cases v Fin.elim0))) := by
    apply rawPRRep
    intro i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>k.elim0) j) i
    · exact canonicalNumRep _
    · exact ⟨v,.refl _,hn⟩
  -- exact typed order conditional differs only in erased annotations
  rw [orderIfShape]
  exact eraseSilent (rawIfZeroRun hc)

def orbitControlGenerator (p : PR 2) (c : Nat) (t : Term) : Value :=
  .closure (orbitControlBody p c t) primitiveEnv

theorem orbitControlEval (p : PR 2) (c : Nat) (t : Term) :
    Eval (orbitControl p c t) primitiveEnv (.indexed (orbitControlGenerator p c t)) :=
  .app (.var rfl) (.lam _ _ _) (.sum _)

theorem orbitControlBranch {t : Term} {v : Value} (hv : Eval t primitiveEnv v)
    (p : PR 2) (c n : Nat) :
    ∃ w,SRun (.app (eraseVal (orbitControlGenerator p c t)) (eraseVal (OrderSemantic.numeral n))) w ∧
      SValRel w (.add (if test p c n=0 then .zero else eraseVal v) .one) := by
  let e:=eraseEnv primitiveEnv
  let b:=if test p c n=0 then SValue.zero else eraseVal v
  have hchoose : SRun (.eval (shape (if test p c n=0 then Term.var 0 else t)) e) b := by
    by_cases h:test p c n=0
    · simp only [h,ite_true,b,shape]
      exact .var rfl
    · simp only [h,ite_false,b]
      exact hv.erases
  obtain ⟨w,hw,hr⟩ := hchoose.silentBackward (orbitConditionalStep p c n t)
  let plugTerm := Term.app (.app (.var 2) (.app (orbitObserver p c t) (orbitCounter (NativeLongAsk.numeral n)))) (.var 1)
  have hplug : SRun (.eval (shape plugTerm) e) (.add w .one) :=
    .app (.app (.var rfl) hw (.plus _)) (.var rfl) (.plusLeft _ _)
  have hp : shape plugTerm=S.plug (shape (orbitControlBody p c t)) (shape (NativeLongAsk.numeral n)) := by
    rw [show plugTerm=(orbitControlBody p c t).plug (NativeLongAsk.numeral n) from (orbitControlPlug p c n t).symm,Term.plug,shapeSub,S.plug]
    congr
    funext i; cases i <;> rfl
  rw [hp] at hplug
  obtain ⟨u,hu,hrel⟩:=hplug.evalSubBackward (numeralPlugEnv n e)
  exact ⟨u,.closure hu,.trans hrel (.add hr (.refl _))⟩

theorem orbitControlAdmits {t : Term} {v : Value} (hv : Eval t primitiveEnv v)
    (p : PR 2) (c : Nat) (a : Address) :
    Admits (.indexed (orbitControlGenerator p c t)) a ↔ SwitchPosition p c v a := by
  rw [←sAdmitsExact]
  change SAdmits (.indexed (eraseVal (orbitControlGenerator p c t))) a ↔ _
  constructor
  · intro ha
    cases ha with
    | @indexed f w n u hw hu =>
      obtain ⟨r,hr,he⟩:=orbitControlBranch hv p c n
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
    · obtain ⟨r,hr,he⟩:=orbitControlBranch hv p c n
      exact .indexed hr ((he.admitsIff _).mpr (.right .one))
    · obtain ⟨r,hr,he⟩:=orbitControlBranch hv p c n
      apply SAdmits.indexed hr
      apply (he.admitsIff _).mpr
      exact .left (by simpa [hn] using hz.erases)

#print axioms orbitControlAdmits
#print axioms orbitControlExact
#print axioms orbitControlG
#print axioms orbitControlPure
#print axioms counterRep
#print axioms orbitConditionalStep
end NativeLongAsk.OrderSemantic
