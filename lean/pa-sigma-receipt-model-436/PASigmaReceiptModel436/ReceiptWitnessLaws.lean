import PASigmaReceiptModel436.UniformConstructors
import PASigmaReceiptModel436.ReceiptTemplate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

def shiftPR {k:Nat}(p:PR k):PR (k+1):=.comp p (fun i=>.proj i.succ)
theorem shiftPREval {k:Nat}(p:PR k)(z:M)(v:Fin k→M) :
    eval (shiftPR p) (Fin.cases z v)=eval p v := by
  unfold shiftPR
  rw [Equations.comp]
  congr 1
  funext j
  rw [Equations.proj,Fin.cases_succ]

/-- The actual receipt witness proposition at the *raw* formula code.
A syntax witness deliberately does not impose an environment equality. -/
def rawWitness {k:Nat}(truth:Bool)(f e:PR k):Relation k :=
  .ex (.and (.check (one checkPR (.proj 0)))
    (.and (eqF (one (mode I) (.proj 0)) (constant (if truth then 1 else 0)))
      (.and (eqF (one (form I) (.proj 0)) (shiftPR f))
        (if truth then eqF (one (env I) (.proj 0)) (shiftPR e) else eqF .zero .zero))))
def RawWitnessM (truth:Bool)(f e:M):Prop :=
  ∃ r:M,acceptedM r ∧ ⟦mode I,r⟧=lit (if truth then 1 else 0) ∧ ⟦form I,r⟧=f ∧ (truth=true→⟦env I,r⟧=e)

theorem rawWitnessExact (B:Nat→M→Prop){k:Nat}(truth:Bool)(f e:PR k)(v:Fin k→M):
    modelHolds B (rawWitness truth f e) v ↔ RawWitnessM truth (eval f v) (eval e v) := by
  unfold rawWitness RawWitnessM
  simp only [modelHolds,modelAnd,modelEx,eqModel,oneE,constE,Equations.proj,Fin.cases_zero,shiftPREval]
  apply exists_congr fun r=>?_
  cases truth <;> simp only [ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,modelHolds,modelAnd,eqModel,oneE,Equations.proj,Fin.cases_zero,shiftPREval,false_implies,true_implies,true_and,and_true,implies_true] 
  all_goals rfl

/-- Existential receipt introduction without exposing any receipt
constructor internals to the eventual source proof. -/
def exRaw {k:Nat}(x q:PR k):PR k :=
  Aperture.Code.pair (constant 4) (Aperture.Code.pair (constant 5) (Aperture.Code.pair x (Aperture.Code.pair (constant 4) q)))

def exWitnessRel : Relation 0 :=
  .all (.all (.all (.imp
    (.ex (rawWitness true (.proj 2) (.comp dynamicSetPR (args3 (.proj 3) (.proj 0) (.proj 1)))))
    (rawWitness true (exRaw (.proj 2) (.proj 1)) (.proj 0)))))

theorem exWitnessValid (B:Nat→M→Prop)(ind:FullInduction B):modelHolds B exWitnessRel Fin.elim0 := by
  unfold exWitnessRel
  simp only [modelHolds,modelEx,rawWitnessExact]
  intro x q e
  rintro ⟨v,a,aa,am,af,ae⟩
  have envEq : eval (.comp dynamicSetPR (args3 (.proj 3) (.proj 0) (.proj 1))) (Fin.cases v (Fin.cases e (Fin.cases q (Fin.cases x Fin.elim0)))) = setDyn x v e := by
    rw [Equations.comp]
    congr 1
    funext j
    refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun k=>k.elim0) i) l) j <;>
      simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
  have af':⟦form I,a⟧=q:=by rw [Equations.proj] at af;exact af
  have ae':⟦env I,a⟧=setDyn x v e:=by rw [←envEq];exact ae rfl
  let r:=exNodeM x v e a
  have ar:=admitExDyn B ind x v e a aa am ae'
  refine ⟨r,ar,?_,?_,?_⟩
  · unfold r exNodeM;rw [nodeMode];rfl
  · unfold r exNodeM exRaw
    rw [nodeForm,af']
    simp only [pairE,constE,Equations.proj]
    rfl
  · intro _;unfold r exNodeM;rw [nodeEnv,Equations.proj];rfl


def atomWitnessRel (l n:Bool):Relation 0 :=
  .all (.all (.all (.imp
    (.and (ltF .zero (one termHeightPR (.proj 2))) (.and
      (ltF .zero (one termHeightPR (.proj 1)))
      (atomTruthR l n (two termEvalPR (.proj 2) (.proj 0)) (two termEvalPR (.proj 1) (.proj 0)))))
    (rawWitness true (atomRaw l n (.proj 2) (.proj 1)) (.proj 0)))))
theorem atomWitnessValid (B:Nat→M→Prop)(l n:Bool):modelHolds B (atomWitnessRel l n) Fin.elim0 := by
  unfold atomWitnessRel
  simp only [modelHolds,modelAnd,ltModel,Equations.zero,oneE,Equations.proj,rawWitnessExact]
  intro t u e
  rintro ⟨ht,hu,h⟩
  let r:=atomNodeM l n t u e
  have h' : atomTruth l n (at2 termEvalPR t e) (at2 termEvalPR u e) := by
    cases l <;> cases n <;> simp only [atomTruthR,atomTruth,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,orRExact,ltModel,eqModel,twoE,Aperture.PRA.incE,Equations.proj] at * <;> exact h
  have ha:=admitAtomDyn l n t u e ht hu h'
  refine ⟨r,ha,?_,?_,?_⟩
  · unfold r atomNodeM;rw [nodeMode];rfl
  · unfold r atomNodeM
    rw [nodeForm]
    cases l <;> cases n <;> simp only [atomRawM,atomRaw,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  · intro _;unfold r atomNodeM;rw [nodeEnv];rfl


/-- Source-value variant of the atomic rule, allowing actual arithmetic
term proofs to supply the two graph values before using the original
atom truth test. -/
def atomValueWitnessRel (l n:Bool):Relation 0 :=
  .all (.all (.all (.all (.all (.imp
    (.and (ltF .zero (one termHeightPR (.proj 4))) (.and
      (ltF .zero (one termHeightPR (.proj 3))) (.and
      (eqF (two termEvalPR (.proj 4) (.proj 2)) (.proj 1)) (.and
      (eqF (two termEvalPR (.proj 3) (.proj 2)) (.proj 0))
      (atomTruthR l n (.proj 1) (.proj 0))))))
    (rawWitness true (atomRaw l n (.proj 4) (.proj 3)) (.proj 2)))))))

theorem atomValueWitnessValid (B:Nat→M→Prop)(l n:Bool):modelHolds B (atomValueWitnessRel l n) Fin.elim0 := by
  unfold atomValueWitnessRel
  simp only [modelHolds,modelAnd,ltModel,eqModel,Equations.zero,oneE,twoE,Equations.proj,rawWitnessExact]
  intro t u e z w
  rintro ⟨ht,hu,hz,hw,h⟩
  have ht':Z<ₚ at1 termHeightPR t:=ht
  have hu':Z<ₚ at1 termHeightPR u:=hu
  have h' : atomTruth l n (at2 termEvalPR t e) (at2 termEvalPR u e) := by
    have hz':at2 termEvalPR t e=z:=hz
    have hw':at2 termEvalPR u e=w:=hw
    rw [hz',hw']
    cases l <;> cases n <;> simp only [atomTruthR,atomTruth,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,orRExact,ltModel,eqModel,twoE,Aperture.PRA.incE,Equations.proj] at * <;> exact h
  let r:=atomNodeM l n t u e
  have ha:=admitAtomDyn l n t u e ht' hu' h'
  refine ⟨r,ha,?_,?_,?_⟩
  · unfold r atomNodeM;rw [nodeMode];rfl
  · unfold r atomNodeM
    rw [nodeForm]
    cases l <;> cases n <;> simp only [atomRawM,atomRaw,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  · intro _;unfold r atomNodeM;rw [nodeEnv];rfl

/-- For conjunction both branches require true receipts; for disjunction
one branch can use its supplied syntax witness. The choice of which
branch is genuine is made explicitly by the finite Boolean flag. -/
def binaryWitnessRel (disj side:Bool):Relation 0 :=
  .all (.all (.all (.imp
    (.and (rawWitness (if disj then side else true) (.proj 2) (.proj 0))
      (rawWitness (if disj then !side else true) (.proj 1) (.proj 0)))
    (rawWitness true (binRaw disj (.proj 2) (.proj 1)) (.proj 0)))))

theorem binaryWitnessValid (B:Nat→M→Prop)(disj side:Bool):modelHolds B (binaryWitnessRel disj side) Fin.elim0 := by
  unfold binaryWitnessRel
  simp only [modelHolds,modelAnd,rawWitnessExact,Equations.proj]
  intro f g e
  rintro ⟨⟨a,aa,am,af,ae⟩,⟨b,ba,bm,bf,be⟩⟩
  have amode : (if disj then (⟦mode I,a⟧=O ∧ ⟦env I,a⟧=e) ∨ (⟦mode I,b⟧=O ∧ ⟦env I,b⟧=e)
    else (⟦mode I,a⟧=O ∧ ⟦env I,a⟧=e) ∧ (⟦mode I,b⟧=O ∧ ⟦env I,b⟧=e)) := by
    cases disj <;> cases side <;> simp only [ite_true,ite_false,Bool.not_true,Bool.not_false] at *
    · exact ⟨⟨am,ae rfl⟩,⟨bm,be rfl⟩⟩
    · exact ⟨⟨am,ae rfl⟩,⟨bm,be rfl⟩⟩
    · exact .inr ⟨bm,be True.intro⟩
    · exact .inl ⟨am,ae True.intro⟩
  let r:=binNodeM disj e a b
  have ar:=admitBinSelective disj e a b aa ba amode
  have af':⟦form I,a⟧=f:=af
  have bf':⟦form I,b⟧=g:=bf
  refine ⟨r,ar,?_,?_,?_⟩
  · unfold r binNodeM;rw [nodeMode];rfl
  · unfold r binNodeM
    rw [nodeForm,af',bf']
    cases disj <;> simp only [binRawM,binRaw,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  · intro _;unfold r binNodeM;rw [nodeEnv];rfl

def allWitnessRel : Relation 0 :=
  .all (.all (.all (.all (.imp
    (.and (ltF .zero (one termHeightPR (.proj 2))) (.and
      (eqF (two varPR (.proj 2) (.proj 3)) .zero) (.and
      (rawWitness false (.proj 1) .zero)
      (.all (.imp (ltF (.proj 0) (two termEvalPR (.proj 3) (.proj 1)))
        (rawWitness true (.proj 2) (.comp dynamicSetPR (args3 (.proj 4) (.proj 0) (.proj 1)))))))))
    (rawWitness true (allRaw (.proj 3) (.proj 2) (.proj 1)) (.proj 0))))))

theorem allWitnessValid (B:Nat→M→Prop)(ind:FullInduction B):modelHolds B allWitnessRel Fin.elim0 := by
  unfold allWitnessRel
  simp only [modelHolds,modelAnd,ltModel,eqModel,Equations.zero,oneE,twoE,Equations.proj,rawWitnessExact]
  intro x b q e
  rintro ⟨ht,hfresh,⟨a,aa,am,af,ae⟩,each⟩
  have af':⟦form I,a⟧=q:=af
  have hchild (i:M)(hi:i<ₚ at2 termEvalPR b e) :
      ∃ r,at3 childReqDynPR i r (pairN x (pairN ⟦form I,a⟧ e))=O := by
    obtain ⟨r,ar,rm,rf,re⟩:=each i hi
    have envEq : eval (.comp dynamicSetPR (args3 (.proj 4) (.proj 0) (.proj 1))) (Fin.cases i (Fin.cases e (Fin.cases q (Fin.cases b (Fin.cases x Fin.elim0))))) = setDyn x i e := by
      rw [Equations.comp]
      congr 1
      funext j
      refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun m=>Fin.cases ?_ (fun k=>k.elim0) m) l) j <;>
        simp only [args3,args2,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl
    refine ⟨r,(childReqDynExact _ _ _ _ _).mpr ⟨ar,rm,?_,?_⟩⟩
    · rw [af'];exact rf
    · rw [←envEq];exact re rfl
  obtain ⟨rows,ok⟩:=collectAllDyn B ind x b a e ht hfresh aa hchild
  let r:=allNodeM x b a rows e
  refine ⟨r,ok,?_,?_,?_⟩
  · unfold r allNodeM;rw [nodeMode];rfl
  · unfold r allNodeM allRaw allRawM
    rw [nodeForm,af']
    simp only [pairE,constE,Equations.proj,Equations.zero]
    rfl
  · intro _;unfold r allNodeM;rw [nodeEnv];rfl


/-- Final source-level packing law. The raw witness property used in
the structural proof generates the exact fixed receiptFamily formula. -/
def rawFamily : Relation 1 :=
  .all (.ex (rawWitness true (one second (.proj 2))
    (packTwoPR (.proj 1) (.proj 0))))

def familyWitnessRel : Relation 0 :=
  .all (.imp (.and (.check (one formValidPR (.proj 0))) rawFamily) receiptFamily)

theorem rawFamilyExact (B:Nat→M→Prop)(f:M) :
    modelHolds B rawFamily (fun _=>f) ↔
      ∀ n:M, ∃ v:M, RawWitnessM true (Aperture.PRA.Packed.G f) (packTwoM n v) := by
  unfold rawFamily
  simp only [modelHolds,modelEx,rawWitnessExact,oneE,Equations.proj,packTwoExact]
  rfl

theorem familyWitnessValid (B:Nat→M→Prop):modelHolds B familyWitnessRel Fin.elim0 := by
  unfold familyWitnessRel
  simp only [modelHolds,modelAnd,oneE,Equations.proj]
  intro f
  rintro ⟨hf,h⟩
  have e:(Fin.cases f Fin.elim0 : Fin 1→M)=(fun _=>f):=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [e] at h ⊢
  apply (familyExact B f).mpr
  intro n
  obtain ⟨v,r,ar,rm,rf,re⟩:=(rawFamilyExact B f).mp h n
  refine ⟨pairN v r,(verifyDynamicExact _ _ _).mpr ⟨hf,?_,?_,?_⟩⟩
  · rw [sndPair];exact rm
  · rw [sndPair];exact rf
  · rw [sndPair,fstPair];exact ⟨re rfl,ar⟩
#print axioms familyWitnessValid
#print axioms atomWitnessValid
#print axioms binaryWitnessValid
#print axioms allWitnessValid
#print axioms exWitnessValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open _root_.PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
theorem exWitnessDerives : Derives (L2Logic.PAOnly.erase (exWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B ind=>exWitnessValid B ind)
theorem atomWitnessDerives (l n:Bool) : Derives (L2Logic.PAOnly.erase ((atomWitnessRel l n).compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>atomWitnessValid B l n)
theorem binaryWitnessDerives (d s:Bool) : Derives (L2Logic.PAOnly.erase ((binaryWitnessRel d s).compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>binaryWitnessValid B d s)
theorem allWitnessDerives : Derives (L2Logic.PAOnly.erase (allWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B ind=>allWitnessValid B ind)
#print axioms atomWitnessDerives
#print axioms binaryWitnessDerives
#print axioms allWitnessDerives
theorem familyWitnessDerives : Derives (L2Logic.PAOnly.erase (familyWitnessRel.compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>familyWitnessValid B)
#print axioms familyWitnessDerives
theorem atomValueWitnessDerives (l n:Bool) : Derives (L2Logic.PAOnly.erase ((atomValueWitnessRel l n).compile Fin.elim0)) :=
  closedRelationDerives _ (fun _ _ _ B _=>atomValueWitnessValid B l n)
#print axioms atomValueWitnessDerives
#print axioms exWitnessDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt
