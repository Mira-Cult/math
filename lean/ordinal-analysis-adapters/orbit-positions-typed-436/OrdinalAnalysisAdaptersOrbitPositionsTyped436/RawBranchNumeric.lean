import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode uncode_code)

theorem rawConsCodeRep (i a t : Term) (j : Nat) (b s : RawTerm)
    (hi : NumRep j i) (ha : NumRep (code b) a) (ht : NumRep (code s) t) :
    NumRep (code (.cons j b s)) (rawConsTerm i a t) :=
  rawConsTermRep i a t j (code b) (code s) hi ha ht

theorem rawPrincipalRep (i a : Term) (j : Nat) (b : RawTerm)
    (hi : NumRep j i) (ha : NumRep (code b) a) :
    NumRep (code (principal j b)) (rawPrincipalTerm i a) :=
  rawConsCodeRep i a _ j b .zero hi ha (canonicalNumRep 0)

theorem repeatCodeExact (i : Nat) (a : RawTerm) (n : Nat) :
    repeatCode i (code a) n=code (repeatRaw i a n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [repeatCode,repeatRaw,ih,ParameterFreeReaders.Buchholz.code]

theorem chooseNumZero {n z s : Term} {a : Nat} (h : NumRep 0 n) (r : NumRep a z) :
    NumRep a (rawChooseLazy CN n z s) := by
  have e:=rawChooseLazyRun CN n z s h
  simp at e
  exact numRepPrefix e r

theorem chooseNumNonzero {n z s : Term} {k a : Nat} (h : NumRep k n) (hn : k≠0) (r : NumRep a s) :
    NumRep a (rawChooseLazy CN n z s) := by
  have e:=rawChooseLazyRun CN n z s h
  rw [ite_eq_right hn] at e
  exact numRepPrefix e r

theorem eqNumChoose {a b x y : Term} {i j r : Nat}
    (ha : NumRep i a) (hb : NumRep j b)
    (hx : i=j→NumRep r x) (hy : i≠j→NumRep r y) :
    NumRep r (rawEqIf CN a b x y) := by
  unfold rawEqIf
  by_cases e:i=j
  · exact chooseNumZero (by simpa [e] using rawEqZeroRep a b ha hb) (hx e)
  · exact chooseNumNonzero (by simpa [e] using rawEqZeroRep a b ha hb) (by decide : 1≠0) (hy e)

def codedBranchInput (k v : Nat) : BranchInput :=
  if k=0 then .num v else .high (uncode v)

def BranchValue {I : Index} (C : CoherentTags I) (a : RawTerm) (t : Term) : Prop :=
  ∀ k v kTerm vTerm, NumRep k kTerm→NumRep v vTerm→
    NumRep (code (branch C a (codedBranchInput k v))) (.app (.app t kTerm) vTerm)
def BranchRep {I : Index} (C : CoherentTags I) (a : RawTerm) (t : Term) : Prop :=
  AnswerRep (BranchValue C) a t

theorem BranchRep.apply {I : Index} {C : CoherentTags I} {a : RawTerm} {t : Term}
    (h : BranchRep C a t) : BranchValue C a t := by
  obtain ⟨u,hu,_,hr⟩:=h
  intro k v kt vt hk hv
  exact numRepPrefix (silentAppL (silentAppL hu kt) vt) (hr k v kt vt hk hv)

theorem branchHighRep {I : Index} {C : CoherentTags I} {a : RawTerm} {af x : Term} {z : RawTerm}
    (h : BranchValue C a af) (hz : NumRep (code z) x) :
    NumRep (code (branch C a (.high z))) (.app (.app af (NativeLongAsk.numeral 1)) x) := by
  simpa [codedBranchInput,uncode_code] using h 1 (code z) _ _ (canonicalNumRep 1) hz

theorem branchNumRep {I : Index} {C : CoherentTags I} {a : RawTerm} {af x : Term} {n : Nat}
    (h : BranchValue C a af) (hz : NumRep n x) :
    NumRep (code (branch C a (.num n))) (.app (.app af (NativeLongAsk.numeral 0)) x) := by
  simpa [codedBranchInput] using h 0 n _ _ (canonicalNumRep 0) hz

theorem rawDiagonalStepApply (μ af t : Term) (vt : Value t) :
    Silent (.app (rawDiagonalStep μ af) t)
      (rawPrincipalTerm μ (.app (.app af (NativeLongAsk.numeral 1)) t)) := by
  have e:=silentBeta CN (rawPrincipalTerm (μ.ren (·+1))
    (.app (.app (af.ren (·+1)) (NativeLongAsk.numeral 1)) (.var 0))) vt
  unfold Term.plug at e
  simp only [rawPrincipalTermSub,Term.sub,termSubRen,termSubId,canonicalNumeralSub] at e
  exact e

theorem rawDiagonalRep {I : Index} (C : CoherentTags I) (a : RawTerm)
    (i μ af bottom nv : Term) (j m n : Nat)
    (hi : NumRep j i) (hm : NumRep m μ) (hb : NumRep I.bottom bottom) (hn : NumRep n nv)
    (hf : BranchValue C a af) :
    NumRep (code (principal j (branch C a (.high (Nat.rec (unit I)
      (fun _ x=>principal m (branch C a (.high x))) n))))) (rawDiagonalTerm i μ af bottom nv) := by
  let F : Nat→RawTerm := fun n=>Nat.rec (unit I) (fun _ x=>principal m (branch C a (.high x))) n
  let start:=rawPrincipalTerm bottom (NativeLongAsk.numeral 0)
  have hstart:NumRep (code (F 0)) start:=rawPrincipalRep bottom _ I.bottom .zero hb (canonicalNumRep 0)
  obtain ⟨sv,hs,rs⟩:=hstart
  have iter : ∀ k, ∃ v, ValueIteration (rawDiagonalStep μ af) k sv v ∧ NumValue (code (F k)) v := by
    intro k
    induction k with
    | zero=>exact ⟨sv,.zero _ rs.1,rs⟩
    | succ k ih=>
      obtain ⟨v,hv,rv⟩:=ih
      have p:=rawPrincipalRep μ _ m (branch C a (.high (F k))) hm (branchHighRep hf ⟨v,.refl _,rv⟩)
      obtain ⟨w,hw,rw⟩:=p
      exact ⟨w,.succ hv (silentTrans (rawDiagonalStepApply μ af v rv.1) hw) rw.1,rw⟩
  obtain ⟨v,hv,rv⟩:=iter n
  have hiter:=numEliminateTerms hn CN (f:=rawDiagonalStep μ af) (x:=start) (.refl _) (.lam _ _) hs rs.1 hv
  have he:NumRep (code (F n)) (.app (.app (.spec nv CN) (rawDiagonalStep μ af)) start):=⟨v,hiter,rv⟩
  exact rawPrincipalRep i _ j (branch C a (.high (F n))) hi (branchHighRep hf he)

#print axioms rawDiagonalRep
end NativeLongAsk.IterativeCollapseTerms
