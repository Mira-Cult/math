import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphRelation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open L2Logic.Arithmetized
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
local notation "⟦" f "," n "⟧" => at1 f n
def ltG {n:Nat}(a b:Arg n):GraphMacro n:=twoG (ltIf (.proj 0) (.proj 1) (constant 1) (constant 0)) a b (.succ .zero)
def eqG {n:Nat}(a b:Arg n):GraphMacro n:=oneG (.proj 0) a b
theorem holdsLt {n:Nat}(a b:Arg n)(xs:Fin n→M):holds (ltG a b) xs ↔ a.val xs<ₚ b.val xs := by
  rw [ltG,holdsTwo,Arg.val,Arg.val]
  have h:=ltModel (fun _ _=>False) (.proj (0:Fin 2)) (.proj 1) (push (a.val xs) (push (b.val xs) Fin.elim0))
  change at2 _ _ _ = O ↔ _
  rw [ltF,modelHolds,Equations.proj,Equations.proj] at h
  exact h
theorem holdsEq {n:Nat}(a b:Arg n)(xs:Fin n→M):holds (eqG a b) xs ↔ a.val xs=b.val xs := by
  rw [eqG,holdsOne,at1,Equations.proj]
  rfl
def atomTruthG {n:Nat}(l neg:Bool)(a b:Arg n):GraphMacro n :=
  if l then if neg then ltG b (.succ a) else ltG a b else if neg then .imp (.neg (ltG a b)) (ltG b a) else eqG a b
theorem atomTruthGExact {n:Nat}(l neg:Bool)(a b:Arg n)(xs:Fin n→M):holds (atomTruthG l neg a b) xs ↔ atomTruth l neg (a.val xs) (b.val xs) := by
  cases l <;> cases neg <;> simp [atomTruthG,atomTruth,holds,holdsEq,holdsLt,Arg.val]
  classical
  by_cases h:a.val xs<ₚ b.val xs <;> simp [h]
def positiveHeightG {n:Nat}(t:Arg n):GraphMacro n := oneG (ltIf .zero (one termHeightPR (.proj 0)) (constant 1) (constant 0)) t (.succ .zero)
theorem heightGExact {n:Nat}(t:Arg n)(xs:Fin n→M):holds (positiveHeightG t) xs ↔ Z<ₚ at1 termHeightPR (t.val xs) := by
  rw [positiveHeightG,holdsOne,Arg.val,Arg.val]
  have h:=ltModel (fun _ _=>False) (.zero:PR 1) (one termHeightPR (.proj 0)) (push (t.val xs) Fin.elim0)
  change at1 _ _ = O ↔ _
  simpa only [modelHolds,ltF,at1,Equations.zero,oneE,Equations.proj,push,Fin.cases_zero] using h
def atomDirectBody (l neg:Bool):GraphMacro 6 := (.imp
  (andG (twoG (atomRaw l neg (.proj 0) (.proj 1)) (v 0) (v 1) (v 5))
    (andG (positiveHeightG (v 0)) (andG (positiveHeightG (v 1))
      (andG (termDirect (v 0) (v 2) (v 3)) (andG (termDirect (v 1) (v 2) (v 4))
        (atomTruthG l neg (v 3) (v 4)))))))
  (rawDirect true (v 5) (v 2)))
def atomDirectLaw (l neg:Bool):GraphMacro 0 := closeG 6 (atomDirectBody l neg)
theorem atomDirectValid (l neg:Bool):holds (M:=M) (atomDirectLaw l neg) Fin.elim0 := by
  rw [atomDirectLaw,closeHolds,atomDirectBody]
  simp only [holds,holdsAnd,holdsTwo,heightGExact,termDirect,atomTruthGExact,rawDirectExact,Arg.val]
  intro xs
  rintro ⟨hp,ht,hu,hz,hw,h⟩
  let r:=atomNodeM l neg (xs 0) (xs 1) (xs 2)
  have hh:atomTruth l neg (at2 termEvalPR (xs 0) (xs 2)) (at2 termEvalPR (xs 1) (xs 2)):=by rw [hz,hw];exact h
  refine ⟨r,admitAtomDyn l neg _ _ _ ht hu hh,?_,?_,?_⟩
  · unfold r atomNodeM;rw [nodeMode];rfl
  · unfold r atomNodeM;rw [nodeForm,←hp]
    cases l <;> cases neg <;> simp only [atomRawM,atomRaw,at2,pairE,constE,Equations.proj,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false] <;> rfl
  · intro _;unfold r atomNodeM;rw [nodeEnv]
def allDirectBody :GraphMacro 6 := (.imp
  (andG (threeG (allRaw (.proj 0) (.proj 1) (.proj 2)) (v 0) (v 1) (v 2) (v 5))
    (andG (positiveHeightG (v 1)) (andG (twoG varPR (v 1) (v 0) .zero)
      (andG (termDirect (v 1) (v 3) (v 4)) (andG (rawDirect false (v 2) .zero)
        (.all (.imp (ltG (v 0) (v 5))
          (exG (andG (updateDirect (v 2) (v 1) (v 5) (v 0)) (rawDirect true (v 4) (v 0)))))))))))
  (rawDirect true (v 5) (v 3)))
def allDirectLaw :GraphMacro 0 := closeG 6 (allDirectBody )
-- outer x,b,q,e,limit,parent; inner i; witness e' shifts by one again.
theorem allDirectValid (B:Nat→M→Prop)(ind:FullInduction B):holds (M:=M) allDirectLaw Fin.elim0 := by
  rw [allDirectLaw,closeHolds,allDirectBody]
  simp only [holds,holdsAnd,holdsThree,holdsTwo,heightGExact,termDirect,rawDirectExact,holdsLt,holdsEx,updateDirect,Arg.val]
  intro xs
  rintro ⟨hp,ht,hfresh,hlimit,⟨a,aa,am,af,ae⟩,each⟩
  have hchild (i:M)(hi:i<ₚ at2 termEvalPR (xs 1) (xs 3)) :
      ∃ r,at3 childReqDynPR i r (pairN (xs 0) (pairN ⟦form I,a⟧ (xs 3)))=O := by
    rw [hlimit] at hi
    obtain ⟨e',he,r,ar,rm,rf,re⟩:=each i hi
    have ee:setDyn (xs 0) i (xs 3)=e':=he
    refine ⟨r,(childReqDynExact _ _ _ _ _).mpr ⟨ar,rm,?_,?_⟩⟩
    · rw [af];exact rf
    · rw [ee];exact re rfl
  obtain ⟨rows,ok⟩:=collectAllDyn B ind (xs 0) (xs 1) a (xs 3) ht hfresh aa hchild
  let r:=allNodeM (xs 0) (xs 1) a rows (xs 3)
  refine ⟨r,ok,?_,?_,?_⟩
  · unfold r allNodeM;rw [nodeMode];rfl
  · unfold r allNodeM;rw [nodeForm,af,←hp]
    simp only [at3,allRaw,allRawM,pairE,constE,Equations.proj,Equations.zero];rfl
  · intro _;unfold r allNodeM;rw [nodeEnv]
theorem atomDirectDerives (l neg:Bool):Derives (L2Logic.PAOnly.erase (compile (atomDirectLaw l neg) Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>atomDirectValid l neg)
theorem allDirectDerives : Derives (L2Logic.PAOnly.erase (compile allDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ B ind=>allDirectValid B ind)
#print axioms atomDirectDerives
#print axioms allDirectDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
