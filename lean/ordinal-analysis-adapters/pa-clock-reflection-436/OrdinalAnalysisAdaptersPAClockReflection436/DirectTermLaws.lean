import OrdinalAnalysisAdaptersPAClockReflection436.DirectGraphWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open PALogic.Spec.PA.NumericSyntax.Model (evalVar evalZero evalSucc evalAdd evalMul)
open L2Logic.DirectGraph
open L2Logic.PredicateMacro (Arg)
open scoped Aperture.PRA.Packed
variable {M:Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
private abbrev v {n:Nat}(i:Fin n):Arg n:=.var i
private abbrev eqG {n:Nat}(a b:Arg n):GraphMacro n:=oneG (.proj 0) a b
def varDirectBody :GraphMacro 4 := (.imp
  (andG (oneG (termTag 0 (.proj 0)) (v 0) (v 3)) (lookupDirect (v 0) (v 1) (v 2)))
  (termDirect (v 3) (v 1) (v 2)))
def varDirectLaw :GraphMacro 0 := closeG 4 (varDirectBody )
def zeroDirectBody :GraphMacro 2 := (.imp
  (oneG (termTag 1 .zero) .zero (v 1)) (termDirect (v 1) (v 0) .zero))
def zeroDirectLaw :GraphMacro 0 := closeG 2 (zeroDirectBody )
def succDirectBody :GraphMacro 4 := (.imp
  (andG (oneG (termTag 2 (.proj 0)) (v 0) (v 3)) (termDirect (v 0) (v 1) (v 2)))
  (termDirect (v 3) (v 1) (.succ (v 2))))
def succDirectLaw :GraphMacro 0 := closeG 4 (succDirectBody )
def binaryTermDirectBody (mul:Bool):GraphMacro 7 := (.imp
  (andG (twoG (termTag (if mul then 4 else 3) (Aperture.Code.pair (.proj 0) (.proj 1))) (v 0) (v 1) (v 5))
    (andG (termDirect (v 0) (v 2) (v 3)) (andG (termDirect (v 1) (v 2) (v 4))
      (twoG (if mul then mulPR else add (.proj 0) (.proj 1)) (v 3) (v 4) (v 6)))))
  (termDirect (v 5) (v 2) (v 6)))
def binaryTermDirectLaw (mul:Bool):GraphMacro 0 := closeG 7 (binaryTermDirectBody mul)
def updateHitDirectBody :GraphMacro 4 := (.imp
  (updateDirect (v 0) (v 1) (v 2) (v 3)) (lookupDirect (v 0) (v 3) (v 1)))
def updateHitDirectLaw :GraphMacro 0 := closeG 4 (updateHitDirectBody )
def updateMissDirectBody :GraphMacro 6 := (.imp
  (andG (.neg (eqG (v 0) (v 1))) (andG (updateDirect (v 1) (v 2) (v 3) (v 4))
    (lookupDirect (v 0) (v 3) (v 5)))) (lookupDirect (v 0) (v 4) (v 5)))
def updateMissDirectLaw :GraphMacro 0 := closeG 6 (updateMissDirectBody )

theorem varDirectValid : holds (M:=M) varDirectLaw Fin.elim0 := by
  rw [varDirectLaw,closeHolds,varDirectBody]
  simp only [holds,holdsAnd,lookupDirect,termDirect,holdsOne,holdsTwo,Arg.val]
  intro a h
  rw [←h.1]
  have e:at1 (termTag 0 (.proj 0)) (a 0)=pairN Z (a 0):=by simp [termTag,pairE,constE,Equations.proj,at1];rfl
  rw [e,evalVar];exact h.2

theorem zeroDirectValid : holds (M:=M) zeroDirectLaw Fin.elim0 := by
  rw [zeroDirectLaw,closeHolds,zeroDirectBody]
  simp only [holds,termDirect,holdsOne,holdsTwo,Arg.val]
  intro a h
  rw [←h]
  have e:at1 (termTag 1 .zero) (Z:M)=pairN (lit 1) Z:=by simp [termTag,pairE,constE,Equations.zero,at1]
  rw [e,evalZero]
theorem succDirectValid : holds (M:=M) succDirectLaw Fin.elim0 := by
  rw [succDirectLaw,closeHolds,succDirectBody]
  simp only [holds,holdsAnd,termDirect,holdsOne,holdsTwo,Arg.val]
  intro a h
  rw [←h.1]
  have e:at1 (termTag 2 (.proj 0)) (a 0)=pairN (lit 2) (a 0):=by simp [termTag,pairE,constE,Equations.proj,at1];rfl
  rw [e,evalSucc,h.2]
theorem binaryTermDirectValid (mul:Bool) : holds (M:=M) (binaryTermDirectLaw mul) Fin.elim0 := by
  cases mul <;> rw [binaryTermDirectLaw,closeHolds,binaryTermDirectBody] <;>
    simp only [holds,holdsAnd,termDirect,holdsTwo,Arg.val,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
  · intro a h
    rw [←h.1]
    have e:at2 (termTag 3 (Aperture.Code.pair (.proj 0) (.proj 1))) (a 0) (a 1)=pairN (lit 3) (pairN (a 0) (a 1)):=by simp [termTag,pairE,constE,Equations.proj,at2];rfl
    rw [e,evalAdd,h.2.1,h.2.2.1]
    change a 3 ⊕ₚ a 4 = a 6
    have hh:=h.2.2.2
    rw [at2,Aperture.PRA.addE,Equations.proj,Equations.proj] at hh
    exact hh
  · intro a h
    rw [←h.1]
    have e:at2 (termTag 4 (Aperture.Code.pair (.proj 0) (.proj 1))) (a 0) (a 1)=pairN (lit 4) (pairN (a 0) (a 1)):=by simp [termTag,pairE,constE,Equations.proj,at2];rfl
    rw [e,evalMul,h.2.1,h.2.2.1];exact h.2.2.2
theorem updateHitDirectValid (B:Nat→M→Prop)(ind:FullInduction B):holds (M:=M) updateHitDirectLaw Fin.elim0 := by
  rw [updateHitDirectLaw,closeHolds,updateHitDirectBody]
  simp only [holds,updateDirect,lookupDirect,holdsThree,holdsTwo,Arg.val]
  intro a h
  rw [←h,dynamicSetExact B ind,ite_eq_left rfl]
theorem updateMissDirectValid (B:Nat→M→Prop)(ind:FullInduction B):holds (M:=M) updateMissDirectLaw Fin.elim0 := by
  rw [updateMissDirectLaw,closeHolds,updateMissDirectBody]
  simp only [holds,holdsAnd,updateDirect,lookupDirect,holdsThree,holdsTwo,holdsOne,Arg.val]
  intro a h
  rw [←h.2.1,dynamicSetExact B ind,ite_eq_right]
  · exact h.2.2
  · simpa [at1,Equations.proj,push] using h.1
theorem varDirectDerives : Derives (L2Logic.PAOnly.erase (compile varDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>varDirectValid)
theorem zeroDirectDerives : Derives (L2Logic.PAOnly.erase (compile zeroDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>zeroDirectValid)
theorem succDirectDerives : Derives (L2Logic.PAOnly.erase (compile succDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>succDirectValid)
theorem binaryTermDirectDerives (m:Bool):Derives (L2Logic.PAOnly.erase (compile (binaryTermDirectLaw m) Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ _ _=>binaryTermDirectValid m)
theorem updateHitDirectDerives : Derives (L2Logic.PAOnly.erase (compile updateHitDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ B ind=>updateHitDirectValid B ind)
theorem updateMissDirectDerives : Derives (L2Logic.PAOnly.erase (compile updateMissDirectLaw Fin.elim0)) :=
  closedGraphDerives _ (fun _ _ _ B ind=>updateMissDirectValid B ind)
#print axioms binaryTermDirectDerives
#print axioms updateMissDirectDerives
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
