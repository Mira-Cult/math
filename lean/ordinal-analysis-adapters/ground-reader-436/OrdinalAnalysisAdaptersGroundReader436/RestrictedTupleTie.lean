import L2Logic.RCA0NumberRenaming
import PALogic.PRStableSubstitution
import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstRead
import OrdinalAnalysisAdaptersGroundReader436.RestrictedLastRead
import OrdinalAnalysisAdaptersGroundReader436.RestrictedDistanceAt14
import L2Logic.PRCompilerShift
import PALogic.PRPositiveComposition

/-! Exact literal tie branch of the actual tuple comparator, using
only checked source graph projection and internal pair uniqueness. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope)
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (assumeF obtainEx safe)
open EqIfGraph
private def swap (a b n : Nat) := if n=a then b else if n=b then a else n
private theorem swapInv (a b n : Nat) : swap a b (swap a b n) = n := by
  by_cases h : a=b
  · subst b; simp [swap]; split <;> simp_all
  · by_cases j : n=a <;> by_cases k : n=b <;> simp [swap,j,k,h,Ne.symm h] at *
private theorem swapInject (a b : Nat) : Function.Injective (swap a b) :=
  fun x y e => by simpa only [swapInv] using congrArg (swap a b) e
private def sh (k d x : Nat) := if k≤x then x+d else x
private theorem shInject (k d : Nat) : Function.Injective (sh k d) := by
  intro x y e
  by_cases a : k≤x <;> by_cases b : k≤y <;> simp [sh,a,b] at e <;> omega

private theorem valFresh (p : PR 2) (k x : Nat) (a : x≠1) (b : x≠2) (c : x≠k) :
    x∉(value p k).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · change x∉(v 2).vars; simpa [Term.vars,v] using b
    · change x∉(v 1).vars; simpa [Term.vars,v] using a
  · simpa [Term.vars,v] using c

private def pairNew := pairFormula (v 9) (v 10) (v 2)
private def H := Form.and oldPair pairNew

private def newFrame (d x : Nat) := sh 13 d (swap 5 10 x)
private theorem newFrameInject (d : Nat) : Function.Injective (newFrame d) :=
  (shInject 13 d).comp (swapInject 5 10)

private theorem yGraphEq (d : Nat) : L2Logic.NumberRenaming.form (newFrame d) (value leadY 13) =
    value leadY (13+d) := by
  have positive : PALogic.PRRepresentation.PositiveComp leadY :=
    (PALogic.PRRepresentation.positiveCheckExact _).mp (by decide)
  have low (x : Nat) (h : x<13) : newFrame d x<13+d := by
    by_cases a:x=5 <;> by_cases b:x=10 <;> simp [newFrame,sh,swap,a,b,show ¬13≤x from by omega] at * <;> omega
  have high (x : Nat) (h : 13≤x) : newFrame d x=x+d := by
    simp [newFrame,sh,swap,show x≠5 from by omega,show x≠10 from by omega,h]
  have args : (fun i=>L2Logic.NumberRenaming.term (newFrame d) (pairTerms (v 2) (v 1) i)) =
      pairTerms (v 2) (v 1) := by
    funext i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> rfl
  have out : L2Logic.NumberRenaming.term (newFrame d) (v 13) = v (13+d) := by rfl
  have eq : PALogic.PRRepresentation.bound (fun i=>L2Logic.NumberRenaming.term (newFrame d) (pairTerms (v 2) (v 1) i))
      (L2Logic.NumberRenaming.term (newFrame d) (v 13)) = PALogic.PRRepresentation.bound (pairTerms (v 2) (v 1)) (v 13)+d := by
    rw [args,out]
    simp [PALogic.PRRepresentation.bound,PALogic.PAControls.freshVar,PALogic.PAControls.maxVar,
      pairTerms,Term.vars,v]
    omega
  unfold value graph
  rw [PALogic.PRRepresentation.ofPARename,
    PALogic.PRRepresentation.compileRenameShift _ positive _ _ 13 d (newFrame d)
      low high (by decide) (by rfl) (by decide) eq,args,out]

private theorem shiftedYExists (d : Nat) : Derives false (.imp (value leadY (13+d))
    (.ex0 5 (pairFormula (v (13+d)) (v 5) (v 2)))) := by
  have h := L2Logic.RCA0.Rename.derives (newFrame d) (newFrameInject d) actualFirstY
  change Derives false (L2Logic.NumberRenaming.form (newFrame d)
    (.imp (value leadY 13) (.ex0 10 (pairFormula (v 13) (v 10) (v 2))))) at h
  simp only [L2Logic.NumberRenaming.form,yGraphEq] at h
  exact h
private theorem y16Exists : Derives false (.imp (value leadY 16)
    (.ex0 5 (pairFormula (v 16) (v 5) (v 2)))) := shiftedYExists 3
private theorem y18Exists : Derives false (.imp (value leadY 18)
    (.ex0 5 (pairFormula (v 18) (v 5) (v 2)))) := shiftedYExists 5

private theorem y16Read : Read H leadY 16 (v 9) := by
  unfold Read; change D [] _
  apply assumeF
  intro h
  apply assumeF
  intro e
  have q := mp (lift y16Exists) e
  apply obtainEx q (by simp [H,pairNew,oldPair,valFresh,
    Form.and,Form.freeNumVars,Term.vars,v,pairFormula]) (by decide)
  intro row
  exact left (pairUnique row (right (more _ (more _ h))))
private theorem y18Read : Read H leadY 18 (v 9) := by
  unfold Read; change D [] _
  apply assumeF
  intro h
  apply assumeF
  intro e
  have q := mp (lift y18Exists) e
  apply obtainEx q (by simp [H,pairNew,oldPair,valFresh,
    Form.and,Form.freeNumVars,Term.vars,v,pairFormula]) (by decide)
  intro row
  exact left (pairUnique row (right (more _ (more _ h))))

private theorem xGraphEq : L2Logic.NumberRenaming.form (sh 14 3) (value leadX 14) =
    value leadX 17 := by
  have positive : PALogic.PRRepresentation.PositiveComp leadX :=
    (PALogic.PRRepresentation.positiveCheckExact _).mp (by decide)
  unfold value graph
  rw [PALogic.PRRepresentation.ofPARename,
    PALogic.PRRepresentation.compileRenameShift _ positive _ _ 14 3 (sh 14 3)
      (by intro x h; simp [sh,show ¬14≤x from by omega];omega)
      (by intro x h; simp [sh,h]) (by decide) (by decide) (by decide) (by decide)]
  have args : (fun i=>L2Logic.NumberRenaming.term (sh 14 3) (pairTerms (v 2) (v 1) i)) =
      pairTerms (v 2) (v 1) := by
    funext i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl <;> rfl
  rw [args]
  rfl
private theorem x17Law : Derives false (.imp oldPair (.imp (value leadX 17) (.eq (v 17) (v 6)))) := by
  have h := L2Logic.RCA0.Rename.derives (sh 14 3) (shInject 14 3) actualFirstX
  change Derives false (L2Logic.NumberRenaming.form (sh 14 3)
    (.imp oldPair (.imp (value leadX 14) (.eq (v 14) (v 6))))) at h
  simp only [L2Logic.NumberRenaming.form,xGraphEq] at h
  exact h

private theorem x17Read : Read H leadX 17 (v 6) := by
  unfold Read; change D [] _
  apply assumeF
  intro h
  exact mp (lift x17Law) (left h)

private theorem distanceLaw : Derives false (.imp H
    (.imp (value (distance leadY leadX) 14) (.iff (.eq (v 14) .zero) (.eq (v 9) (v 6))))) :=
  DistanceAt14.distance14
    (by intro x h; change x∈[1,1,6,7,6,7,7,7,2,2,9,10,9,10,10,10] at h; simp at h; omega)
    (by intro x h; simp [Term.vars] at h; omega)
    (by intro x h; simp [Term.vars] at h; omega)
    y16Read y18Read x17Read

private def witnessFrame (x : Nat) := swap 6 9 (swap 7 10 x)
private theorem witnessFrameInject : Function.Injective witnessFrame :=
  (swapInject 6 9).comp (swapInject 7 10)
private theorem newWitness : D [] (.ex0 10 (.ex0 9 pairNew)) := by
  have total : Derives false (.all0 8 (.ex0 10 (.ex0 9 (pairFormula (v 9) (v 10) (v 8))))) :=
    L2Logic.RCA0.Rename.derives witnessFrame witnessFrameInject L2Logic.RCA0.Least.Decode.total
  exact all0Elim (lift total) (v 2) (safe rfl)
private theorem lastExists : Derives false (.imp (value lastY 16)
    (.ex0 5 (pairFormula (v 5) (v 16) (v 2)))) :=
  L2Logic.RCA0.Rename.derives (swap 5 10) (swapInject 5 10) actualSecondY

theorem actualTie : Derives false (.imp oldPair (.imp (returns (distance leadY leadX) 14 .zero)
    (.imp (value lastY 16) (pairFormula (v 6) (v 16) (v 2))))) := by
  change D [] _
  apply assumeF
  intro _
  apply assumeF
  intro _
  apply assumeF
  intro _
  apply obtainEx (lift newWitness) (by simp [oldPair,pairFormula,returns,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,valFresh]) (by decide)
  intro e
  apply obtainEx e (by simp [oldPair,pairFormula,returns,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,valFresh]) (by decide)
  intro pp
  let P := oldPair
  let R := returns (distance leadY leadX) 14 .zero
  let L := value lastY 16
  let E := Form.ex0 9 pairNew
  let Δ := [P,R,L,E,pairNew]
  have h : D Δ H := pair (hyp (by simp [Δ,P])) pp
  have rr : D Δ R := hyp (by simp [Δ])
  apply obtainEx rr (by simp [Δ,P,R,L,E,pairNew,pairFormula,returns,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,valFresh]) (by decide)
  intro row
  let W := Form.and (value (distance leadY leadX) 14) (.eq (v 14) .zero)
  have eq : D (Δ++[W]) (.eq (v 9) (v 6)) :=
    mp ((under _).iff_mp (mp (mp (lift distanceLaw) (more W h)) (left row))) (right row)
  have p := TraceArithmetic.replace eq (pairFormula (v 99) (v 10) (v 2))
    (safe rfl) (safe rfl) (more W pp)
  have lp : D (Δ++[W]) L := hyp (by simp [Δ])
  have q := mp (lift lastExists) lp
  apply obtainEx q (by simp [Δ,P,R,L,E,W,pairNew,pairFormula,returns,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,valFresh]) (by decide)
  intro hit
  have second := right (pairUnique hit (more _ p))
  exact TraceArithmetic.replace (eqSymm second) (pairFormula (v 6) (v 99) (v 2))
    (safe rfl) (safe rfl) (more _ p)

theorem actualPairReads : PairReads :=
  ⟨actualFirstY,actualFirstX,actualSecondX,actualTie,actualContinuation⟩

theorem actualPairCheck : ∃ c, Ground.Source.check false (predicate 1,c) = true ∧
    Ground.Source.check true (predicate 1,c) = true :=
  pairCheck actualPairReads

#print axioms actualTie
#print axioms actualPairReads
#print axioms actualPairCheck
end Ground.Tuple.Edge
