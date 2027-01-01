import OrdinalAnalysisAdaptersGroundReader436.RestrictedFirstGraphFrame
import OrdinalAnalysisAdaptersGroundReader436.RestrictedTriangleGraph
/-! Checked bounded induction through the original first-coordinate
projection's actual primitive recursion trace. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple.Edge.FirstGraph
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope betaL2)
open L2Logic.ACA0.PRWellFoundedness
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open TraceArithmetic (safe obtainEx assumeF unique slotIntro modulus residue lastSlotAt)
open FirstInvariant (Has base unpack)
variable {Γ : List Form}
open FirstGraphFrame (firstStep firstInitial firstMoves firstBlock stepAtFour)

private def inside (i : Term) := Form.lt i (.succ (v 14))
private def invariant (i : Term) :=
  Form.all0 6 (.imp (.lt (v 6) (modulus i))
    (.all0 7 (.imp (.lt (v 7) (.succ (v 15)))
      (.imp (residue i (v 6) (v 7)) (.imp (inside i) (Has i (v 6)))))))

private def readsAt (i u : Term) := Form.imp (invariant i)
  (.imp (slot 15 i u) (.imp (inside i) (Has i u)))

private theorem read : D [] (readsAt (v 4) (v 18)) := by
  apply assumeF
  intro d
  apply assumeF
  intro b
  have inst := all0Elim d (v 18) (safe rfl)
  have g := mp (more _ inst) (left b)
  apply obtainEx (right b) (by decide) (by decide)
  intro h
  exact mp (mp (more _ (all0Elim g (v 11) (safe rfl))) (left h)) (right h)

private theorem readFinal : D [] (readsAt (v 14) (v 12)) := by
  have closed := Derives.gen0 4 (Derives.gen0 18 (p:=readsAt (v 4) (v 18)) read)
  exact all0Elim (all0Elim (lift closed) (v 14) (safe rfl)) (v 12) (safe rfl)

private theorem start : D [] (.imp firstInitial (invariant .zero)) := by
  apply assumeF
  intro d
  apply obtainEx d (by decide) (by decide)
  intro e
  refine gen0 (assumeF ?_) (by decide)
  intro lt
  refine gen0 (assumeF ?_) (by decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro .zero (.inl rfl) (more _ (more _ lt)) (more _ bd) eq
  have val := unique (more _ (more _ (more _ (left e)))) hit (by decide)
  have done := eqTrans (more _ (more _ (more _ (right e)))) val
  apply assumeF
  intro _
  exact base (more _ done) (by decide)

private theorem transitionGeneric (F : Form) (law : D [] (.imp (Has (v 4) (v 18))
    (.imp (F.subst0 17 (v 4)) (Has (.succ (v 4)) (v 19)))))
    (scope : ∀ x, x≠17 → x≠18 → x≠19 → x∉F.freeNumVars)
    (sf : SafeSubst0 17 (v 4) F) :
    D [] (.imp (advance 15 (v 14) F) (.imp (invariant (v 4)) (invariant (.succ (v 4))))) := by
  let M := advance 15 (v 14) F
  have fresh6 : 6∉M.freeNumVars := by
    simp [M,advance,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,slot,betaL2,scope 6 (by decide) (by decide) (by decide)]
    decide
  have fresh7 : 7∉M.freeNumVars := by
    simp [M,advance,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,slot,betaL2,scope 7 (by decide) (by decide) (by decide)]
    decide
  have fresh18 : 18∉M.freeNumVars := by
    simp [M,advance,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,slot,betaL2]
  have fresh19 : 19∉M.freeNumVars := by
    simp [M,advance,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,slot,betaL2]
  change D [] (.imp M _)
  apply assumeF
  intro mov
  apply assumeF
  intro ih
  refine gen0 (assumeF ?_) (by
    intro f h; simp at h; rcases h with rfl|rfl
    · exact fresh6
    · decide)
  intro lt
  refine gen0 (assumeF ?_) (by
    intro f h; simp at h; rcases h with rfl|rfl|rfl
    · exact fresh7
    · decide
    · decide)
  intro bd
  apply assumeF
  intro eq
  have hit := slotIntro (.succ (v 4)) (.inr rfl) (more _ (more _ lt)) (more _ bd) eq
  apply assumeF
  intro guard
  have less := mp ((under _).iff_mp (lift (succLtSucc (v 4) (v 14)))) guard
  have step := mp (more _ (more _ (more _ (more _ (more _ (all0Elim mov (v 4) (by
      simp [M,advance,Form.ex0,Form.and,SafeSubst0,Term.vars,v,slot,betaL2,sf]
      exact ⟨safe rfl,safe rfl⟩))))))) less
  apply obtainEx step (by simp [fresh18,invariant,inside,Has,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,modulus,residue,SecondInvariant.bound,FirstInvariant.boundedEx]; decide) (by decide)
  intro ex
  apply obtainEx ex (by simp [fresh19,invariant,inside,Has,Form.ex0,Form.subst0,Form.and,Form.freeNumVars,Term.vars,v,modulus,residue,SecondInvariant.bound,FirstInvariant.boundedEx]; decide) (by decide)
  intro row
  have inst := mp (mp (lift read) (more _ (more _ (more _ (more _ (more _ (more _ ih))))))) (left row)
  have current := mp inst (more _ (more _ (ltSuccRight less)))
  have same := unique (left (right row)) (more _ (more _ (more _ hit))) (by decide)
  have result := mp (mp (lift law) current) (right (right row))
  exact TraceArithmetic.replace same (Has (.succ (v 4)) (v 99)) (safe rfl) (safe rfl) result

private theorem actualScope (x : Nat) (a : x≠17) (b : x≠18) (c : x≠19) : x∉firstStep.freeNumVars := by
  apply graphFreeFresh (compileScope FirstStep.firstStepProgram)
  · intro j
    have e : j=0 ∨ j=1 := by omega
    rcases e with rfl|rfl
    · change x∉(v 18).vars; simpa [Term.vars,v] using b
    · change x∉(v 17).vars; simpa [Term.vars,v] using a
  · simpa [Term.vars,v] using c

private theorem transition : D [] (.imp firstMoves (.imp (invariant (v 4)) (invariant (.succ (v 4))))) :=
  transitionGeneric firstStep stepAtFour actualScope FirstGraphFrame.stepSafe

private theorem moveFresh4 : 4∉firstMoves.freeNumVars := by
  simp [firstMoves,advance,Form.ex0,Form.and,Form.freeNumVars,Term.vars,v,slot,betaL2,actualScope 4 (by decide) (by decide) (by decide)]
  decide

private theorem inductionLaw : D [] (.imp firstInitial (.imp firstMoves (invariant (v 14)))) := by
  apply assumeF
  intro init
  apply assumeF
  intro mov
  have res := ind (p:=invariant (v 4)) (x:=4) ((sigmaExact _).mp rfl)
    (safe rfl) (safe rfl) (more firstMoves (mp (lift start) init))
    (mp (more _ (mp (lift transition) mov)) (hyp (by simp))) (by
      intro f h; simp at h; rcases h with rfl|rfl
      · decide
      · exact moveFresh4)
  exact all0Elim res (v 14) (safe rfl)

theorem firstBlockLaw : D [] (.imp firstBlock (Has (v 14) (v 12))) := by
  apply assumeF
  intro d
  apply obtainEx d (by simp [firstBlock,block,Form.ex0,Form.freeNumVars]) (by decide)
  intro ex
  apply obtainEx ex (by simp [firstBlock,block,Form.ex0,Form.freeNumVars]) (by decide)
  intro h
  have last := lastSlotAt (.inr rfl) (right (right h)) (by decide)
  have valid := mp (mp (lift inductionLaw) (left h)) (left (right h))
  have readOut := mp (mp (lift readFinal) valid) last
  exact mp readOut (ltSuccFromEq (eqRefl _))

/-- Exact original first-coordinate graph implies the literal
bounded source-decoding invariant. -/
theorem actualFirstLaw : Derives false
    (.imp (graph Aperture.Code.first (fun _ => v 14) (v 12)) (Has (v 14) (v 12))) :=
  firstBlockLaw

#print axioms actualFirstLaw
end Ground.Tuple.Edge.FirstGraph
