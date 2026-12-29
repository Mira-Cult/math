import SourceProofTransport.Source.StockIndCovFrameWitness
import SourceProofTransport.Source.StockKnownNumberTotal

/-! No-refusal of the actual symbolic Ind preparation. This emits only
the finite skeleton and two signed covariance requests, no signed proof
for either covariance, no final material or evaluator run. -/
set_option maxHeartbeats 55000
set_option pp.maxSteps 450
namespace StockIndPrepareTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockIndCovFrameWitness StockGroundTarget
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody)
open StockPALeavesSymbolicSix (stepRaw rightT)
open StockTheoryLeafEnvelope (Request nominal)

theorem groundNominal (r : Request) : ∀ t i, ClosedAt 0 (nominal r.scope t i) := by
  intro t i
  obtain ⟨n,h⟩ := StockKnownNumberTotal.nominalGround r.scope t i
  rw [h]
  trivial

theorem stepSome (ν : Names) (closed : ∀ t i, ClosedAt 0 (ν t i)) (φ : Fm)
    (C : Br) : (stepCase ν (form (enter ν .nat) φ) (form (enter ν .nat) φ.substSucc) C).isSome = true := by
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let W := E.abs 0 (WBody P)
  let a := E.p 0 (bound (neg (stepBody W)::C))
  have step : instBody (E.arr (.number (.slot 0)) (E.arr P S)) a =
    E.arr (.number a) (E.arr (instBody P a) (instBody P (.succ a))) :=
    groundStep ν closed a trivial φ
  unfold stepCase
  change (ite (instBody (E.arr (.number (.slot 0)) (E.arr P S)) a ≠
    E.arr (.number a) (E.arr (instBody P a) (instBody P (.succ a)))) none (some _)).isSome = true
  rw [step,ite_eq_right (show ¬ E.arr (.number a) (E.arr (instBody P a) (instBody P (.succ a))) ≠
      E.arr (.number a) (E.arr (instBody P a) (instBody P (.succ a))) from fun h => h rfl)]
  rfl

def outerRoof (r : Request) (P S Z : E) : Br :=
  let C := r.target
  let Step := E.all 0 (E.arr (.number (.slot 0)) (E.arr P S))
  let Raw := E.arr (.number (.slot 0)) P
  let Goal := E.all 0 Raw
  rightF Step Goal (rightF Z (E.arr Step Goal) C)

def invRoof (r : Request) (P S Z : E) : Br :=
  let F := outerRoof r P S Z
  let a := E.p 0 (bound F)
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let w := E.abs 0 (WBody P)
  let G := E.conj (E.invariant w) (E.induct w)
  let m := E.ap w a
  let V := pos (E.arr G m) :: H
  leftT G m V

def blueprint (r : Request) (φ : Fm) (P S Z : E) (T : Tree) : Plan :=
  let Step := E.all 0 (E.arr (.number (.slot 0)) (E.arr P S))
  let Raw := E.arr (.number (.slot 0)) P
  let Goal := E.all 0 Raw
  let F := outerRoof r P S Z
  let n := bound F
  let a := E.p 0 n
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let body := WBody P
  let w := E.abs 0 body
  let i := E.invariant w
  let j := E.induct w
  let g := E.conj i j
  let m := E.ap w a
  let V := pos (E.arr g m) :: H
  let B := invRoof r P S Z
  let yes := Tree.betaT 0 body a (.andT na pa
    (StockCanonicalSpec.identity pa (pos na :: pos pa :: pos (.conj na pa) :: rightT g m V)))
  let guardPlan := gAndF i j (invCase r φ P (neg i :: B)) (ready T)
  gImpF Z (E.arr Step Goal) (gImpF Step Goal
    (one [0] (Tree.fresh 0 Raw n) (gImpF na pa
      (one [0] (Tree.allT 1 (testBody a) w) (gImpT g m guardPlan (ready yes))))))

theorem invCaseHeaders (r : Request) (φ : Fm) (P : E) (C : Br) (k : Nat) :
    (invCase r φ P C).holes.length = 2 ∧
      (invCase r φ P C).holes.all (fun h => h.work.valid k) = true := by
  let W := E.abs 0 (WBody P)
  let raw := invMatrix W
  let a := E.p 0 (bound C)
  let D := neg (.all 0 (E.plug a 1 raw)) :: C
  let b := E.p 0 (bound D)
  let q₁ := dirCov r φ P a b a b false (pairCtx P a b false D)
  let q₂ := dirCov r φ P b a a b true (pairCtx P a b true D)
  have f : q₁.valid k = true := trueDirectionalHeader k r φ P a b false D
  have g : q₂.valid k = true := trueDirectionalHeader k r φ P a b true D
  have roster : (invCase r φ P C).holes =
      [⟨[0,0,0,0,0,0,0,0,0,0,0,0,1],q₁⟩,
       ⟨[0,0,0,0,0,1,0,0,0,0,0,0,1],q₂⟩] := by
    simp only [invCase,gImpF,gAndF,one,two,attach,directionOwnsExactHole,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append]
    rfl
  rw [roster]
  change 2 = 2 ∧ (q₁.valid k && (q₂.valid k && true)) = true
  simp only [f,g,Bool.and_true,and_self]

theorem blueprintHeaders (r : Request) (φ : Fm) (P S Z : E) (T : Tree) (k : Nat) :
    (blueprint r φ P S Z T).holes.length = 2 ∧
      (blueprint r φ P S Z T).holes.all (fun h => h.work.valid k) = true := by
  have h := invCaseHeaders r φ P
    (neg (E.invariant (.abs 0 (WBody P))) :: invRoof r P S Z) k
  simp only [blueprint,gImpF,gImpT,gAndF,one,two,attach,ready,List.map_nil,List.append_nil,
    List.length_map,List.all_map]
  exact h

theorem somePrepared (r : Request) (φ : Fm) (rule : r.rule = .ind φ)
    (original : r.originalSequent = ⟨[],[indFormula φ]⟩)
    (source : infer r.context (.ind φ) = some r.originalSequent)
    (roof : r.target = StockNominalShells.bracket (nominal r.scope) r.context r.originalSequent) :
    ∃ p, prepare r = some p ∧ p.holes.length = 2 ∧
      p.holes.all (fun h => h.work.valid r.context.length) = true := by
  let ν := nominal r.scope
  let P := form (enter ν .nat) φ
  let S := form (enter ν .nat) φ.substSucc
  let Z := form ν (φ.subst .nat 0 (.num .zero))
  let W := E.abs 0 (WBody P)
  let C := neg (E.induct W)::invRoof r P S Z
  have base : instBody P .zero = Z := groundBase ν (groundNominal r) φ
  have avail := stepSome ν (groundNominal r) φ C
  let T := (stepCase ν P S C).get avail
  have hs : stepCase ν P S C = some T := Option.eq_some_of_isSome avail
  have hk := blueprintHeaders r φ P S Z T r.context.length
  refine ⟨blueprint r φ P S Z T,?_ ,hk⟩
  have originalSource : infer r.context (.ind φ) = some ⟨[],[indFormula φ]⟩ := source.trans (congrArg some original)
  have originalRoof : r.target = StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩ :=
    roof.trans (congrArg (StockNominalShells.bracket ν r.context) original)
  have valid : ¬ (r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩) := by
    simp [original,originalSource,originalRoof]
  unfold prepare
  rw [rule]
  change (if r.originalSequent ≠ ⟨[],[indFormula φ]⟩ ∨
      infer r.context (.ind φ) ≠ some ⟨[],[indFormula φ]⟩ ∨
      r.target ≠ StockNominalShells.bracket ν r.context ⟨[],[indFormula φ]⟩
    then none else
    if instBody P .zero ≠ Z then none else
    (stepCase ν P S C).bind (fun T =>
      if decide ((blueprint r φ P S Z T).holes.length = 2) &&
        (blueprint r φ P S Z T).holes.all (fun h => h.work.valid r.context.length)
      then some (blueprint r φ P S Z T) else none)) = some (blueprint r φ P S Z T)
  simp only [ite_eq_right valid,base,ite_eq_right (show ¬ Z ≠ Z from fun h => h rfl),
    hs,Option.bind,hk.1,hk.2,decide_true,Bool.and_true,ite_true]

end StockIndPrepareTotal
