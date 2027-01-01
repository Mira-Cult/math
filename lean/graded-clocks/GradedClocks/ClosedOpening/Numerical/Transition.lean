import GradedClocks.ClosedOpening.Numerical.Macros
import GradedClocks.ClosedOpening.Numerical.Invariant

/-!
# Exact numerical step of a decorated closed-opening board

Search terms · partial transition | relabelled payload | guarded Build |
canonical Wire | dispatch | unbounded launch | all Ask digits

The ordinary raw dispatcher already carries arbitrary numbers through the
stack and captured pools. Relabel.same transfers those branches verbatim.
Launch passes a whole initial plan instead of a fuel field. The other two
special branches inspect a plan or stencil via the given numerical programs.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact
open Aperture.Graded.Code

def runFrame (d : Nat) (launch : PR 1) (build wire : PR 2) (x k op a : E) : E :=
  let tag := left op
  let data := right op
  let p := left data
  let rest := right data
  eqIf tag (constant 0) (launchCode d x k (one launch a))
    (eqIf tag (constant 1)
      (buildMacro d x k rest (two build (pair p (left rest)) a))
    (eqIf tag (constant 7)
      (wireMacro d x k (left rest) (right rest) (two wire p a))
      (dispatch 0 d x k op a)))

/-- A transition only reads the top instruction. It suffices to realize
the two callbacks on inputs occurring under the specified invariant. -/
private structure Reads (n d : Nat) (build wire : PR 2) (P : Position → Prop) : Prop where
  plan : ∀ {v : Cell} {q : Plan} {l : List Cell} {k : List Frame},
    P (.run v (.build q l :: k)) → ∀ a,
    test build (encode (planEncode q) l.length) a = buildAnswer (q.build n d l.length a)
  stencil : ∀ {v : Cell} {w : Raw.Stencil 0} {i : Nat} {r : Bool} {k : List Frame},
    P (.run v (.wire w i r :: k)) → ∀ a, test wire (stencilEncode w) a = wireAnswer w a

private theorem runFrame_exact {n d : Nat} {launch : PR 1} {build wire : PR 2}
    {P : Position → Prop} (hl : LaunchExact launch) (h : Reads n d build wire P)
    {s : Nat} {x k op : E} {v : Cell} {ks : List Frame} {o : Frame}
    (hs : P (.run v (o :: ks)))
    (hx : unary x s = box (payload.box v))
    (hk : unary k s = stack (ks.map payload.frame))
    (ho : unary op s = instr (payload.frame o)) (a : E) :
    unary (runFrame d launch build wire x k op a) s =
      optionStateCode (next n d (unary a s) (.run v (o :: ks))) := by
  have raw := dispatchExact 0 d hx hk ho a
  cases o <;> simp (config := { decide := true }) only
    [runFrame,ifEq,leftEq,ho,Relabel.frame,instr,decoded,constEq,ite_true,ite_false]
  case launch =>
    have e : unary (one launch a) s = planEncode (Plan.initial (unary a s)) :=
      (runOne _ _ _).trans (hl _)
    rw [launchExact 0 d hx hk,e]
    rfl
  case build q vs =>
    apply buildMacro_exact hx hk
    · simp only [clock_code,ho,Relabel.frame]
    · rw [applyTwo,pairEq]
      simp only [leftEq,rightEq,ho,Relabel.frame,instr,decoded,pool,List.length_map]
      exact h.plan hs _
  case wire w i r =>
    apply wireMacro_exact hx hk
    · simp only [clock_code,ho,Relabel.frame]
    · simp only [clock_code,ho,Relabel.frame]
    · rw [applyTwo]
      simp only [leftEq,rightEq,ho,Relabel.frame,instr,decoded]
      exact h.stencil hs _
  all_goals
    simp only [raw,next,legalDigit,ite_true,optionStateCode,stateCode]
    rw [payload.same (S := clock 0 d) (b := unary a s) rfl _ _ _ (by first | rfl | trivial)]

def runState (d : Nat) (launch : PR 1) (build wire : PR 2) : E :=
  let q := left (.proj 0)
  let a := right (.proj 0)
  let ops := right q
  chooseZero ops (constant 0) (runFrame d launch build wire (left q) (tl ops) (hd ops) a)

/-- Inputs are the complete current state and the external digit. The
output is zero for no transition and one plus the state code otherwise. -/
def transitionPR (d : Nat) (launch : PR 1) (build wire : PR 2) : PR 2 :=
  one (runState d launch build wire) (pair (.proj 0) (.proj 1))

private theorem run_exact {n d : Nat} {launch : PR 1} {build wire : PR 2}
    {P : Position → Prop} (hl : LaunchExact launch) (h : Reads n d build wire P)
    {s : Position} (hs : P s) (a : Nat) :
    test (transitionPR d launch build wire) (stateCode s) a = optionStateCode (next n d a s) := by
  have read : test (transitionPR d launch build wire) (stateCode s) a =
      unary (runState d launch build wire) (encode (stateCode s) a) := by
    unfold test transitionPR
    rw [runOne,runPair]
    rfl
  rw [read,runState]
  cases s with
  | blocked =>
    simp only [clock_code,stateCode,Relabel.state,state,decode,next,optionStateCode]
  | run v ops =>
    cases ops with
    | nil =>
      simp only [clock_code,stateCode,Relabel.state,state,stack,List.map_nil,pack,
        next,optionStateCode]
    | cons o ks =>
      simp only [zeroEq,constEq,rightEq,leftEq,varEq,decoded,stateCode,Relabel.state,
        state,List.map_cons,stackCons,Nat.succ_ne_zero,ite_false]
      exact (runFrame_exact hl h
        (s := encode (stateCode (.run v (o :: ks))) a)
        (x := left (left (.proj 0))) (k := tl (right (left (.proj 0))))
        (op := hd (right (left (.proj 0)))) hs
        (by simp only [clock_code,stateCode,Relabel.state,state,List.map_cons])
        (by simp only [clock_code,stateCode,Relabel.state,state,List.map_cons])
        (by simp only [clock_code,stateCode,Relabel.state,state,List.map_cons])
        (right (.proj 0))).trans (by rw [rightEq,varEq,decoded])

/-- Correctness for callbacks restricted to the reachable payload domain. -/
theorem transitionPR_exact {n d : Nat} {launch : PR 1} {build wire : PR 2}
    (hl : LaunchExact launch) (hb : BuildExact n d build) (hw : WireExact d wire)
    {s : Position} (hs : Good n d s) (a : Nat) :
    test (transitionPR d launch build wire) (stateCode s) a = optionStateCode (next n d a s) :=
  run_exact hl ⟨fun h => hb _ (good_build h) _, fun h => hw _ (good_wire h)⟩ hs a

/-- If the callbacks also handle invalid plans and arbitrary-budget
stencils, even an unreachable decorated state has an exact transition. -/
theorem transitionPR_all {n d : Nat} {launch : PR 1} {build wire : PR 2}
    (hl : LaunchExact launch)
    (hb : ∀ (q : Plan) l a,
      test build (encode (planEncode q) l) a = buildAnswer (q.build n d l a))
    (hw : ∀ (w : Raw.Stencil 0) a, test wire (stencilEncode w) a = wireAnswer w a)
    (s : Position) (a : Nat) :
    test (transitionPR d launch build wire) (stateCode s) a = optionStateCode (next n d a s) :=
  run_exact (P := fun _ => True) hl ⟨fun _ => hb _ _, fun _ => hw _⟩ trivial a

end Aperture.Graded.Port.Numerical
