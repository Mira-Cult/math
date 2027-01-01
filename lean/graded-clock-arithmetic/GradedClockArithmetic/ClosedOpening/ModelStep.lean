import GradedClockArithmetic.ClosedOpening.ModelBuild
import GradedClockArithmetic.CandidateModel
import GradedClocks.ClosedOpening.Numerical.Programs

/-!
# Physical transitions in arbitrary arithmetic models

Search terms · nonstandard digits | transition graph | literal dispatcher |
empty stack | numerical callbacks | terminal refusal

The clock operations are those of the public arrow proof. A decorated
Build or Wire carries an action number computed by the actual callback.
No assumption on the source of a state or the size of a digit is used.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def buildAction (d : Nat) (x k l r : M) :=
  let tag := head r
  let arg := tail r
  let build (p t : M) := out x (put 1 (pairN p l) t)
  cond r halt
    (cond tag (read l arg k)
      (eqv tag (lit 1) (out (protect (lit d) (frame 4 (pairN arg l))) k)
        (eqv tag (lit 2) (build (F arg) (put 2 (pairN (G arg) l) k))
          (eqv tag (lit 3)
            (build (F arg) (put 5 Z (put 7 (pairN (G arg) (pairN Z Z)) k)))
            (build arg (put 5 Z
              (put 6 (pairN (lit d) (pairN (lit (Graded.Code.link (gap 1))) O)) k)))))))

def wireAction (d : Nat) (x k z r v : M) :=
  let arg := tail v
  let data := pairN z (pairN r x)
  cond v Z
    (cond (head v) (out (guardBox (lit d) (gapAt z) (flip r) x) k)
      (eqv (head v) (lit 1) (ArrowFloor.Arithmetic.hit (lit d) arg x k z r)
        (eqv (head v) (lit 2)
          (out (protect (lit d) (frame 5 (pairN (F arg) (pairN (G arg) data)))) k)
          (out (protect (lit d) (frame 6 (pairN arg data))) k))))

private theorem protectE' (d : Nat) (x : E) (s : Fin 1 → M) :
    eval (Graded.Code.protect d x) s = protect (lit d) (eval x s) :=
  protectE (constant d) x s |>.trans (by rw [constE])

private theorem hitE' (d : Nat) (c x k z r : E) (s : Fin 1 → M) :
    eval (Graded.Code.hitCode d c x k z r) s =
      ArrowFloor.Arithmetic.hit (lit d) (eval c s) (eval x s) (eval k s) (eval z s) (eval r s) :=
  hitE (constant d) c x k z r s |>.trans (by rw [constE])

theorem buildActionE (d : Nat) (x k l r : E) (s : Fin 1 → M) :
    eval (buildMacro d x k l r) s = buildAction d (eval x s) (eval k s) (eval l s) (eval r s) := by
  unfold buildMacro buildAction
  simp only [protectE',Graded.Code.block,clock_model,pra_eval] <;> rfl

theorem wireActionE (d : Nat) (x k z r v : E) (s : Fin 1 → M) :
    eval (wireMacro d x k z r v) s =
      wireAction d (eval x s) (eval k s) (eval z s) (eval r s) (eval v s) := by
  unfold wireMacro wireAction
  simp only [protectE',hitE',clock_model,pra_eval] <;> rfl

def action (n d : Nat) (x k op a : M) :=
  let t := F op
  let u := G op
  let q := F u
  let l := G u
  eqv t (lit 0) (launch (lit d) x k (at1 launchPlanPR a))
    (eqv t (lit 1)
      (buildAction d x k l (at2 (buildDecisionPR n d) (pairN q (F l)) a))
      (eqv t (lit 7)
        (wireAction d x k (F l) (G l) (at2 wireDecisionPR q a))
        (dispatch Z (lit d) x k op a)))

omit [Aperture.PRA.Ops M] [Aperture.PRA.Model M] in
private theorem twoCongr (g : M → M → M) {x y a b : M} (e : x = y) (h : a = b) :
    g x a = g y b := by rw [e,h]

/-- Carry the literal width register through every slot, also for
nonstandard pool lengths. This is the model version of Wide.dragMany. -/
theorem dragMany (d : Nat) (n q : M) :
    run Wide.drag n (pairN (lit d) q) =
      pairN (lit d) (run (revStep (Graded.Code.moveSlot d)) n q) := by
  have step (s : M) : at1 Wide.drag (pairN (lit d) s) =
      pairN (lit d) (at1 (revStep (Graded.Code.moveSlot d)) s) := by
    unfold at1 Wide.drag revStep Wide.slot Graded.Code.moveSlot
    simp only [Aperture.PRA.push,Fin.cases_zero,clock_model,pra_eval]
    unfold at1
    simp only [Aperture.PRA.push,Fin.cases_zero,clock_model,pra_eval] <;> rfl
  refine Model.induction (fun i => run Wide.drag i (pairN (lit d) q) =
    pairN (lit d) (run (revStep (Graded.Code.moveSlot d)) i q)) (by pra_matrix) ?_ ?_ n
  · rw [runZ,runZ]
  · intro i ih
    rw [runS,runS,ih,step]

theorem movePoolAt (d : Nat) (l : E) (s : Fin 1 → M) :
    eval (Graded.Code.movePool d l) s = movePool (lit d) (eval l s) := by
  unfold Graded.Code.movePool movePool mapCode
  have rev (f : E) (n q : M) : at2 (revMap f) n q = G (run (revStep f) n (pairN q Z)) := by
    unfold at2 revMap
    simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero] <;> rfl
  simp only [clock_model,pra_eval,dragMany,sndPair,rev]
  unfold at2
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero,rev] <;> rfl

private theorem dispatchAt (d : Nat) (x k op a : E) (s : Fin 1 → M)
    (h : F (eval op s) ≠ lit 7) :
    eval (Graded.Code.dispatch 0 d x k op a) s =
      dispatch Z (lit d) (eval x s) (eval k s) (eval op s) (eval a s) := by
  have e := dispatchE (constant 0) (constant d) x k op a s
  rw [constE,constE] at e
  change _ = dispatch (lit 0) (lit d) _ _ _ _
  rw [← e]
  have l : eval (left op) s = F (eval op s) := by simp only [clock_model]
  simp only [Graded.Code.dispatch,Wide.Dynamic.dispatch,eqvE,l,constE,eqvMiss _ _ h]
  repeat' first | rfl | apply twoCongr (eqv _ _)
  simp only [Graded.Code.openingCode,Wide.openingCode,movePoolAt,clock_model,pra_eval,protectE'] <;> rfl

private theorem launchAt (d : Nat) (x k a : E) (s : Fin 1 → M) :
    eval (Graded.Code.launchCode d x k a) s = launch (lit d) (eval x s) (eval k s) (eval a s) :=
  launchE (constant d) x k a s |>.trans (by rw [constE])

theorem frameAt (n d : Nat) (x k op a : E) (s : Fin 1 → M) :
    eval (runFrame d launchPlanPR (buildDecisionPR n d) wireDecisionPR x k op a) s =
      action n d (eval x s) (eval k s) (eval op s) (eval a s) := by
  unfold runFrame action
  by_cases h : F (eval op s) = lit 7
  · simp only [launchAt,buildActionE,wireActionE,clock_model,pra_eval,h,eqvHit _ _ rfl]
  · simp only [launchAt,buildActionE,wireActionE,dispatchAt d x k op a s h,clock_model,pra_eval]

/-- Every nonempty instruction stack, with both its tag and payload
allowed to be arbitrary model numbers. -/
theorem step (n d : Nat) (x k op a : M) :
    at2 (boardNextPR n d) (pairN x (consN op k)) a = action n d x k op a := by
  unfold boardNextPR transitionPR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  change at1 (runState _ _ _ _) (pairN (pairN x (consN op k)) a) = _
  unfold at1 runState
  rw [chooseE,frameAt]
  simp only [clock_model,pra_eval,Aperture.PRA.push,Fin.cases_zero,
    fstPair,sndPair,headCons,tailCons]
  exact condS _ _ _

theorem startBuild (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 0 u k)) a =
      launch (lit d) x k (at1 launchPlanPR a) := by
  rw [put,step,action,fstPair,eqvHit _ _ rfl]

theorem build (n d : Nat) (x k q l a : M) :
    at2 (boardNextPR n d) (pairN x (put 1 (pairN q l) k)) a =
      buildAction d x k l (at2 (buildDecisionPR n d) (pairN q (F l)) a) := by
  simp (config := {decide := true}) only [put,step,action,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem overwidth (n d : Nat) (x k p l a : M) (gt : lit d <ₚ p) :
    at2 (boardNextPR n d) (pairN x (put 1 (pairN (at1 launchPlanPR p) l) k)) a = O := by
  rw [build, ModelBuild.overwidth n d p _ a gt,buildAction,condZ]
  rfl

theorem wire (n d : Nat) (x k w z r a : M) :
    at2 (boardNextPR n d) (pairN x (put 7 (pairN w (pairN z r)) k)) a =
      wireAction d x k z r (at2 wireDecisionPR w a) := by
  simp (config := {decide := true}) only [put,step,action,fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem offWire (n d : Nat) (w : Raw.Stencil 0) (x k z r a : M)
    (bad : a ≠ lit (Raw.wireCode w)) :
    at2 (boardNextPR n d)
      (pairN x (put 7 (pairN (lit (stencilEncode w)) (pairN z r)) k)) a = Z := by
  rw [wire,ModelBuild.wireDecision,ite_eq_right bad,wireAction,condZ]

theorem ordinary (n d : Nat) (x k t u a : M) (h0 : t ≠ lit 0)
    (h1 : t ≠ lit 1) (h7 : t ≠ lit 7) :
    at2 (boardNextPR n d) (pairN x (consN (pairN t u) k)) a =
      dispatch Z (lit d) x k (pairN t u) a := by
  rw [step,action,fstPair,eqvMiss _ _ h0,eqvMiss _ _ h1,eqvMiss _ _ h7]

theorem ask (n d : Nat) (x k u a : M) :
    at2 (boardNextPR n d) (pairN x (put 10 u k)) a =
      ArrowFloor.Arithmetic.ask (lit d) k u a := by
  simp (config := {decide := true}) only
    [put,step,action,dispatch,fstPair,sndPair,eqvLit,ite_false]

/-- A model digit has a bounded standard residue. The captured pool can
contain arbitrary model elements. Only its length must be the stated one. -/
theorem buildResidue (n d : Nat) (x k l a : M) (q : Plan) (len : Nat) (hl : F l = lit len) :
    ∃ r < period d, at2 remainder a (lit (period d)) = lit r ∧
      at2 (boardNextPR n d) (pairN x (put 1 (pairN (lit (planEncode q)) l) k)) a =
        buildAction d x k l (lit (buildAnswer (q.build n d len r))) := by
  obtain ⟨r,hr,rem⟩ := ModelBuild.residue (period_pos d) a
  refine ⟨r,hr,rem,?_⟩
  rw [build,hl,ModelBuild.buildAll _ _ _ _ _ hr rem]

private theorem bothNZ {u x y : M} (hx : x ≠ Z) (hy : y ≠ Z) : cond u x y ≠ Z := by
  by_cases e : u = Z
  · rwa [e,condZ]
  · rwa [condNZ e]

theorem buildConsumes (n d : Nat) (x k q l a : M) :
    at2 (boardNextPR n d) (pairN x (put 1 (pairN q l) k)) a ≠ Z := by
  rw [build]
  unfold buildAction ArrowFloor.Arithmetic.read less eqv halt out
  repeat' first | exact Equations.nz _ | apply bothNZ

theorem wireConsumes (n d : Nat) (x k w z r a : M) :
    at2 (boardNextPR n d) (pairN x (put 7 (pairN w (pairN z r)) k)) a ≠ Z ↔
      at2 wireDecisionPR w a ≠ Z := by
  rw [wire]
  by_cases e : at2 wireDecisionPR w a = Z
  · rw [e,wireAction,condZ]
  rw [wireAction,condNZ e]
  refine iff_of_true ?_ e
  unfold ArrowFloor.Arithmetic.hit receive send keep eqv halt out
  repeat' first | exact Equations.nz _ | apply bothNZ

theorem wireConsumesExact (n d : Nat) (w : Raw.Stencil 0) (x k z r a : M) :
    at2 (boardNextPR n d)
      (pairN x (put 7 (pairN (lit (stencilEncode w)) (pairN z r)) k)) a ≠ Z ↔
      a = lit (Raw.wireCode w) :=
  (wireConsumes _ _ _ _ _ _ _ _).trans (ModelBuild.wireLegal w a)

open ArrowFloor.Arithmetic in
theorem stepConsumes (n d : Nat) (x k op a : M) :
    at2 (boardNextPR n d) (pairN x (consN op k)) a ≠ Z ↔
      (F op = lit 7 → at2 wireDecisionPR (F (G op)) a ≠ Z) := by
  have opEq : op = pairN (F op) (G op) := (decodePair _).symm
  by_cases h : F op = lit 7
  · have e : consN op k = put 7 (pairN (F (G op)) (pairN (F (G (G op))) (G (G (G op))))) k := by
      rw [put,decodePair,decodePair,←h,decodePair]
    rw [e,wireConsumes]
    exact ⟨fun g _ => g,fun g => g h⟩
  have pos : at2 (boardNextPR n d) (pairN x (consN op k)) a ≠ Z := by
    by_cases b : F op = lit 1
    · have e : consN op k = put 1 (pairN (F (G op)) (G (G op))) k := by
        rw [put,decodePair,←b,decodePair]
      rw [e]
      exact buildConsumes _ _ _ _ _ _ _
    by_cases l : F op = lit 0
    · have e : consN op k = put 0 (G op) k := by rw [put,←l,decodePair]
      rw [e,startBuild]
      exact Equations.nz _
    rw [opEq,ordinary _ _ _ _ _ _ _ l b h,dispatch,fstPair,eqvMiss _ _ l,
      eqvMiss _ _ b]
    simp only [eqvMiss _ _ h]
    unfold ArrowFloor.Arithmetic.second call opening unpack transport
      ArrowFloor.Arithmetic.loop observe ArrowFloor.Arithmetic.ask
      callGuard callClosure arrowCall eqv halt out
    repeat' first | exact Equations.nz _ | apply bothNZ
  exact iff_of_true pos fun e => False.elim (h e)


theorem wireLegalRaw (w a : M) :
    at2 wireDecisionPR w a ≠ Z ↔ a = at1 wireDigitPR w := by
  unfold at2 wireDecisionPR
  rw [eqvE,oneE,incE,oneE,Equations.zero]
  simp only [Equations.proj, Aperture.PRA.push, Fin.cases_zero]
  change eqv a (at1 wireDigitPR w) (S (at1 wireChildrenPR w)) Z ≠ Z ↔ _
  by_cases e : a = at1 wireDigitPR w
  · rw [eqvHit _ _ e]
    exact iff_of_true (Equations.nz _) e
  · rw [eqvMiss _ _ e]
    exact iff_of_false (fun ne => ne rfl) e

theorem stepConsumesExactly (n d : Nat) (x k op a : M) :
    at2 (boardNextPR n d) (pairN x (consN op k)) a ≠ Z ↔
      (F op = lit 7 → a = at1 wireDigitPR (F (G op))) := by
  rw [stepConsumes, wireLegalRaw]

end Aperture.Graded.Port.Numerical.Physical
