import GradedClockArithmetic.ClosedOpening.ProgramLaws
import GradedClockArithmetic.ClosedOpening.Diagonal
import GradedClockArithmetic.ClosedOpening.Unpair
import L2Logic.RelationOrdinaryInduction

/-!
# Iterating the actual word programs in object arithmetic

Search terms · loopStep | frozen | iterate | nonstandard counts |
primitive recursive graph | shifting a prefix | stationary states

The recursion clause applies the transition after the shorter run. To
consume an initial segment first takes object induction. The induction
formula is the compiled numerical equality test on the two actual runs.
Its interpretation uses the graph laws for composition and equality.
All counts and states may be arbitrary arithmetic terms.
-/

set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Iteration
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.Arithmetized L2Logic.ACA0.Context
open L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open ProgramLaws

variable {T : L2.Form → Prop} {Γ : List L2.Form}
variable {f : PR 1} {i j s t u : Term}

private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ hq => List.mem_append_left _ hq)

private theorem lastHyp {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

theorem zero (f : PR 1) (s : Term) :
    D T Γ (graph (iterate f) (pairTerms .zero s) s) :=
  graphRecZeroIntro (m := 1) (.proj 0) (one f (.proj 0))
    (Fin.cases (motive := fun _ => Term) s Fin.elim0) s (eqRefl s)

theorem succ (h : D T Γ (graph (iterate f) (pairTerms i s) t))
    (step : D T Γ (graph f (fun _ => t) u)) :
    D T Γ (graph (iterate f) (pairTerms (.succ i) s) u) := by
  apply graphRecSuccIntro (.proj 0) (one f (.proj 0))
    (Fin.cases (motive := fun _ => Term) s Fin.elim0) i t u h
  exact graphCompIntro f (fun _ => .proj 0)
    (Fin.cases (motive := fun _ => Term) t (pairTerms i s))
    (fun _ => t) u (fun _ => eqRefl t) step

private def stationary (f : PR 1) : Relation 2 :=
  .check (eqIf (iterate f) (.proj 1) (inc .zero) .zero)

private theorem stationaryRead (f : PR 1) (i s : Term) :
    D T Γ (.iff ((stationary f).compile (pairTerms i s))
      (graph (iterate f) (pairTerms i s) s)) :=
  eqRead (iterate f) (ts := pairTerms i s) (y := .proj 1) (eqRefl s)

/-- Any arithmetic iteration count preserves a fixed point. -/
theorem frozen (i : Term) (h : D T Γ (graph f (fun _ => s) s)) :
    D T Γ (graph (iterate f) (pairTerms i s) s) := by
  let params : Fin 1 → Term := Fin.cases s Fin.elim0
  let H := under T Γ
  apply H.mp (H.iff_mp (stationaryRead f i s))
  apply Relation.allCompileElim (stationary f) params i
  apply Relation.compileInduction
  · exact H.mp (H.iff_mpr (stationaryRead f .zero s)) (zero f s)
  · intro x _ _
    let Δ := Γ ++ [(stationary f).compile (pairTerms (.var x) s)]
    let K := under T Δ
    have ih := K.mp (K.iff_mp (stationaryRead f (.var x) s)) lastHyp
    exact K.mp (K.iff_mpr (stationaryRead f (.succ (.var x)) s)) (succ ih (more h))

/-! ## Splitting off an initial run -/

private def shift (f : PR 1) : Relation 4 :=
  .check (eqIf
    (two (iterate f) (add (.proj 1) (.proj 0)) (.proj 2))
    (two (iterate f) (.proj 0) (.proj 3)) (inc .zero) .zero)

private abbrev params (j s t : Term) : Fin 3 → Term := Fin.cases j (pairTerms s t)

private abbrev args (i j s t : Term) : Fin 4 → Term := Fin.cases i (params j s t)

/-- Once an output of the right run is given, equality of runs is
equivalent to the left run having that same output. -/
private theorem shiftRead (j s : Term)
    (h : D T Γ (graph (iterate f) (pairTerms i t) u)) :
    D T Γ (.iff ((shift f).compile (args i j s t))
      (graph (iterate f) (pairTerms (.add j i) s) u)) := by
  let H := under T Γ
  let ts := args i j s t
  have value (k : Fin 4) : D T Γ (graph (.proj k) ts (ts k)) := eqRefl _
  have count : D T Γ (graph (add (.proj 1) (.proj 0)) ts (.add j i)) :=
    H.mp (H.iff_mpr (twoLaw plus _ (value 0) (value 1))) (weaken (graphPlus j i) (by simp))
  have rhs := H.mp (H.iff_mpr (twoLaw (iterate f) u (value 0) (value 3))) h
  exact iffTrans (eqRead _ rhs) (twoLaw (iterate f) u count (value 2))

private theorem changeCount (e : D T Γ (.eq i j))
    (h : D T Γ (graph (iterate f) (pairTerms i s) t)) :
    D T Γ (graph (iterate f) (pairTerms j s) t) :=
  graphEqArgs (iterate f) (pairTerms i s) (pairTerms j s) t
    (fun k => Fin.cases e (fun l => Fin.cases (eqRefl s) (fun r => Fin.elim0 r) l) k) h

private theorem shiftStep (f : PR 1) (i j s t : Term)
    (ih : D T Γ ((shift f).compile (args i j s t))) :
    D T Γ ((shift f).compile (args (.succ i) j s t)) := by
  let q := iterate f
  let ts := pairTerms i t
  apply withGraphValue q ts _ []
  intro v _ hv
  let Δ := Γ ++ [graph q ts (.var v)]
  have left := mp ((under T Δ).iff_mp (shiftRead j s hv)) (more ih)
  apply withGraphValue f (fun _ => .var v) _ []
  intro w _ hw
  let K := under T (Δ ++ [graph f (fun _ => .var v) (.var w)])
  have rightNext := succ (more hv) hw
  have leftNext := succ (more left) hw
  exact K.mp (K.iff_mpr (shiftRead j s rightNext))
    (changeCount (eqSymm (lift (.ax (.pa4 j i)))) leftNext)

private theorem shiftAll (i : Term) (h : D T Γ (graph (iterate f) (pairTerms j s) t)) :
    D T Γ ((shift f).compile (args i j s t)) := by
  apply Relation.allCompileElim (shift f) (params j s t) i
  apply Relation.compileInduction
  · exact mp ((under T Γ).iff_mpr (shiftRead j s (zero f t)))
      (changeCount (eqSymm (lift (.ax (.pa3 j)))) h)
  · intro x _ _
    exact shiftStep f (.var x) j s t lastHyp

theorem sameOutput {m k : Nat} {p : PR m} {q : PR k}
    {xs : Fin m → Term} {ys : Fin k → Term} (out : Term)
    (hx : D T Γ (graph p xs u)) (hy : D T Γ (graph q ys u)) :
    D T Γ (.iff (graph p xs out) (graph q ys out)) :=
  iffIntro
    (introImp (graphEqOutput q ys (compileFunctional p _ xs _ _ (more hx) lastHyp) (more hy)))
    (introImp (graphEqOutput p xs (compileFunctional q _ ys _ _ (more hy) lastHyp) (more hx)))

/-- Consume any initial segment of length j, then run the remaining i
iterations. Both graphs are compared at an arbitrary output. -/
theorem loopAdd (i out : Term) (h : D T Γ (graph (iterate f) (pairTerms j s) t)) :
    D T Γ (.iff (graph (iterate f) (pairTerms (.add j i) s) out)
      (graph (iterate f) (pairTerms i t) out)) := by
  have law := shiftAll i h
  apply withGraphValue (iterate f) (pairTerms i t) _ []
  intro v _ hv
  exact sameOutput out (mp ((under T _).iff_mp (shiftRead j s hv)) (more law)) hv

/-- Consume the first transition before the rest of the run. -/
theorem loopStep (i out : Term) (h : D T Γ (graph f (fun _ => s) t)) :
    D T Γ (.iff (graph (iterate f) (pairTerms (.succ i) s) out)
      (graph (iterate f) (pairTerms i t) out)) := by
  have e : D T Γ (.eq (.add (.num 1) i) (.succ i)) :=
    eqTrans (lift (addComm _ _))
      (eqTrans (lift (.ax (.pa4 i .zero))) (congrSucc (lift (.ax (.pa3 i)))))
  apply iffTrans _ (loopAdd i out (succ (zero f s) h))
  exact iffIntro (introImp (changeCount (more (eqSymm e)) lastHyp))
    (introImp (changeCount (more e) lastHyp))

/-- Once the run reaches a fixed point, the final result does not
depend on the remaining amount of time. -/
theorem frozenTail (i : Term) (h : D T Γ (graph (iterate f) (pairTerms j s) t))
    (fixed : D T Γ (graph f (fun _ => t) t)) :
    D T Γ (graph (iterate f) (pairTerms (.add j i) s) t) :=
  mp ((under T Γ).iff_mpr (loopAdd i t h)) (frozen i fixed)

theorem frozenLater (lt : D T Γ (.lt j i)) (h : D T Γ (graph (iterate f) (pairTerms j s) t))
    (fixed : D T Γ (graph f (fun _ => t) t)) :
    D T Γ (graph (iterate f) (pairTerms i s) t) := by
  apply withDifference lt
  intro k
  exact changeCount (eqSymm lastHyp) (frozenTail (.succ (.var k)) (more h) (more fixed))

/-! ## Reading the exact word programs -/


theorem toConst (h : D T Γ (graph f (unaryTerms s) t)) :
    D T Γ (graph f (fun _ => s) t) := by
  have e : unaryTerms s = (fun _ => s) := by
    funext k
    exact Fin.cases rfl (fun l => Fin.elim0 l) k
  rwa [e] at h

variable {m : Nat} {x y : PR m} {ts : Fin m → Term} {a b c : Term}

theorem pairRead (out : Term) (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (pair x y) ts out)
      (graph (pair (.proj 0) (.proj 1)) (pairTerms a b) out)) := by
  apply withGraphValue triangle (unaryTerms (.add a b)) _ []
  intro v _ hv
  let us := pairTerms a b
  have arg (k : Fin 2) : D T (Γ ++ [graph triangle (unaryTerms (.add a b)) (.var v)])
      (graph (.proj k) us (us k)) := eqRefl _
  exact sameOutput out (pairGraph (more hx) (more hy) hv) (pairGraph (arg 0) (arg 1) hv)

theorem oneRead (f : PR 1) (out : Term) (hx : D T Γ (graph x ts a)) :
    D T Γ (.iff (graph (one f x) ts out) (graph f (unaryTerms a) out)) :=
  compLaw f (fun _ => x) ts (unaryTerms a) out
    (fun k => Fin.cases hx (fun l => Fin.elim0 l) k)

theorem constantGraph (n : Nat) (us : Fin m → Term) :
    D T Γ (graph (constant n) us (.num n)) := by
  induction n with
  | zero => exact eqRefl _
  | succ n ih => exact incValue ih

private abbrev word : PR 1 := one first (.proj 0)
private abbrev live : PR 1 := one second (.proj 0)
private abbrev move (g : PR 2) : PR 1 :=
  pair (tl word) (two g (one pred live) (hd word))

private theorem project (h : D T Γ (graph f (unaryTerms s) t)) :
    D T Γ (graph (one f (.proj (0 : Fin 1))) (fun _ => s) t) :=
  oneGraph (x := .proj 0) (eqRefl s) h

/-- The word is exhausted, irrespective of the final state code. -/
theorem advanceEmpty (g : PR 2) (hw : D T Γ (graph first (unaryTerms s) .zero)) :
    D T Γ (graph (advance g) (fun _ => s) s) :=
  mp ((under T Γ).iff_mpr
    (chooseZeroBranch (.proj 0) (chooseZero live (.proj 0) (move g)) s (project hw)))
    (eqRefl s)

private theorem sameChoice (p : PR m)
    (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts a)) :
    D T Γ (graph (chooseZero p x y) ts a) := by
  let H := under T Γ
  refine H.mp (H.or_elim (introImp ?_) (introImp ?_)) (H.imp_id (.neg (graph p ts .zero)))
  · exact mp ((under T _).iff_mpr (chooseZeroBranch x y a lastHyp)) (more hx)
  · exact mp ((under T _).iff_mpr (chooseNonzeroBranch x y a lastHyp)) (more hy)

/-- An absent state freezes iteration, including with a nonempty suffix. -/
theorem advanceFailed (g : PR 2) (hs : D T Γ (graph second (unaryTerms s) .zero)) :
    D T Γ (graph (advance g) (fun _ => s) s) := by
  have hi : D T Γ (graph (.proj 0) (fun _ : Fin 1 => s) s) := eqRefl s
  exact sameChoice word hi
    (mp ((under T Γ).iff_mpr (chooseZeroBranch (.proj 0) (move g) s (project hs))) hi)

/-- Read the actual transition on a live state and a nonempty word.
Here a is the next digit, c the tail, b the untagged state, and t the
complete option code returned by the transition. In particular t may be
zero for an illegal digit or one for a consumed refusal. -/
theorem advanceStep {g : PR 2} {w : Term} (out : Term)
    (hw : D T Γ (graph first (unaryTerms s) (.succ w)))
    (hs : D T Γ (graph second (unaryTerms s) (.succ b)))
    (head : D T Γ (graph first (unaryTerms w) a))
    (tail : D T Γ (graph second (unaryTerms w) c))
    (step : D T Γ (graph g (pairTerms b a) t)) :
    D T Γ (.iff (graph (advance g) (fun _ => s) out)
      (graph (pair (.proj 0) (.proj 1)) (pairTerms c t) out)) := by
  apply iffTrans
    (chooseSuccBranch (.proj 0) (chooseZero live (.proj 0) (move g)) out (project hw))
  apply iffTrans (chooseSuccBranch (.proj 0) (move g) out (project hs))
  have raw := oneGraph (project hw) (predGraphSucc w)
  have state := oneGraph (project hs) (predGraphSucc b)
  have next := mp ((under T Γ).iff_mpr (twoLaw g t state (oneGraph raw head))) step
  exact pairRead out (oneGraph raw tail) next

theorem decode {w l : Term}
    (h : D T Γ (graph (pair (.proj 0) (.proj 1)) (pairTerms w l) s)) :
    D T Γ (graph first (unaryTerms s) w) ∧ D T Γ (graph second (unaryTerms s) l) :=
  decodePair h (eqRefl w) (eqRefl l)

private abbrev startPair (initial : Nat) : PR 1 := pair (.proj 0) (constant (initial + 1))

theorem iterateRead (g : PR 2) (initial : Nat) (w out : Term)
    (h : D T Γ (graph (startPair initial) (unaryTerms w) s)) :
    D T Γ (.iff (graph (Words.iteratePR g initial) (unaryTerms w) out)
      (graph (iterate (advance g)) (pairTerms w s) out)) :=
  twoLaw _ _ (x := .proj 0) (a := w) (eqRefl _) h

theorem resultRead (g : PR 2) (initial : Nat) (w out : Term)
    (h : D T Γ (graph (Words.iteratePR g initial) (unaryTerms w) s)) :
    D T Γ (.iff (graph (Words.resultPR g initial) (unaryTerms w) out)
      (graph second (unaryTerms s) out)) :=
  oneRead second out h

theorem resultEmpty (g : PR 2) (initial : Nat) :
    D T Γ (graph (Words.resultPR g initial) (unaryTerms .zero) (.num (initial + 1))) := by
  apply withGraphValue (startPair initial) (unaryTerms .zero) _ []
  intro v _ hv
  let H := under T (Γ ++ [graph (startPair initial) (unaryTerms .zero) (.var v)])
  have run := H.mp (H.iff_mpr (iterateRead g initial .zero _ hv)) (zero _ _)
  exact H.mp (H.iff_mpr (resultRead g initial .zero _ run))
    (decodePair hv (eqRefl .zero) (constantGraph (initial + 1) _)).2

variable {g : PR 2} {w : Term}

/-- One consumed digit leaves exactly w iterations when the input code
is the successor of w. The unconsumed word is c, which need not equal w. -/
theorem iterateCons (initial : Nat) (out : Term)
    (head : D T Γ (graph first (unaryTerms w) a)) (tail : D T Γ (graph second (unaryTerms w) c))
    (step : D T Γ (graph g (pairTerms (.num initial) a) t))
    (next : D T Γ (graph (pair (.proj 0) (.proj 1)) (pairTerms c t) s)) :
    D T Γ (.iff (graph (Words.iteratePR g initial) (unaryTerms (.succ w)) out)
      (graph (iterate (advance g)) (pairTerms w s) out)) := by
  let us := unaryTerms (.succ w)
  apply withGraphValue (startPair initial) us _ []
  intro v _ hv
  let H := under T (Γ ++ [graph (startPair initial) us (.var v)])
  obtain ⟨hw, hs⟩ := decodePair hv (eqRefl (.succ w)) (constantGraph (initial + 1) us)
  have nxt := H.mp (H.iff_mpr (advanceStep s hw hs (more head) (more tail) (more step)))
    (more next)
  exact iffTrans (iterateRead g initial (.succ w) out hv) (loopStep w out nxt)

theorem resultCons (initial : Nat) (out : Term)
    (head : D T Γ (graph first (unaryTerms w) a)) (tail : D T Γ (graph second (unaryTerms w) c))
    (step : D T Γ (graph g (pairTerms (.num initial) a) t))
    (next : D T Γ (graph (pair (.proj 0) (.proj 1)) (pairTerms c t) s))
    (run : D T Γ (graph (iterate (advance g)) (pairTerms w s) u)) :
    D T Γ (.iff (graph (Words.resultPR g initial) (unaryTerms (.succ w)) out)
      (graph second (unaryTerms u) out)) :=
  resultRead g initial _ out
    (mp ((under T Γ).iff_mpr (iterateCons initial u head tail step next)) run)

/-- A last digit returns the exact transition code even if it is the
code of a blocked state. -/
theorem resultLast (initial : Nat)
    (head : D T Γ (graph first (unaryTerms w) a)) (tail : D T Γ (graph second (unaryTerms w) .zero))
    (step : D T Γ (graph g (pairTerms (.num initial) a) t)) :
    D T Γ (graph (Words.resultPR g initial) (unaryTerms (.succ w)) t) := by
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms .zero t) _ []
  intro v _ hv
  have run := frozen w (advanceEmpty g (decode hv).1)
  exact mp ((under T _).iff_mpr
    (resultCons initial t (more head) (more tail) (more step) hv run)) (decode hv).2

/-- A failed transition rejects the entire word whatever its suffix. -/
theorem resultFailed (initial : Nat)
    (head : D T Γ (graph first (unaryTerms w) a))
    (step : D T Γ (graph g (pairTerms (.num initial) a) .zero)) :
    D T Γ (graph (Words.resultPR g initial) (unaryTerms (.succ w)) .zero) := by
  apply withGraphValue second (unaryTerms w) _ []
  intro k _ tail
  apply withGraphValue (pair (.proj 0) (.proj 1)) (pairTerms (.var k) .zero) _ []
  intro v _ hv
  have run := frozen w (advanceFailed g (decode hv).2)
  exact mp ((under T _).iff_mpr
    (resultCons initial .zero (more (more head)) (more tail) (more (more step)) hv run)) (decode hv).2

/-! ## Strict descent for a nonstationary advance -/

private theorem moveLower
    (hw : D T Γ (graph first (unaryTerms s) (.succ w)))
    (ht : D T Γ (graph first (unaryTerms t) b))
    (run : D T Γ (graph (move g) (fun _ => s) t)) :
    D T Γ (.lt b (.succ w)) := by
  let xs : Fin 1 → Term := fun _ => s
  let op := two g (one pred live) (hd word)
  apply withGraphValue (tl word) xs _ []
  intro i _ tail
  apply withGraphValue op xs _ []
  intro j _ val
  have left := (decodePair (more (more run)) (more tail) val).1
  have same := compileFunctional first _ _ _ _ left (more (more ht))
  exact tl_lt (more (more (project hw))) (graphEqOutput (tl word) xs same (more tail))

private theorem advanceNonempty
    (hw : D T Γ (graph first (unaryTerms s) (.succ w)))
    (ht : D T Γ (graph first (unaryTerms t) b))
    (run : D T Γ (graph (advance g) (fun _ => s) t)) :
    D T Γ (.or (.eq s t) (.lt b (.succ w))) := by
  let H := under T Γ
  have branch := H.mp
    (H.iff_mp (chooseSuccBranch (.proj 0) (chooseZero live (.proj 0) (move g)) t (project hw))) run
  have e := H.mp (H.iff_mp (chooseLaw live (.proj 0) (move g) _ _)) branch
  refine H.mp (H.or_elim (H.imp_syl (H.and_right _ _) (H.or_inl_imp _ _)) ?_) e
  apply introImp
  exact (under T _).or_inr (moveLower (more hw) (more ht)
    (mp ((under T _).and_right _ _) lastHyp))

/-- At every packed input, either the program is stationary or the
first projection drops strictly. No upper bound on the digit is used. -/
theorem advanceDrop
    (hw : D T Γ (graph first (unaryTerms s) a))
    (ht : D T Γ (graph first (unaryTerms t) b))
    (run : D T Γ (graph (advance g) (unaryTerms s) t)) :
    D T Γ (.or (.eq s t) (.lt b a)) := by
  let H := under T Γ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero a)))))) (lift (compareZeroLeft a))
  · apply introImp
    have eq : D T (Γ ++ [.eq .zero a]) (.eq .zero a) := lastHyp
    have stop := advanceEmpty g (graphEqOutput first _ (eqSymm eq) (more hw))
    exact (under T _).or_inl (compileFunctional (advance g) _ _ _ _ stop (more (toConst run)))
  · apply introImp
    apply withDifference (t := .zero) (u := a) lastHyp
    intro k
    let E := L2.Form.eq a (.add .zero (.succ (.var k)))
    let Δ := Γ ++ [.lt .zero a] ++ [E]
    let K := under T Δ
    have eq : D T Δ E := lastHyp
    have e := eqTrans eq (lift (.ax (.pa4 .zero (.var k))))
    have next := advanceNonempty (graphEqOutput first _ e (more (more hw)))
      (more (more ht)) (more (more (toConst run)))
    exact K.mp (K.or_elim (K.or_inl_imp _ _)
      (K.imp_syl (ltRwRight b (eqSymm e)) (K.or_inr_imp _ _))) next

/-- Elimination rule for the descent hypothesis of the common saturation
argument. The output and its new first coordinate are obtained by totality. -/
theorem advanceDrops (g : PR 2) {Γ : List L2.Form} {s y : Term} {goal : L2.Form}
    (head : D T Γ (graph first (unaryTerms s) y))
    (stop : ∀ Δ, (∀ p ∈ Γ, p ∈ Δ) → D T Δ (graph (advance g) (unaryTerms s) s) → D T Δ goal)
    (drop : ∀ Δ, (∀ p ∈ Γ, p ∈ Δ) → ∀ t u, D T Δ (graph (advance g) (unaryTerms s) t) →
      D T Δ (graph first (unaryTerms t) u) → D T Δ (.lt u y) → D T Δ goal) :
    D T Γ goal := by
  apply withGraphValue (advance g) (unaryTerms s) _ []
  intro v _ hv
  apply withGraphValue first (unaryTerms (.var v)) _ []
  intro k _ hk
  let Δ := Γ ++ [graph (advance g) (unaryTerms s) (.var v)]
    ++ [graph first (unaryTerms (.var v)) (.var k)]
  have sub (q : L2.Form) : ∀ p ∈ Γ, p ∈ Δ ++ [q] :=
    fun _ hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  have e := advanceDrop (more (more head)) hk (more hv)
  refine mp ((under T Δ).or_elim (introImp ?_) (introImp ?_)) e
  · exact stop _ (sub _) (graphEqOutput (advance g) _ (eqSymm lastHyp) (more (more hv)))
  · exact drop _ (sub _) _ _ (more (more hv)) (more hk) lastHyp

/-! ## Reading rejection and blocked endpoints through the legal bit -/

theorem legalOfSuccess (initial : Nat)
    (h : D T Γ (graph (Words.resultPR g initial) (unaryTerms w) (.succ t))) :
    D T Γ (graph (Words.legalPR g initial) (unaryTerms w) (.num 1)) := by
  let H := under T Γ
  let p := Words.resultPR g initial
  have fail : D T Γ (.imp (graph p (unaryTerms w) .zero) (.eq (.succ t) .zero)) :=
    introImp (compileFunctional p _ _ _ _ (more h) lastHyp)
  have ok := H.mp (H.contrapos fail) (lift (.ax (.pa1 t)))
  exact H.mp (H.iff_mpr (H.mp (H.and_right _ _) (legalLaw g initial _))) ok

theorem legalEmpty (g : PR 2) (initial : Nat) :
    D T Γ (graph (Words.legalPR g initial) (unaryTerms .zero) (.num 1)) :=
  legalOfSuccess initial (resultEmpty g initial)

theorem legalBlocked (initial : Nat)
    (head : D T Γ (graph first (unaryTerms w) a))
    (tail : D T Γ (graph second (unaryTerms w) .zero))
    (step : D T Γ (graph g (pairTerms (.num initial) a) (.num 1))) :
    D T Γ (graph (Words.legalPR g initial) (unaryTerms (.succ w)) (.num 1)) :=
  legalOfSuccess initial (resultLast initial head tail step)

theorem illegal (initial : Nat)
    (head : D T Γ (graph first (unaryTerms w) a))
    (step : D T Γ (graph g (pairTerms (.num initial) a) .zero)) :
    D T Γ (graph (Words.legalPR g initial) (unaryTerms (.succ w)) .zero) :=
  let H := under T Γ
  H.mp (H.iff_mpr (H.mp (H.and_left _ _) (legalLaw g initial _))) (resultFailed initial head step)

end Aperture.Graded.Port.Numerical.Iteration
