import GradedClocks.ClosedOpening.Numerical.Programs
import GradedClockArithmetic.ClosedOpening.ConeForm
import GradedClockArithmetic.ClosedOpening.Subtraction
import L2Logic.ConeUnion
import L2Logic.PRGraphSuccessor
import L2Logic.PRGraphCompose
import L2Logic.ArithmeticOrderLemmas
import L2Logic.PRWellFoundedness

/-!
# Reading the actual word union and padded order inside the object theory

Search terms · Hilbert derivation | nonstandard inputs | chooseZero |
primitive recursive graph composition | invalid pad | two constituents

Inputs and outputs are arbitrary arithmetic terms. In particular, evaluating
a selector at a nonzero input uses totality for its whole recursion trace,
and evaluating its composition requires a graph even for the unused branch.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ProgramLaws
open Aperture.Bridge Aperture.Code
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation

variable {T : L2.Form → Prop} {Γ : List L2.Form} {m : Nat}

private theorem more {p : L2.Form} {Δ : List L2.Form} (h : D T Γ p) :
    D T (Γ ++ Δ) p := weaken h (fun _ hq => List.mem_append_left _ hq)

private theorem lastHyp {p : L2.Form} : D T (Γ ++ [p]) p :=
  hyp (List.mem_append_right _ (List.mem_singleton_self _))

private abbrev pick : PR 3 := .recN (.proj (0 : Fin 2)) (.proj 3)

variable {x y z : PR m} {ts : Fin m → Term} {a b c : Term}

private theorem arguments (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b))
    (hz : D T Γ (graph z ts c)) :
    ∀ i : Fin 3, D T Γ (graph
      (Fin.cases (motive := fun _ => PR m) x (Fin.cases y (fun _ => z)) i)
      ts (Fin.cases (motive := fun _ => Term) a (pairTerms b c) i)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact hy
    · exact Fin.cases hz (fun j => Fin.elim0 j) k

theorem chooseAtZero (hx : D T Γ (graph x ts .zero)) (hy : D T Γ (graph y ts b))
    (hz : D T Γ (graph z ts c)) : D T Γ (graph (chooseZero x y z) ts b) :=
  graphCompIntro pick _ _ _ _ (arguments hx hy hz)
    (graphRecZeroIntro (.proj 0) (.proj 3) (pairTerms b c) b (eqRefl b))

theorem chooseAtSucc (hx : D T Γ (graph x ts (.succ a))) (hy : D T Γ (graph y ts b))
    (hz : D T Γ (graph z ts c)) : D T Γ (graph (chooseZero x y z) ts c) := by
  apply graphCompIntro pick _ _ _ _ (arguments hx hy hz)
  apply withGraphValue pick (Fin.cases a (pairTerms b c)) _ []
  intro v _ hv
  exact graphRecSuccIntro (.proj 0) (.proj 3) (pairTerms b c) a (.var v) c hv (eqRefl c)

/-- Totality of the source and functionality of the target turn a graph
inclusion, stable under hypotheses, into an object biconditional. -/
theorem graphIffOfMap (p q : PR m) (us : Fin m → Term) (out : Term)
    (run : ∀ {Δ : List L2.Form} {u : Term}, (∀ f ∈ Γ, f ∈ Δ) →
      D T Δ (graph q us u) → D T Δ (graph p us u)) :
    D T Γ (.iff (graph p us out) (graph q us out)) := by
  apply iffIntro
  · apply introImp
    have hp : D T (Γ ++ [graph p us out]) (graph p us out) := lastHyp
    apply withGraphValue q us _ []
    intro v _ hq
    have hv := run (fun _ hf => List.mem_append_left _ (List.mem_append_left _ hf)) hq
    exact graphEqOutput q us (compileFunctional p _ us _ _ hv (more hp)) hq
  · exact introImp (run (fun _ hf => List.mem_append_left _ hf) lastHyp)

theorem chooseZeroBranch (y z : PR m) (out : Term) (hx : D T Γ (graph x ts .zero)) :
    D T Γ (.iff (graph (chooseZero x y z) ts out) (graph y ts out)) := by
  apply graphIffOfMap
  intro Δ u he hy
  apply withGraphValue z ts _ []
  intro v _ hz
  exact chooseAtZero (more (weaken hx he)) (more hy) hz

theorem chooseSuccBranch (y z : PR m) (out : Term) (hx : D T Γ (graph x ts (.succ a))) :
    D T Γ (.iff (graph (chooseZero x y z) ts out) (graph z ts out)) := by
  apply graphIffOfMap
  intro Δ u he hz
  apply withGraphValue y ts _ []
  intro v _ hy
  exact chooseAtSucc (more (weaken hx he)) hy (more hz)

/-- Object-level nonzero elimination. The predecessor need not be a numeral. -/
theorem chooseNonzeroBranch (y z : PR m) (out : Term)
    (hx : D T Γ (.neg (graph x ts .zero))) :
    D T Γ (.iff (graph (chooseZero x y z) ts out) (graph z ts out)) := by
  apply withGraphValue x ts _ []
  intro v _ hv
  let Δ := Γ ++ [graph x ts (.var v)]
  let H := under T Δ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero (.var v))))))) (lift (compareZeroLeft (.var v)))
  · apply introImp
    have h : D T (Δ ++ [.eq .zero (.var v)]) (.eq .zero (.var v)) := lastHyp
    exact mp (mp ((under T _).ex_falso _ _) (more (more hx)))
      (graphEqOutput x ts (eqSymm h) (more hv))
  · apply introImp
    let Ξ := Δ ++ [L2.Form.lt .zero (.var v)]
    have h : D T Ξ (.lt .zero (.var v)) := lastHyp
    apply withDifference h
    intro d
    let E := L2.Form.eq (.var v) (.add .zero (.succ (.var d)))
    have e : D T (Ξ ++ [E]) E := lastHyp
    exact chooseSuccBranch y z out
      (graphEqOutput x ts (eqTrans e (lift (.ax (.pa4 .zero (.var d))))) (more (more hv)))

/-- The composition rule as a single object formula in the current context. -/
theorem compLaw {k : Nat} (f : PR k) (gs : Fin k → PR m) (us : Fin m → Term)
    (vs : Fin k → Term) (out : Term) (ds : ∀ i, D T Γ (graph (gs i) us (vs i))) :
    D T Γ (.iff (graph (.comp f gs) us out) (graph f vs out)) := by
  apply iffIntro
  · apply introImp
    exact (graphCompValues f gs us vs out (fun i => more (ds i))).mp lastHyp
  · exact introImp (graphCompIntro f gs us vs out (fun i => more (ds i)) lastHyp)

private theorem casesOn (p : L2.Form) {q : L2.Form}
    (yes : D T (Γ ++ [p]) q) (no : D T (Γ ++ [.neg p]) q) : D T Γ q :=
  let H := under T Γ
  H.mp (H.or_elim (introImp yes) (introImp no)) (H.imp_id _)

private theorem reflIff (p : L2.Form) : D T Γ (.iff p p) :=
  iffIntro ((under T Γ).imp_id p) ((under T Γ).imp_id p)

def branches (p yes no : L2.Form) : L2.Form :=
  .or (.and p yes) (.and (.neg p) no)

private theorem splitIff (p : L2.Form) {a yes no : L2.Form}
    (h : D T (Γ ++ [p]) (.iff a yes)) (k : D T (Γ ++ [.neg p]) (.iff a no)) :
    D T Γ (.iff a (branches p yes no)) := by
  let H := under T Γ
  apply iffIntro
  · apply casesOn p
    · apply introImp
      let K := under T ((Γ ++ [p]) ++ [a])
      exact K.or_inl (K.and_intro (more lastHyp) (K.mp (K.iff_mp (more h)) lastHyp))
    · apply introImp
      let K := under T ((Γ ++ [.neg p]) ++ [a])
      exact K.or_inr (K.and_intro (more lastHyp) (K.mp (K.iff_mp (more k)) lastHyp))
  · refine H.or_elim ?_ ?_
    · have hp := H.and_left p yes
      have hy := H.and_right p yes
      exact H.imp_mp_ctx (H.imp_syl hp (introImp ((under T _).iff_mpr h))) hy
    · have hp := H.and_left (.neg p) no
      have hn := H.and_right (.neg p) no
      exact H.imp_mp_ctx (H.imp_syl hp (introImp ((under T _).iff_mpr k))) hn

theorem chooseLaw (u v w : PR m) (us : Fin m → Term) (out : Term) :
    D T Γ (.iff (graph (chooseZero u v w) us out)
      (branches (graph u us .zero) (graph v us out) (graph w us out))) :=
  splitIff _ (chooseZeroBranch v w out lastHyp) (chooseNonzeroBranch v w out lastHyp)

private theorem trueIff {p q : L2.Form} (hp : D T Γ p) (hq : D T Γ q) :
    D T Γ (.iff p q) := iffIntro (introImp (more hq)) (introImp (more hp))

private theorem oneValue (us : Fin m → Term) :
    D T Γ (graph (inc .zero) us (.num 1)) :=
  graphCompIntro .succ (fun _ => .zero) us (fun _ => .zero) (.num 1)
    (fun _ => eqRefl _) (eqRefl _)

private theorem excludeOne (h : D T Γ (graph x ts .zero)) :
    D T Γ (.neg (graph x ts (.num 1))) := by
  have e : D T Γ (.imp (graph x ts (.num 1)) (.eq (.num 1) .zero)) :=
    introImp (compileFunctional x _ ts _ _ lastHyp (more h))
  exact mp ((under T Γ).contrapos e) (lift (.ax (.pa1 .zero)))

private theorem excludeZero (h : D T Γ (graph x ts (.num 1))) :
    D T Γ (.neg (graph x ts .zero)) := by
  have e : D T Γ (.imp (graph x ts .zero) (.eq (.num 1) .zero)) :=
    introImp (compileFunctional x _ ts _ _ (more h) lastHyp)
  exact mp ((under T Γ).contrapos e) (lift (.ax (.pa1 .zero)))

private theorem unaryProj (f : PR 1) (i : Fin m) (us : Fin m → Term) (out : Term) :
    D T Γ (.iff (graph (one f (.proj i)) us out) (graph f (fun _ => us i) out)) :=
  compLaw f (fun _ => .proj i) us (fun _ => us i) out (fun _ => eqRefl _)

private theorem negIff {p q : L2.Form} (h : D T Γ (.iff p q)) :
    D T Γ (.iff (.neg p) (.neg q)) :=
  let H := under T Γ
  iffIntro (H.contrapos (H.iff_mpr h)) (H.contrapos (H.iff_mp h))

private theorem reverseIff {p q : L2.Form} (h : D T Γ (.iff p q)) :
    D T Γ (.iff q p) :=
  let H := under T Γ
  iffIntro (H.iff_mpr h) (H.iff_mp h)

/-- A nonzero result, including code one for a blocked endpoint, gives
the literal output one of the live test. -/
private theorem liveLaw (t : Term) :
    D T Γ (.and
      (.iff (graph liveTest (fun _ => t) .zero) (graph second (fun _ => t) .zero))
      (.iff (graph liveTest (fun _ => t) (.num 1))
        (.neg (graph second (fun _ => t) .zero)))) := by
  let us : Fin 1 → Term := fun _ => t
  let u : PR 1 := one second (.proj 0)
  apply casesOn (graph second us .zero)
  · let Δ := Γ ++ [graph second us .zero]
    have e : D T Δ (graph second us .zero) := lastHyp
    have h : D T Δ (graph u us .zero) :=
      mp ((under T Δ).iff_mpr (unaryProj second 0 us _)) e
    have hz : D T Δ (graph liveTest us .zero) :=
      mp ((under T Δ).iff_mpr (chooseZeroBranch .zero (inc .zero) .zero h)) (eqRefl _)
    exact (under T Δ).and_intro (trueIff hz e)
      (iffNegated (excludeOne hz) (mp ((under T Δ).dni _) e))
  · let Δ := Γ ++ [.neg (graph second us .zero)]
    have e : D T Δ (.neg (graph second us .zero)) := lastHyp
    have h : D T Δ (.neg (graph u us .zero)) :=
      mp ((under T Δ).contrapos ((under T Δ).iff_mp (unaryProj second 0 us _))) e
    have ho : D T Δ (graph liveTest us (.num 1)) :=
      mp ((under T Δ).iff_mpr (chooseNonzeroBranch .zero (inc .zero) (.num 1) h))
        (oneValue _)
    exact (under T Δ).and_intro (iffNegated (excludeZero ho) e) (trueIff ho e)

theorem legalLaw (f : PR 2) (initial : Nat) (us : Fin 1 → Term) :
    D T Γ (.and
      (.iff (graph (Words.legalPR f initial) us .zero)
        (graph (Words.resultPR f initial) us .zero))
      (.iff (graph (Words.legalPR f initial) us (.num 1))
        (.neg (graph (Words.resultPR f initial) us .zero)))) := by
  let it := Words.iteratePR f initial
  apply withGraphValue it us _ []
  intro v _ hv
  let Δ := Γ ++ [graph it us (.var v)]
  let H := under T Δ
  have g : D T Δ (.iff (graph second (fun _ => .var v) .zero)
      (graph (Words.resultPR f initial) us .zero)) :=
    reverseIff (compLaw second (fun _ => it) us (fun _ => .var v) .zero (fun _ => hv))
  have l := liveLaw (T := T) (Γ := Δ) (.var v)
  have c (o : Term) := compLaw liveTest (fun _ => it) us (fun _ => .var v) o (fun _ => hv)
  exact H.and_intro
    (iffTrans (c .zero) (iffTrans (H.mp (H.and_left _ _) l) g))
    (iffTrans (c (.num 1)) (iffTrans (H.mp (H.and_right _ _) l) (negIff g)))

def isBit (p : PR m) (us : Fin m → Term) : L2.Form :=
  .iff (graph p us (.num 1)) (.neg (graph p us .zero))

theorem legalBit (f : PR 2) (initial : Nat) (us : Fin 1 → Term) :
    D T Γ (isBit (Words.legalPR f initial) us) := by
  let H := under T Γ
  have l := legalLaw (T := T) (Γ := Γ) f initial us
  exact iffTrans (H.mp (H.and_right _ _) l) (negIff (reverseIff (H.mp (H.and_left _ _) l)))

private theorem unionBit (u v : PR m) (us : Fin m → Term) (hv : D T Γ (isBit v us)) :
    D T Γ (isBit (chooseZero u v (constant 1)) us) := by
  apply casesOn (graph u us .zero)
  · have e : D T (Γ ++ [graph u us .zero]) (graph u us .zero) := lastHyp
    exact iffTrans (chooseZeroBranch v (constant 1) (.num 1) e)
      (iffTrans (more hv) (negIff (reverseIff (chooseZeroBranch v (constant 1) .zero e))))
  · let Δ := Γ ++ [.neg (graph u us .zero)]
    have e : D T Δ (.neg (graph u us .zero)) := lastHyp
    have h := mp ((under T Δ).iff_mpr (chooseNonzeroBranch v (constant 1) (.num 1) e))
      (oneValue us)
    exact trueIff h (excludeZero h)

private theorem unionLaw (u v : PR m) (us : Fin m → Term) (hu : D T Γ (isBit u us)) :
    D T Γ (.iff (graph (chooseZero u v (constant 1)) us (.num 1))
      (.or (graph u us (.num 1)) (graph v us (.num 1)))) := by
  apply casesOn (graph u us .zero)
  · let Δ := Γ ++ [graph u us .zero]
    let H := under T Δ
    have e : D T Δ (graph u us .zero) := lastHyp
    exact iffTrans (chooseZeroBranch v (constant 1) (.num 1) e)
      (iffIntro (H.or_inr_imp _ _) (H.or_elim (H.mp (H.ex_falso _ _) (excludeOne e))
        (H.imp_id _)))
  · let Δ := Γ ++ [.neg (graph u us .zero)]
    let H := under T Δ
    have e : D T Δ (.neg (graph u us .zero)) := lastHyp
    exact trueIff (mp (H.iff_mpr (chooseNonzeroBranch v (constant 1) (.num 1) e))
      (oneValue us)) (H.or_inl (H.mp (H.iff_mpr (more hu)) e))

def acceptsF (n d : Nat) (t : Term) : L2.Form :=
  graph (acceptedPR n d) (fun _ => t) (.num 1)

theorem acceptedBit (n d : Nat) (us : Fin 1 → Term) :
    D T Γ (isBit (acceptedPR n d) us) := by
  cases n with
  | zero => exact legalBit (arrowNextPR d) _ us
  | succ k =>
    exact unionBit (arrowWordPR d) (decoratedPR (k+1) d) us
      (legalBit (boardNextPR (k+1) d) _ us)

theorem acceptedArrow (d : Nat) (t : Term) :
    D T Γ (.iff (acceptsF 0 d t) (graph (arrowWordPR d) (fun _ => t) (.num 1))) :=
  reflIff _

theorem acceptedUnion (k d : Nat) (t : Term) :
    D T Γ (.iff (acceptsF (k+1) d t)
      (.or (graph (arrowWordPR d) (fun _ => t) (.num 1))
           (graph (decoratedPR (k+1) d) (fun _ => t) (.num 1)))) :=
  unionLaw (arrowWordPR d) (decoratedPR (k+1) d) (fun _ => t)
    (legalBit (arrowNextPR d) _ _)

/-! Literal equality and strict-inequality gates on arbitrary evaluated arguments. -/

theorem twoLaw (f : PR 2) (out : Term) (hx : D T Γ (graph x ts a))
    (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (two f x y) ts out) (graph f (pairTerms a b) out)) := by
  apply compLaw f _ _ (pairTerms a b)
  intro i
  exact Fin.cases hx (fun j => Fin.cases hy (fun k => Fin.elim0 k) j) i

theorem subLaw (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (sub x y) ts .zero) (.neg (.lt b a))) :=
  iffTrans (twoLaw minus .zero hy hx) (minusGraphZero b a)

private theorem zeroOfSum (h : D T Γ (.eq (.add a b) .zero)) :
    D T Γ (.eq a .zero) := by
  let H := under T Γ
  refine H.mp (H.or_elim ?_ (H.or_elim ?_ (H.mp (H.ex_falso _ _)
    (lift (.ax (.ltZero a)))))) (lift (compareZeroLeft a))
  · exact introImp (eqSymm lastHyp)
  · apply introImp
    have l : D T (Γ ++ [.lt .zero a]) (.lt .zero a) := lastHyp
    have bad := mp (ltRwRight .zero (more h)) (ltAddRight l b)
    exact mp (mp ((under T _).ex_falso _ _) (lift (.ax (.ltZero .zero)))) bad

private theorem addZero (hx : D T Γ (graph x ts .zero))
    (hy : D T Γ (graph y ts .zero)) : D T Γ (graph (add x y) ts .zero) :=
  mp ((under T Γ).iff_mpr (twoLaw plus .zero hy hx))
    ((graphPlusEquiv .zero .zero .zero).mpr (lift (.ax (.pa3 .zero))))

private theorem sumZero (h : D T Γ (graph (add x y) ts .zero)) :
    D T Γ (.and (graph x ts .zero) (graph y ts .zero)) := by
  apply withGraphValue x ts _ []
  intro v _ hv
  apply withGraphValue y ts _ []
  intro w _ hw
  have e := (graphPlusEquiv (.var v) (.var w) .zero).mp
    (mp ((under T _).iff_mp (twoLaw plus .zero hw (more hv))) (more (more h)))
  exact (under T _).and_intro
    (graphEqOutput x ts (zeroOfSum e) (more hv))
    (graphEqOutput y ts (zeroOfSum (eqTrans (lift (addComm _ _)) e)) hw)

private theorem selfSub (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts a)) :
    D T Γ (graph (sub x y) ts .zero) :=
  mp ((under T Γ).iff_mpr (twoLaw minus .zero hy hx)) (minusGraphSelf a)

theorem eqGuard (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (add (sub x y) (sub y x)) ts .zero) (.eq a b)) := by
  apply iffIntro
  · apply introImp
    let p := graph (add (sub x y) (sub y x)) ts .zero
    let Δ := Γ ++ [p]
    let H := under T Δ
    have ep : D T Δ p := lastHyp
    have e := sumZero ep
    have ba := H.mp (H.iff_mp (subLaw (more hx) (more hy))) (H.mp (H.and_left _ _) e)
    have ab := H.mp (H.iff_mp (subLaw (more hy) (more hx))) (H.mp (H.and_right _ _) e)
    exact H.mp (H.or_elim (H.imp_id _) (H.or_elim
      (H.mp (H.ex_falso _ _) ab) (H.mp (H.ex_falso _ _) ba))) (lift (compareTotal a b))
  · apply introImp
    have h : D T (Γ ++ [.eq a b]) (.eq a b) := lastHyp
    have hx' := graphEqOutput x ts h (more hx)
    exact addZero (selfSub hx' (more hy)) (selfSub (more hy) hx')

/-- The actual PR equality test in the relation compiler, with the two
input graphs supplied in the current context. -/
theorem eqLaw (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (eqIf x y (inc .zero) .zero) ts (.num 1)) (.eq a b)) := by
  let u := add (sub x y) (sub y x)
  apply iffTrans _ (eqGuard hx hy)
  apply casesOn (graph u ts .zero)
  · exact iffTrans (chooseZeroBranch (inc .zero) .zero (.num 1) lastHyp)
      (trueIff (oneValue _) lastHyp)
  · have bad : D T (Γ ++ [.neg (graph u ts .zero)]) (graph .zero ts .zero) := eqRefl _
    exact iffTrans (chooseNonzeroBranch (inc .zero) .zero (.num 1) lastHyp)
      (iffNegated (excludeOne bad) lastHyp)

theorem eqIfLaw (u v : PR m) (out : Term) (hx : D T Γ (graph x ts a))
    (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (eqIf x y u v) ts out)
      (branches (.eq a b) (graph u ts out) (graph v ts out))) := by
  have h := eqGuard hx hy
  apply splitIff
  · let H := under T (Γ ++ [.eq a b])
    exact chooseZeroBranch u v out (H.mp (H.iff_mpr (more h)) lastHyp)
  · let H := under T (Γ ++ [.neg (.eq a b)])
    exact chooseNonzeroBranch u v out (H.mp (H.contrapos (H.iff_mp (more h))) lastHyp)

theorem eqRead (u : PR m) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (eqIf u y (inc .zero) .zero) ts (.num 1)) (graph u ts b)) := by
  apply withGraphValue u ts _ []
  intro v _ hv
  apply iffTrans (eqLaw hv (more hy))
  exact iffIntro (introImp (graphEqOutput u ts lastHyp (more hv)))
    (introImp (compileFunctional u _ ts _ _ (more hv) lastHyp))

theorem incValue (hx : D T Γ (graph x ts a)) : D T Γ (graph (inc x) ts (.succ a)) :=
  graphCompIntro .succ (fun _ => x) ts (fun _ => a) (.succ a) (fun _ => hx) (eqRefl _)

/-- Read a numerical box and stack pair. The pair graph alone does not
assert reachability. Pair code zero can denote a blocked result. -/
theorem endsAtLaw (f : PR 2) (us : Fin 3 → Term) (s : Term)
    (h : D T Γ (graph (pair (.proj 1) (.proj 2)) us s)) :
    D T Γ (.iff ((ConeForm.endsAt f).compile us)
      (graph (Words.resultPR f (stateCode start)) (fun _ => us 0) (.succ s))) :=
  let p := Words.resultPR f (stateCode start)
  iffTrans (eqRead (one p (.proj 0)) (incValue h)) (unaryProj p 0 us (.succ s))

/-- A stack-bearing endpoint is a legal prefix. A positive result need
not store a stack, since a consumed invalid Build may return blocked. -/
theorem endsAtLegal (f : PR 2) (us : Fin 3 → Term) :
    D T Γ (.imp ((ConeForm.endsAt f).compile us)
      ((ConeForm.history f).compile (fun _ => us 0))) := by
  apply introImp
  let q : PR 3 := pair (.proj 1) (.proj 2)
  let p := Words.resultPR f (stateCode start)
  let ws : Fin 1 → Term := fun _ => us 0
  apply withGraphValue q us _ []
  intro v _ hv
  let Δ := Γ ++ [(ConeForm.endsAt f).compile us] ++ [graph q us (.var v)]
  let H := under T Δ
  have e : D T Δ (graph p ws (.succ (.var v))) :=
    H.mp (H.iff_mp (endsAtLaw f us _ hv)) (more lastHyp)
  have fail : D T Δ (.imp (graph p ws .zero) (.eq (.succ (.var v)) .zero)) :=
    introImp (compileFunctional p _ ws _ _ (more e) lastHyp)
  have ok := H.mp (H.contrapos fail) (lift (.ax (.pa1 (.var v))))
  exact H.mp (H.iff_mpr (H.mp (H.and_right _ _) (legalLaw f (stateCode start) ws))) ok

/-! The numerical padding is read by literal arithmetic comparison. -/

theorem ltGuard (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (.lt a b) (.neg (graph (sub y x) ts .zero))) :=
  let H := under T Γ
  iffTrans (iffIntro (H.dni _) (H.dne _)) (reverseIff (negIff (subLaw hy hx)))

private theorem yes {p : L2.Form} {out : Term} (v w : PR m)
    (h : D T Γ (.iff p (.neg (graph x ts .zero)))) (hp : D T Γ p) :
    D T Γ (.iff (graph (chooseZero x v w) ts out) (graph w ts out)) :=
  chooseNonzeroBranch _ _ _ (mp ((under T Γ).iff_mp h) hp)

private theorem no {p : L2.Form} {out : Term} (v w : PR m)
    (h : D T Γ (.iff p (.neg (graph x ts .zero)))) (hp : D T Γ (.neg p)) :
    D T Γ (.iff (graph (chooseZero x v w) ts out) (graph v ts out)) :=
  let H := under T Γ
  chooseZeroBranch _ _ _ (H.mp (H.dne _) (H.mp (H.contrapos (H.iff_mpr h)) hp))

theorem ltIfLaw (u v : PR m) (out : Term) (hx : D T Γ (graph x ts a))
    (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (ltIf x y u v) ts out)
      (branches (.lt a b) (graph u ts out) (graph v ts out))) :=
  splitIff _ (yes v u (more (ltGuard hx hy)) lastHyp) (no v u (more (ltGuard hx hy)) lastHyp)

private theorem chooseOr {p : L2.Form} (v : PR m)
    (h : D T Γ (.iff p (.neg (graph x ts .zero)))) :
    D T Γ (.iff (graph (chooseZero x v (inc .zero)) ts (.num 1))
      (.or p (graph v ts (.num 1)))) := by
  apply casesOn p
  · let H := under T (Γ ++ [p])
    exact iffTrans (yes v (inc .zero) (more h) lastHyp)
      (trueIff (oneValue ts) (H.or_inl lastHyp))
  · let H := under T (Γ ++ [.neg p])
    exact iffTrans (no v (inc .zero) (more h) lastHyp)
      (iffIntro (H.or_inr_imp _ _) (H.or_elim (H.mp (H.ex_falso _ _) lastHyp) (H.imp_id _)))

private theorem chooseAnd {p : L2.Form} (w : PR m)
    (h : D T Γ (.iff p (.neg (graph x ts .zero)))) :
    D T Γ (.iff (graph (chooseZero x .zero w) ts (.num 1))
      (.and p (graph w ts (.num 1)))) := by
  apply casesOn p
  · let H := under T (Γ ++ [p])
    exact iffTrans (yes .zero w (more h) lastHyp)
      (iffIntro (introImp ((under T _).and_intro (more lastHyp) lastHyp)) (H.and_right _ _))
  · let H := under T (Γ ++ [.neg p])
    have bad : D T (Γ ++ [.neg p]) (graph .zero ts .zero) := eqRefl _
    exact iffTrans (no .zero w (more h) lastHyp)
      (iffNegated (excludeOne bad) (H.mp (H.contrapos (H.and_left _ _)) lastHyp))

theorem ltLaw (hx : D T Γ (graph x ts a)) (hy : D T Γ (graph y ts b)) :
    D T Γ (.iff (graph (ltIf x y (inc .zero) .zero) ts (.num 1)) (.lt a b)) := by
  have guard := ltGuard hx hy
  apply casesOn (.lt a b)
  · exact iffTrans (yes .zero (inc .zero) (more guard) lastHyp)
      (trueIff (oneValue _) lastHyp)
  · have bad : D T (Γ ++ [.neg (.lt a b)]) (graph .zero ts .zero) := eqRefl _
    exact iffTrans (no .zero (inc .zero) (more guard) lastHyp)
      (iffNegated (excludeOne bad) lastHyp)

theorem padLaw (s t : Term) :
    D T Γ (.iff (rel (ltIf (.proj 0) (.proj 1) (inc .zero) .zero) s t) (.lt s t)) :=
  ltLaw (x := .proj 0) (y := .proj 1) (ts := pairTerms s t) (eqRefl s) (eqRefl t)

private theorem projectBit (f : PR 1) (us : Fin m → Term) (i : Fin m)
    (h : D T Γ (isBit f (fun _ => us i))) :
    D T Γ (.iff (graph f (fun _ => us i) (.num 1))
      (.neg (graph (one f (.proj i)) us .zero))) :=
  iffTrans h (negIff (reverseIff (unaryProj f i us .zero)))

private theorem comparison (f : PR 1) (s t : Term)
    (hs : D T Γ (isBit f (fun _ => s))) (ht : D T Γ (isBit f (fun _ => t))) :
    D T Γ (.iff (rel (comparePR f) s t)
      (branches (graph f (fun _ => s) (.num 1))
        (.and (graph f (fun _ => t) (.num 1)) (rel compareWords s t))
        (.or (graph f (fun _ => t) (.num 1)) (.lt s t)))) := by
  let us := pairTerms s t
  let j : PR 2 := one f (.proj 1)
  let pad : PR 2 := ltIf (.proj 0) (.proj 1) (inc .zero) .zero
  let v := chooseZero j pad (inc .zero)
  let w := chooseZero j .zero compareWords
  have a := projectBit f us 0 hs
  have b := projectBit f us 1 ht
  apply splitIff
  · exact iffTrans (yes v w (more a) lastHyp) (chooseAnd compareWords (more b))
  · exact iffTrans (no v w (more a) lastHyp)
      (iffTrans (chooseOr pad (more b)) (iffOr (reflIff _) (padLaw s t)))

/-- For arbitrary terms, reduce the exact relation used in the target WO
sentence to word membership, the ordinary arithmetic pad, and the graph
of the original extension-first comparator on two accepted inputs. -/
theorem orderLaw (n d : Nat) (s t : Term) :
    D T Γ (.iff (rel (orderPR n d) s t)
      (.or (.and (acceptsF n d s) (.and (acceptsF n d t) (rel compareWords s t)))
        (.and (.neg (acceptsF n d s)) (.or (acceptsF n d t) (.lt s t))))) :=
  comparison (acceptedPR n d) s t (acceptedBit n d _) (acceptedBit n d _)

open L2Logic.Arithmetized

/-- The second constituent is a second copy of the arrow test at level
zero. This keeps the two-input union theorem applicable by idempotence. -/
def other (n d : Nat) : Relation 1 :=
  if n = 0 then .check (arrowWordPR d) else .check (decoratedPR n d)

theorem edgeCheck (p : PR 2) (u v : Nat) :
    Cone.edge (.check p) u v = rel p (.var u) (.var v) := by
  have e : Cone.args u (fun _ : Fin 1 => .var v) = pairTerms (.var u) (.var v) := by
    funext i
    exact Fin.cases rfl (fun j => by rw [Subsingleton.elim j 0]; rfl) i
  unfold Cone.edge
  rw [e]
  rfl

theorem unionRead (n d u : Nat) :
    D T Γ (.iff (acceptsF n d (.var u))
      (Cone.atCode (Cone.union (.check (arrowWordPR d)) (other n d)) u)) := by
  have e : Cone.args u (Fin.elim0 : Fin 0 → Term) = (fun _ => Term.var u) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  unfold Cone.atCode Cone.point
  rw [e]
  cases n with
  | zero =>
    let H := under T Γ
    let q := graph (arrowWordPR d) (fun _ => .var u) (.num 1)
    exact iffTrans (acceptedArrow d (.var u))
      (iffIntro (H.or_inl_imp q q) (H.or_elim (H.imp_id q) (H.imp_id q)))
  | succ k => exact acceptedUnion k d (.var u)

private theorem invalidRead {p q r s : L2.Form}
    (e : D T Γ (.or (.and p (.and q r)) (.and (.neg p) (.or q s))))
    (h : D T Γ (.neg q)) : D T Γ (.and (.neg p) s) := by
  let H := under T Γ
  apply H.mp _ e
  apply H.or_elim
  · exact H.imp_syl (H.and_right _ _) (H.imp_syl (H.and_left _ _) (H.mp (H.ex_falso _ _) h))
  · apply introImp
    let Δ := Γ ++ [L2.Form.and (.neg p) (.or q s)]
    let K := under T Δ
    have a : D T Δ (.and (.neg p) (.or q s)) := lastHyp
    exact K.and_intro (K.mp (K.and_left _ _) a)
      (K.mp (K.or_elim (K.mp (K.ex_falso _ _) (more h)) (K.imp_id _))
        (K.mp (K.and_right _ _) a))

private theorem validRead {p q r s : L2.Form}
    (e : D T Γ (.or (.and p (.and q r)) (.and (.neg p) (.or q s))))
    (h : D T Γ p) : D T Γ r :=
  let H := under T Γ
  H.mp (H.or_elim (H.imp_syl (H.and_right _ _) (H.and_right _ _))
    (H.imp_syl (H.and_left _ _) (H.mp (H.ex_falso _ _) (H.mp (H.dni _) h)))) e

/-- Both order premises of the numerical pad theorem are discharged
on the original program. No linearity of the word comparator is needed. -/
theorem padLaws (n d : Nat) :
    Cone.PadLaws T (Cone.union (.check (arrowWordPR d)) (other n d))
      (.check compareWords) (orderPR n d) := by
  let A := Cone.union (.check (arrowWordPR d)) (other n d)
  constructor
  · intro u v
    rw [edgeCheck]
    change D T [] _
    apply introImp
    apply introImp
    let Δ := [L2.Form.neg (Cone.atCode A v), rel (orderPR n d) (.var u) (.var v)]
    let H := under T Δ
    have h : D T Δ (.neg (Cone.atCode A v)) := hyp List.mem_cons_self
    have e : D T Δ (rel (orderPR n d) (.var u) (.var v)) := hyp (.tail _ (.head _))
    have b := invalidRead (H.mp (H.iff_mp (orderLaw n d _ _)) e)
      (H.mp (H.contrapos (H.iff_mp (unionRead n d v))) h)
    exact H.and_intro (H.mp (H.contrapos (H.iff_mpr (unionRead n d u))) (H.mp (H.and_left _ _) b))
      (H.mp (H.and_right _ _) b)
  · intro u v
    rw [edgeCheck,edgeCheck]
    change D T [] _
    apply introImp
    apply introImp
    apply introImp
    let Δ := [Cone.atCode A u, Cone.atCode A v, rel (orderPR n d) (.var u) (.var v)]
    let H := under T Δ
    have h : D T Δ (Cone.atCode A u) := hyp List.mem_cons_self
    have e : D T Δ (rel (orderPR n d) (.var u) (.var v)) := hyp (.tail _ (.tail _ (.head _)))
    exact validRead (H.mp (H.iff_mp (orderLaw n d _ _)) e) (H.mp (H.iff_mpr (unionRead n d u)) h)

end Aperture.Graded.Port.Numerical.ProgramLaws
