import GradedClocks.ClosedOpening.Numerical.Fold
import GradedClocks.ClosedOpening.Numerical.Build

/-!
# Reading stored closures against the preceding certificate rows

Search terms · finite plan roster | inside plan | captured values |
stored folds | prior-row lookup | dead entries

At fixed external bounds the plan specifies a finite list of tests
on an arbitrary numerical pool. A dead entry still reads one slot.
A stored fold must refer to a previous row at the current age, with
exactly the stored body and the captured value at that slot.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code

/-- The state is the query and the unexamined suffix. A successful
test freezes the suffix while it is still nonempty. -/
private def scan (p : PR 2) : E :=
  let s : E := .proj 0
  let x := left s
  let ys := right s
  chooseZero ys s (eqIf (two p x (hd ys)) (constant 1) s (pair x (tl ys)))

private theorem scanLoop (p : PR 2) (x : Nat) (xs : List Nat) (i : Nat)
    (hi : pack xs ≤ i) :
    unary liveTest (loop (unary (scan p)) i (encode x (pack xs))) = 1 ↔
      ∃ y ∈ xs, test p x y = 1 := by
  induction xs generalizing i with
  | nil =>
    have e : unary (scan p) (encode x 0) = encode x 0 := by
      simp only [scan, clock_code]
    simp [pack, frozen e, livePair]
  | cons a xs ih =>
    have step : unary (scan p) (encode x (pack (a :: xs))) =
        if test p x a = 1 then encode x (pack (a :: xs)) else encode x (pack xs) := by
      simp only [scan, clock_code, pack]
    by_cases h : test p x a = 1
    · rw [ite_eq_left h] at step
      rw [frozen step, livePair, ite_eq_right (by simp [pack])]
      exact iff_of_true rfl ⟨a, List.mem_cons_self, h⟩
    rw [ite_eq_right h] at step
    cases i with
    | zero => simp [pack] at hi
    | succ i =>
      have lt : pack xs < pack (a :: xs) := by
        simpa [pack, decoded] using small (encode a (pack xs))
      rw [loopStep, step, ih i (by omega)]
      simp [h]

def anyPR (p : PR 2) : PR 2 :=
  one liveTest (two (iterate (scan p)) (.proj 1) (pair (.proj 0) (.proj 1)))

private theorem anyEval (p : PR 2) (x y : Nat) :
    test (anyPR p) x y = unary liveTest (loop (unary (scan p)) y (encode x y)) := by
  unfold test anyPR
  rw [runOne, runTwo, runPair, runIterate]
  rfl

theorem anyPR_exact (p : PR 2) (x : Nat) (xs : List Nat) :
    test (anyPR p) x (pack xs) = 1 ↔ ∃ y ∈ xs, test p x y = 1 := by
  rw [anyEval]
  exact scanLoop p x xs _ (Nat.le_refl _)

theorem anyPR_bit (p : PR 2) (x : Nat) (xs : List Nat) :
    test (anyPR p) x (pack xs) = 0 ∨ test (anyPR p) x (pack xs) = 1 := by
  rw [anyEval, liveTest, zeroEq, incEq]
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private def same : PR 2 := eqIf (.proj 0) (.proj 1) (constant 1) .zero
def memPR : PR 2 := anyPR same

theorem memPR_exact (x : Nat) (xs : List Nat) :
    test memPR x (pack xs) = if x ∈ xs then 1 else 0 := by
  have spec (y : Nat) : test same x y = 1 ↔ x = y := by
    unfold test same
    rw [runEq, runConstant]
    change (if x = y then 1 else 0 : Nat) = 1 ↔ _
    simp
  have h : test (anyPR same) x (pack xs) = 1 ↔ x ∈ xs := by
    simp [anyPR_exact, spec]
  unfold memPR
  split
  · exact h.mpr ‹_›
  · rename_i miss
    exact (anyPR_bit same x xs).resolve_right (fun y => miss (h.mp y))

private def checkPool (age prior : E) : List Entry → E → E
  | [], xs => chooseZero xs (constant 1) (constant 0)
  | .dead :: es, xs => chooseZero xs (constant 0) (checkPool age prior es (tl xs))
  | .val (.fold b) :: es, xs =>
    let child := pair age (pair (constant (formEncode b)) (hd xs))
    chooseZero xs (constant 0)
      (eqIf (two memPR child prior) (constant 1) (checkPool age prior es (tl xs)) (constant 0))
  | _ :: _, _ => constant 0

private def boxWord (vs : List Cell) : Nat := pack (vs.map (Graded.Code.box ∘ payload.box))

private theorem checkPool_ok {age prior xs : E} {s r : Nat} {ps : List Nat}
    (ha : unary age s = r) (hp : unary prior s = pack ps) (es : List Entry)
    (vs : List Cell) (hv : unary xs s = boxWord vs) :
    unary (checkPool age prior es xs) s = 1 ↔ captured (fun c => c.code ∈ ps) r es vs := by
  induction es generalizing vs xs with
  | nil =>
    cases vs <;> simp [checkPool, clock_code, hv, boxWord, pack, captured]
  | cons e es ih =>
    cases vs with
    | nil =>
      cases e with
      | val f => cases f <;> simp [checkPool, clock_code, hv, boxWord, pack, captured]
      | _ => simp [checkPool, clock_code, hv, boxWord, pack, captured]
    | cons v vs =>
      have tail : unary (tl xs) s = boxWord vs := by
        simp only [tlEq, hv, boxWord, List.map_cons, pack, Nat.add_sub_cancel, decoded]
      have head : unary (hd xs) s = Graded.Code.box (payload.box v) := by
        simp only [hdEq, hv, boxWord, List.map_cons, pack, Nat.add_sub_cancel, decoded]
        rfl
      have pos : unary xs s ≠ 0 := by simp [hv, boxWord, pack]
      cases e with
      | dead => rw [checkPool, zeroEq, ite_eq_right pos, captured, ih _ tail]
      | port => simp [checkPool, constEq, captured]
      | val f =>
        cases f <;> try simp [checkPool, constEq, captured]
        rw [zeroEq, ite_eq_right pos, ifEq, Graded.Code.applyTwo, pairEq, ha,
          pairEq, constEq, head, hp, memPR_exact, constEq, constEq]
        have final := ih vs tail
        split <;> simp_all [Row.code]

/-- Decode the pair consisting of the proposed row and prior table.
The closure arguments store the full plan, length and pool word. -/
private def root : E := left (.proj 0)
private def env : E := right (left (right (right root)))
private def inside (q : Plan) : E :=
  let age := left root
  let goal := left (right root)
  let values := right (right env)
  if q.base then
    eqIf (constant q.depth) (inc age)
      (eqIf (constant (formEncode q.goal)) goal
        (checkPool age (right (.proj 0)) q.pool values) (constant 0)) (constant 0)
  else constant 0

private def input (r : Nat) (b : Form) (v : Cell) (ps : List Nat) :=
  encode (Row.code ⟨r,b,v⟩) (pack ps)

private theorem inside_ok (q : Plan) (r : Nat) (b : Form) (vs : List Cell) (ps : List Nat) :
    unary (inside q) (input r b (.clos q vs) ps) = 1 ↔
    q.base = true ∧ q.depth = r+1 ∧ q.goal = b ∧
    captured (fun c => c.code ∈ ps) r q.pool vs := by
  let s := input r b (.clos q vs) ps
  have ha : unary (left root) s = r := by simp only [clock_code, root, s, input, Row.code]
  have hb : unary (left (right root)) s = formEncode b := by
    simp only [clock_code, root, s, input, Row.code]
  have hp : unary (right (.proj 0)) s = pack ps := by simp only [clock_code, s, input]
  have hv : unary (right (right env)) s = boxWord vs := by
    simp only [clock_code, env, root, s, input, Row.code, Relabel.box, Relabel.each,
      Graded.Code.box, Graded.Code.frame, boxWord, List.map_map]
  have hh := checkPool_ok ha hp q.pool vs hv
  have eg : formEncode q.goal = formEncode b ↔ q.goal = b := ⟨formEncode_inj, congrArg _⟩
  by_cases ob : q.base = true
  · rw [inside, ite_eq_left ob, ifEq, constEq, incEq, ha, ifEq, constEq, hb, constEq]
    by_cases de : q.depth = r+1 <;> by_cases be : q.goal = b <;> simp [de, be, eg, ob]
    exact hh
  · simp [inside, ob, constEq]

private def checked (q : Plan) : E :=
  eqIf (left (right env)) (constant q.pool.length) (inside q) (constant 0)

private theorem checked_ok (q : Plan) (r : Nat) (b : Form) (vs : List Cell) (ps : List Nat) :
    unary (checked q) (input r b (.clos q vs) ps) = 1 ↔
    q.base = true ∧ q.depth = r+1 ∧ q.goal = b ∧
    captured (fun c => c.code ∈ ps) r q.pool vs := by
  have len : unary (left (right env)) (input r b (.clos q vs) ps) = vs.length := by
    simp only [clock_code, env, root, input, Row.code, Relabel.box, Relabel.each,
      Graded.Code.box, Graded.Code.frame, List.length_map]
  rw [checked, ifEq, len, constEq, constEq]
  split
  · exact inside_ok _ _ _ _ _
  · rename_i h
    exact ⟨fun e => by contradiction, fun c => False.elim (h c.2.2.2.length.symm)⟩

private def lookupClosure (n d : Nat) : E :=
  eqIf (left (left (right (right root)))) (constant 4)
    (chooseZero (right (right (right root)))
      (FiniteDispatch.select planEncode checked (left env) (roster n d)) (constant 0))
    (constant 0)

private theorem closure_ok (n d r : Nat) (b : Form) (v : Cell) (ps : List Nat) :
    unary (lookupClosure n d) (input r b v ps) = 1 ↔
    closure n d (fun c => c.code ∈ ps) ⟨r,b,v⟩ := by
  rw [lookupClosure, ifEq, constEq, constEq]
  cases v with
  | clos q vs =>
    let s := input r b (.clos q vs) ps
    have ht : unary (left (left (right (right root)))) s = 4 := by
      simp only [clock_code, root, s, input, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame]
    have hc : unary (right (right (right root))) s = 0 := by
      simp only [clock_code, root, s, input, Row.code, Relabel.box, Graded.Code.box, Graded.Code.frame]
    rw [ite_eq_left ht, zeroEq, ite_eq_left hc, closure]
    have eq : unary (left env) s = planEncode q := by
      simp only [clock_code, env, root, s, input, Row.code, Relabel.box,
        Graded.Code.box, Graded.Code.frame, payload]
    by_cases valid : q.valid n d = true
    · have hit : unary (FiniteDispatch.select planEncode checked (left env) (roster n d)) s =
          unary (checked q) s :=
        FiniteDispatch.hit planEncode_inj checked (left env) _ eq ((mem_roster q).mpr valid)
      rw [hit]
      dsimp only [s]
      rw [checked_ok]
      simp [valid]
    · have miss : unary (FiniteDispatch.select planEncode checked (left env) (roster n d)) s = 0 := by
        apply FiniteDispatch.miss
        intro t h e
        obtain rfl := planEncode_inj (eq.symm.trans e)
        exact valid ((mem_roster q).mp h)
      rw [miss]
      simp [valid]
  | _ => simp (config := { decide := true }) only [clock_code, root, input, Row.code,
      Relabel.box, Graded.Code.box, Graded.Code.frame, closure] <;> try decide

def closurePR (n d : Nat) : PR 2 :=
  eqIf (one (lookupClosure n d) (pair (.proj 0) (.proj 1))) (constant 1) (constant 1) .zero

theorem closurePR_exact (n d : Nat) (p : Row) (prior : List Nat) :
    test (closurePR n d) p.code (pack prior) = 1 ↔
      closure n d (fun c => c.code ∈ prior) p := by
  obtain ⟨r, b, v⟩ := p
  unfold test closurePR
  rw [runEq, runOne, runPair, runConstant]
  change (if unary (lookupClosure n d) (input r b v prior) = 1 then 1 else 0 : Nat) = 1 ↔ _
  simp [closure_ok]

theorem closurePR_bit (n d x y : Nat) :
    test (closurePR n d) x y = 0 ∨ test (closurePR n d) x y = 1 := by
  unfold test closurePR
  rw [runEq, runConstant]
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Even on arbitrary raw fields no closure can use a false cached
summary, a forged declared length or an invalid plan. The dead values
are opaque. This check does not parse arbitrary raw numbers as boxes. -/
theorem closurePR_header (n d age body plan len values cache prior : Nat)
    (ok : test (closurePR n d)
      (encode age (encode body (Graded.Code.frame 4 (encode plan (encode len values)) cache)))
      prior = 1) :
    cache = 0 ∧ ∃ q : Plan, plan = planEncode q ∧ q.valid n d = true ∧
      q.base = true ∧ q.depth = age + 1 ∧ body = formEncode q.goal ∧ len = q.pool.length := by
  let s := encode
    (encode age (encode body (Graded.Code.frame 4 (encode plan (encode len values)) cache))) prior
  unfold test closurePR at ok
  rw [runEq, runOne, runPair, runConstant] at ok
  change (if unary (lookupClosure n d) s = 1 then 1 else 0 : Nat) = 1 at ok
  have hh : unary (lookupClosure n d) s = 1 := by simpa using ok
  have ht : unary (left (left (right (right root)))) s = 4 := by
    simp only [clock_code, root, s, Graded.Code.frame]
  have hc : unary (right (right (right root))) s = cache := by
    simp only [clock_code, root, s, Graded.Code.frame]
  have hp : unary (left env) s = plan := by
    simp only [clock_code, env, root, s, Graded.Code.frame]
  rw [lookupClosure, ifEq, constEq, ite_eq_left ht, zeroEq, hc, constEq] at hh
  split at hh
  · refine ⟨‹_›, ?_⟩
    by_cases mem : ∃ q ∈ roster n d, plan = planEncode q
    · obtain ⟨q,h,e⟩ := mem
      have hit : unary (FiniteDispatch.select planEncode checked (left env) (roster n d)) s =
          unary (checked q) s :=
        FiniteDispatch.hit planEncode_inj checked (left env) _ (hp.trans e) h
      rw [hit] at hh
      refine ⟨q,e,(mem_roster q).mp h,?_⟩
      simp only [checked, inside, clock_code, root, env, s, Graded.Code.frame] at hh
      split at hh <;> try contradiction
      split at hh
      · rename_i _ yes
        simp only [clock_code] at hh
        split at hh <;> try contradiction
        split at hh <;> try contradiction
        exact ⟨yes, ‹_›, Eq.symm ‹_›, ‹_›⟩
      · simp [constEq] at hh
    · have miss : unary (FiniteDispatch.select planEncode checked (left env) (roster n d)) s = 0 :=
        FiniteDispatch.miss _ _ _ _ (fun t h e => mem ⟨t,h,hp.symm.trans e⟩)
      rw [miss] at hh
      contradiction
  · contradiction

/-- A genuine inside plan with one dead entry followed by a stored
numeral. The latter slot alone needs a matching row. -/
theorem closurePR_slots (n : Nat) (x y : Cell) (prior : List Nat) :
    let q : Plan := ⟨0, 1, .out, [.dead, .val .numeral], true⟩
    test (closurePR n 3) (Row.code ⟨0,.out,.clos q [x,y]⟩) (pack prior) = 1 ↔
      Row.code ⟨0,numberBody,y⟩ ∈ prior := by
  dsimp only
  rw [closurePR_exact]
  simp [closure, Plan.valid, Form.numeral, Entry.check, Form.check, Form.fits,
    Form.plain, Form.flat, Form.heightCode, Form.level, captured, numberBody]

end Aperture.Graded.Port.Numerical.Fold

namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Bridge Aperture.Code

/-- Public structural equations for the same private captured-pool
checker, for model proofs on arbitrary numerical words. -/
def poolCheckCode (age prior : E) (es : List Entry) (xs : E) : E :=
  checkPool age prior es xs

theorem poolCheckCode_nil (age prior xs : E) :
    poolCheckCode age prior [] xs = chooseZero xs (constant 1) (constant 0) := rfl

theorem poolCheckCode_dead (age prior xs : E) (es : List Entry) :
    poolCheckCode age prior (.dead::es) xs =
      chooseZero xs (constant 0) (poolCheckCode age prior es (tl xs)) := rfl

theorem poolCheckCode_fold (age prior xs : E) (b : Form) (es : List Entry) :
    poolCheckCode age prior (.val (.fold b)::es) xs =
      chooseZero xs (constant 0)
        (eqIf (two memPR (pair age (pair (constant (formEncode b)) (hd xs))) prior)
          (constant 1) (poolCheckCode age prior es (tl xs)) (constant 0)) := rfl

theorem poolCheckCode_other (age prior xs : E) (e : Entry) (es : List Entry)
    (h : e ≠ .dead) (hf : ∀ b, e ≠ .val (.fold b)) :
    poolCheckCode age prior (e::es) xs = constant 0 := by
  cases e with
  | dead => contradiction
  | port => rfl
  | val a => cases a <;> first | rfl | exact False.elim (hf _ rfl)

def closureInsideCode (q : Plan) : E := inside q
def closureCheckedCode (q : Plan) : E := checked q
def closureLookupCode (n d : Nat) : E := lookupClosure n d

theorem closureInsideCode_eq (q : Plan) :
    closureInsideCode q =
      if q.base then
        eqIf (constant q.depth) (inc (left (left (.proj 0))))
          (eqIf (constant (formEncode q.goal)) (left (right (left (.proj 0))))
            (poolCheckCode (left (left (.proj 0))) (right (.proj 0)) q.pool
              (right (right (right (left (right (right (left (.proj 0)))))))))
            (constant 0)) (constant 0)
      else constant 0 := rfl

theorem closureCheckedCode_eq (q : Plan) :
    closureCheckedCode q =
      eqIf (left (right (right (left (right (right (left (.proj 0))))))))
        (constant q.pool.length) (closureInsideCode q) (constant 0) := rfl

theorem closureLookupCode_eq (n d : Nat) :
    closureLookupCode n d =
      eqIf (left (left (right (right (left (.proj 0)))))) (constant 4)
        (chooseZero (right (right (right (left (.proj 0)))))
          (FiniteDispatch.select planEncode closureCheckedCode
            (left (right (left (right (right (left (.proj 0))))))) (roster n d)) (constant 0))
        (constant 0) := rfl

theorem closureCode_eq (n d : Nat) :
    closurePR n d = eqIf (one (closureLookupCode n d) (pair (.proj 0) (.proj 1)))
      (constant 1) (constant 1) .zero := rfl

end Aperture.Graded.Port.Numerical.Fold
