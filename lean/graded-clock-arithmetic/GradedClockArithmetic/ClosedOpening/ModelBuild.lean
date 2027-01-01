import GradedClocks.ClosedOpening.Numerical.Build
import GradedClocks.ClosedOpening.Numerical.Wire
import PRALogic.ModelAutomation.StandardNumerals
import GradedClockArithmetic.CandidateLocal

/-!
# Literal Launch, Build and Wire dispatch in arbitrary PRA models

Search terms · nonstandard digit | finite residue | plan key |
modular selector | overwidth launch | consumed refusal | canonical wire digit

The width and level are external parameters. The key and digit range
over the entire model. Quantifier-free induction bounds the actual
remainder program, so even nonstandard digits select a standard row.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical.ModelBuild
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

theorem remainderBound (a b : M) (pos : Z <ₚ b) :
    at2 remainder a b <ₚ b := by
  refine Aperture.PRA.Model.induction (fun x => at2 remainder x b <ₚ b)
    (by pra_matrix) ?_ ?_ a
  · unfold at2 remainder
    rw [Equations.recZ, Equations.zero]
    exact pos
  · intro x ih
    unfold at2 remainder
    rw [Equations.recS, eqvE, incE, Equations.proj, Equations.proj, Equations.zero]
    change eqv (S (at2 remainder x b)) b Z (S (at2 remainder x b)) <ₚ b
    rcases ltOrEq ih with lt | eq
    · rw [eqvMiss _ _ (ltNe lt)]
      exact lt
    · rw [eqvHit _ _ eq]
      exact pos

theorem residue {P : Nat} (pos : 0 < P) (a : M) :
    ∃ r < P, at2 remainder a (lit P) = lit r :=
  belowLit _ _ (remainderBound _ _ (ltLit pos))

section Table
variable {α : Type} {k : Nat}

theorem hit {key : α → Nat} (inj : ∀ {p q}, key p = key q → p = q)
    (body : α → PR k) (input : PR k) (xs : Fin k → M) {t : α}
    (eq : eval input xs = lit (key t)) {ts : List α} (mem : t ∈ ts) :
    eval (FiniteDispatch.select key body input ts) xs = eval (body t) xs := by
  induction ts with
  | nil => contradiction
  | cons p ts ih =>
    rw [FiniteDispatch.select, eqvE, constE, eq, eqvLit]
    split
    · rename_i same
      rw [inj same]
    · rename_i diff
      exact ih ((List.mem_cons.mp mem).resolve_left fun h => diff (congrArg key h))

theorem miss (key : α → Nat) (body : α → PR k) (input : PR k) (xs : Fin k → M)
    {ts : List α} (h : ∀ t ∈ ts, eval input xs ≠ lit (key t)) :
    eval (FiniteDispatch.select key body input ts) xs = Z := by
  induction ts with
  | nil => rw [FiniteDispatch.select, Equations.zero]
  | cons p ts ih =>
    rw [FiniteDispatch.select, eqvE, constE, eqvMiss _ _ (h p List.mem_cons_self)]
    exact ih fun t ht => h t (List.mem_cons_of_mem p ht)

end Table

theorem modulo {P r : Nat} (f : Nat → Nat) (x a : M)
    (hr : r < P) (rem : at2 remainder a (lit P) = lit r) :
    at2 (FiniteDispatch.modulo P f) x a = lit (f r) := by
  unfold at2 FiniteDispatch.modulo
  refine (hit (key := id) (fun e => e) _ _ _ (t := r) ?_
    (List.mem_range.mpr hr)).trans (constE _ _)
  rw [twoE, constE, Equations.proj]
  exact rem

theorem buildAt {n d : Nat} (q : Plan) (valid : q.valid n d = true)
    (a : M) {r : Nat} (hr : r < period d)
    (rem : at2 remainder a (lit (period d)) = lit r) :
    at2 (buildDecisionPR n d) (lit (planKey q)) a =
      lit (buildAnswer (q.build n d q.pool.length r)) := by
  have inj : ∀ {p t}, planKey p = planKey t → p = t :=
    fun {p t} h => (planKey_eq p t _ h).1
  unfold at2 buildDecisionPR
  refine (hit inj (buildRow n d) (.proj 0) _ (t:=q) ?_
    ((mem_roster q).mpr valid)).trans (modulo _ _ _ hr rem)
  rw [Equations.proj]
  rfl

theorem buildMiss (n d : Nat) (x a : M)
    (h : ∀ t : Plan, t.valid n d = true → x ≠ lit (planKey t)) :
    at2 (buildDecisionPR n d) x a = Z := by
  apply miss
  intro t ht
  rw [Equations.proj]
  exact h t ((mem_roster t).mp ht)

/-- The true residue is retained in the success case. There is no
assumption that the original input or the digit is standard. -/
theorem buildCases (n d : Nat) (x a : M) :
    at2 (buildDecisionPR n d) x a = Z ∨
    ∃ (q : Plan) (r : Nat) (m : Move), q.valid n d = true ∧
      x = lit (planKey q) ∧ r < period d ∧ at2 remainder a (lit (period d)) = lit r ∧
      q.build n d q.pool.length r = some m ∧
      at2 (buildDecisionPR n d) x a = lit (moveCode m + 1) := by
  by_cases h : ∃ q : Plan, q.valid n d = true ∧ x = lit (planKey q)
  · obtain ⟨q,hq,rfl⟩ := h
    obtain ⟨r,hr,rem⟩ := residue (period_pos d) a
    have ans := buildAt q hq a hr rem
    cases e : q.build n d q.pool.length r with
    | none =>
      rw [e] at ans
      exact .inl ans
    | some m =>
      rw [e] at ans
      exact .inr ⟨q,r,m,hq,rfl,hr,rem,e,ans⟩
  · exact .inl (buildMiss n d x a fun q hq e => h ⟨q,hq,e⟩)

theorem launchFuel (p : M) : F (at1 launchPlanPR p) = p := by
  unfold at1 launchPlanPR
  rw [pairE, fstPair, Equations.proj]
  rfl

/-- If the launch fuel exceeds the external width, the first Build
refuses for every model pool length and every digit. -/
theorem overwidth (n d : Nat) (p len a : M) (h : lit d <ₚ p) :
    at2 (buildDecisionPR n d) (pairN (at1 launchPlanPR p) len) a = Z := by
  apply buildMiss
  intro t ht eq
  have fuel : t.fuel ≤ d := by
    simp only [Plan.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.1.1.1.1.1
  have e := congrArg (fun x => F (F x)) eq
  simp only [planKey, planEncode, litPair, fstPair, launchFuel] at e
  rw [e] at h
  have bound : (lit t.fuel : M) ≤ₚ lit d := by
    rcases Nat.eq_or_lt_of_le fuel with eq' | lt
    · rw [eq']
      exact leR _
    · exact leTrans (leStep _) (ltLit lt)
  exact notLT _ (leTrans h bound)

theorem keyEq (q t : Plan) (len : M)
    (h : pairN (lit (planEncode q)) len = lit (planKey t)) :
    q = t ∧ len = lit t.pool.length := by
  rw [planKey, litPair] at h
  have first := congrArg F h
  have second := congrArg G h
  rw [fstPair, fstPair] at first
  rw [sndPair, sndPair] at second
  exact ⟨planEncode_inj (Packed.litInjective _ _ first), second⟩

theorem mismatch (n d : Nat) (q : Plan) (len a : M) (h : len ≠ lit q.pool.length) :
    at2 (buildDecisionPR n d) (pairN (lit (planEncode q)) len) a = Z := by
  apply buildMiss
  intro t _ e
  obtain ⟨rfl,w⟩ := keyEq q t len e
  exact h w

/-- Exact on malformed plans and on every declared standard length.
The accepted digit comes from the actual model remainder. -/
theorem buildAll (n d : Nat) (q : Plan) (l : Nat) (a : M)
    {r : Nat} (hr : r < period d) (rem : at2 remainder a (lit (period d)) = lit r) :
    at2 (buildDecisionPR n d) (pairN (lit (planEncode q)) (lit l)) a =
      lit (buildAnswer (q.build n d l r)) := by
  by_cases len : q.pool.length = l
  · subst l
    by_cases valid : q.valid n d = true
    · rw [← litPair]
      exact buildAt q valid a hr rem
    rw [invalidBuild q valid, buildAnswer, lit]
    apply buildMiss
    intro t ht e
    exact valid ((keyEq q t _ e).1.symm ▸ ht)
  · rw [Plan.buildMismatch len, buildAnswer, lit]
    exact mismatch n d q _ a (fun e => len (Packed.litInjective _ _ e.symm))

theorem unaryLit (f : PR 1) (p : Nat) :
    at1 f (lit p : M) = lit (unary f p) := by
  have args : Aperture.PRA.push (lit p : M) Fin.elim0 =
      (fun i => lit (Aperture.Bridge.cons p Fin.elim0 i)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [at1, args]
  exact evalStandard _ _

theorem launchAt (p : Nat) :
    at1 launchPlanPR (lit p : M) = lit (planEncode (Plan.initial p)) := by
  rw [unaryLit, launchPlanPR_exact p]

/-- Bounded launch fuel must be a standard numeral. Larger inputs carry
their own untruncated fuel until Build consumes its refusal. -/
theorem launchCases (n d : Nat) (p : M) :
    (∃ i ≤ d, p = lit i ∧ at1 launchPlanPR p = lit (planEncode (Plan.initial i)) ∧
      (Plan.initial i).valid n d = true) ∨
    (lit d <ₚ p ∧ F (at1 launchPlanPR p) = p ∧
      ∀ len a : M, at2 (buildDecisionPR n d) (pairN (at1 launchPlanPR p) len) a = Z) := by
  rcases leOrLt p (lit d) with small | large
  · obtain ⟨i, hi, rfl⟩ := belowLit (d+1) p (leSucc small)
    have le := Nat.le_of_lt_succ hi
    exact .inl ⟨i,le,rfl,launchAt i,(mem_roster _).mp ((initial_mem_roster n d i).mpr le)⟩
  · exact .inr ⟨large, launchFuel p, fun len a => overwidth n d p len a large⟩

open Classical in
/-- Only the canonical digit can return the payload of the actual Wire
decision, including the original child stencils. -/
theorem wireDecision (w : Raw.Stencil 0) (a : M) :
    at2 wireDecisionPR (lit (stencilEncode w)) a =
      if a = lit (Raw.wireCode w) then lit (decisionCode (Raw.decide w) + 1) else Z := by
  unfold at2 wireDecisionPR
  rw [eqvE, oneE, incE, oneE, Equations.zero]
  simp only [Equations.proj, Aperture.PRA.push, Fin.cases_zero, unaryLit,
    wireDigitPR_exact, wireChildrenPR_exact]
  split
  · rename_i h
    exact eqvHit _ _ h
  · rename_i h
    exact eqvMiss _ _ h

theorem wireLegal (w : Raw.Stencil 0) (a : M) :
    at2 wireDecisionPR (lit (stencilEncode w)) a ≠ Z ↔ a = lit (Raw.wireCode w) := by
  rw [wireDecision]
  split
  · rename_i h
    exact iff_of_true (Equations.nz _) h
  · rename_i h
    exact iff_of_false (fun ne => ne rfl) h

end Aperture.Graded.Port.Numerical.ModelBuild
