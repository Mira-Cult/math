import GradedClocks.ClosedOpening.Numerical.Codes
import GradedClocks.ClosedOpening.Numerical.Period
import GradedClocks.ClosedOpening.Numerical.Roster

/-!
# Exact finite dispatch for the decorated Build instruction

Search terms · fixed external width | finite PR equality table | periodic
selector | empty pool | invalid launch | pool length mismatch

A row is keyed by a full plan and the size of its declared pool. It
contains one answer for each residue of the external digit. The only
runtime operations are PR equality, constants, composition and remainder
at a positive modulus. The table sizes are allowed to depend on the two
external parameters.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.Batch Aperture.Code

namespace FiniteDispatch
variable {α : Type} {k : Nat}

/-- Compile finite cases. A missing key returns zero. Repetitions are
harmless when the key is injective. -/
def select (key : α → Nat) (body : α → PR k) (input : PR k) : List α → PR k
  | [] => .zero
  | t :: ts => eqIf input (constant (key t)) (body t) (select key body input ts)

theorem hit {key : α → Nat} (inj : ∀ {p q}, key p = key q → p = q)
    (body : α → PR k) (input : PR k) (xs : Fin k → Nat) {t : α}
    (eq : input.eval xs = key t) {ts : List α} (mem : t ∈ ts) :
    (select key body input ts).eval xs = (body t).eval xs := by
  induction ts with
  | nil => contradiction
  | cons p ts ih =>
    rw [select, runEq, runConstant, eq]
    split
    · rename_i same
      rw [inj same]
    · rename_i diff
      exact ih ((List.mem_cons.mp mem).resolve_left fun h => diff (congrArg key h))

theorem miss (key : α → Nat) (body : α → PR k) (input : PR k) (xs : Fin k → Nat)
    {ts : List α} (h : ∀ t ∈ ts, input.eval xs ≠ key t) :
    (select key body input ts).eval xs = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    rw [select, runEq, runConstant, ite_eq_right (h p List.mem_cons_self)]
    exact ih fun t ht => h t (List.mem_cons_of_mem p ht)

/-- The second coordinate of a two-input program is read modulo P. -/
def modulo (P : Nat) (f : Nat → Nat) : PR 2 :=
  select id (fun i => constant (f i)) (two remainder (.proj 1) (constant P)) (List.range P)

theorem modulo_exact {P : Nat} (hp : 0 < P) (f : Nat → Nat) (x a : Nat) :
    test (modulo P f) x a = f (a % P) := by
  unfold test modulo
  refine (hit (key := id) (fun e => e) _ _ _ (t := a % P) ?_
    (List.mem_range.mpr (Nat.mod_lt a hp))).trans (runConstant _ _)
  rw [runTwo, runRem, runConstant]
  rfl

end FiniteDispatch

def planKey (q : Plan) : Nat := encode (planEncode q) q.pool.length

theorem planKey_eq (q t : Plan) (l : Nat)
    (h : encode (planEncode q) l = planKey t) : q = t ∧ l = t.pool.length := by
  have e := congrArg decode h
  simp only [planKey, decoded, Prod.mk.injEq] at e
  exact ⟨planEncode_inj e.1, e.2⟩

theorem invalidBuild {n d : Nat} (q : Plan) (h : q.valid n d ≠ true) (l a : Nat) :
    q.build n d l a = none := by
  simp [Plan.build, Plan.enabled, Bool.eq_false_iff.mpr h]

theorem overwidthBuild {d p : Nat} (h : d < p) (n l a : Nat) :
    (Plan.initial p).build n d l a = none := by
  apply invalidBuild
  simp [Plan.valid, Plan.initial, Nat.not_le.mpr h]

/-- A table entry is exactly the result of the published local parser.
Failures have code zero. -/
def buildRow (n d : Nat) (q : Plan) : PR 2 :=
  FiniteDispatch.modulo (period d) fun a =>
    buildAnswer (q.build n d q.pool.length a)

def buildDecisionPR (n d : Nat) : PR 2 :=
  FiniteDispatch.select planKey (buildRow n d) (.proj 0) (roster n d)

theorem buildDecisionPR_miss (n d x a : Nat)
    (h : ∀ t : Plan, t.valid n d = true → x ≠ planKey t) :
    test (buildDecisionPR n d) x a = 0 :=
  FiniteDispatch.miss planKey (buildRow n d) (.proj 0) (cons x (cons a Fin.elim0))
    (fun t mem => h t ((mem_roster t).mp mem))

theorem buildDecisionPR_hit {n d : Nat} (q : Plan) (valid : q.valid n d = true) (a : Nat) :
    test (buildDecisionPR n d) (planKey q) a =
      buildAnswer (q.build n d q.pool.length a) := by
  have inj : ∀ {p t}, planKey p = planKey t → p = t :=
    fun {p t} h => (planKey_eq p t _ h).1
  refine (FiniteDispatch.hit inj (buildRow n d) (.proj 0) (cons (planKey q) (cons a Fin.elim0))
    rfl ((mem_roster q).mpr valid)).trans ?_
  change test (FiniteDispatch.modulo (period d) _) (planKey q) a = _
  rw [FiniteDispatch.modulo_exact (period_pos d), build_mod q valid]

/-- Exact even for malformed plans, bogus runtime lengths and unbounded
external digits. A length mismatch cannot match another plan's row. -/
theorem buildDecisionPR_all (n d : Nat) (q : Plan) (l a : Nat) :
    test (buildDecisionPR n d) (encode (planEncode q) l) a =
      buildAnswer (q.build n d l a) := by
  by_cases len : q.pool.length = l
  · subst l
    by_cases valid : q.valid n d = true
    · exact buildDecisionPR_hit q valid a
    rw [invalidBuild q valid, buildAnswer]
    apply buildDecisionPR_miss
    intro t ht e
    exact valid ((planKey_eq q t _ e).1.symm ▸ ht)
  · rw [Plan.buildMismatch len, buildAnswer]
    apply buildDecisionPR_miss
    intro t _ e
    obtain ⟨rfl, rfl⟩ := planKey_eq q t l e
    exact len rfl

theorem buildDecisionPR_exact (n d : Nat) : BuildExact n d (buildDecisionPR n d) :=
  fun q _ l a => buildDecisionPR_all n d q l a

/-- On arbitrary numerical keys a positive answer identifies an actual
valid plan and the very move selected by its Build routine. -/
theorem buildDecisionPR_graph (n d x a : Nat) (m : Move) :
    test (buildDecisionPR n d) x a = moveCode m + 1 ↔
      ∃ q : Plan, q.valid n d = true ∧ x = planKey q ∧
        q.build n d q.pool.length a = some m := by
  constructor
  · intro ans
    by_cases hit : ∃ q ∈ roster n d, x = planKey q
    · obtain ⟨q,mem,rfl⟩ := hit
      have valid := (mem_roster q).mp mem
      rw [buildDecisionPR_hit q valid] at ans
      exact ⟨q,valid,rfl,buildAnswer_inj (y := some m) ans⟩
    · have miss := buildDecisionPR_miss n d x a (fun q v e =>
        hit ⟨q,(mem_roster q).mpr v,e⟩)
      rw [miss] at ans
      contradiction
  · rintro ⟨q,v,rfl,h⟩
    rw [buildDecisionPR_hit q v, h, buildAnswer]

/-- An empty pool refuses a pick independently of the chosen index. -/
theorem buildDecisionPR_emptyPick (n d : Nat) (q : Plan) (h : q.pool.length = 0)
    (a : Nat) (p : q.fuel = 0 ∨ a % 5 = 0) :
    test (buildDecisionPR n d) (encode (planEncode q) 0) a = 0 := by
  rw [buildDecisionPR_all, Plan.build]
  cases e : q.fuel with
  | zero => simp [clock, Plan.choice, empty_pick h, buildAnswer]
  | succ f =>
    have b := p.resolve_left (by omega)
    simp [clock, b, Plan.choice, empty_pick h, buildAnswer]

/-- Every digit selects the unique port at zero fuel. Fuel strictly
above the width is still represented but no digit succeeds there. -/
theorem launchContrast (n d a p : Nat) (h : d < p) :
    test (buildDecisionPR n d) (encode (unary launchPlanPR 0) 1) a = moveCode (.pick 0) + 1 ∧
    test (buildDecisionPR n d) (encode (unary launchPlanPR p) 1) a = 0 := by
  rw [launchPlanPR_exact 0, launchPlanPR_exact p, buildDecisionPR_all, buildDecisionPR_all,
    overwidthBuild h]
  refine ⟨?_,rfl⟩
  have ok := (mem_roster _).mp ((initial_mem_roster n d 0).mpr (Nat.zero_le _))
  simp only [Plan.build, Plan.enabled, ok, clock]
  simp [Plan.initial, Plan.choice, buildAnswer, Plan.permits, Plan.has, Entry.offers, Nat.mod_one]

end Aperture.Graded.Port.Numerical
