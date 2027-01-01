import OrdinalAnalysisAdaptersGroundReader436.RestrictedLexOpen
/-! Finite simultaneous coordinate instantiation and literal
lexicographic rejection of any strictly earlier row. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace L2Logic.RCA0.Least.TupleRows
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.RCA0.Least (project firstAt lexMinimum)
open L2Logic.ACA0.Context (boundNums boundNums_subst substNumFresh substNumSelf formSubstCommute safeVarOfNoBind)
open PALogic.Spec.PA (Term)
open Ground.Tuple.Edge.TraceArithmetic (assumeF obtainEx)
abbrev PairRoster := List (Nat×Nat)
def oldNames (r : PairRoster) := r.map Prod.fst
def newNames (r : PairRoster) := r.map Prod.snd
def instantiate (r : PairRoster) (p : Form) : Form :=
  match r with
  | []=>p
  | (x,y)::r => (instantiate r p).subst0 x (v y)

theorem instantiateBound (r : PairRoster) (p : Form) : boundNums (instantiate r p)=boundNums p := by
  induction r with
  | nil => rfl
  | cons a r ih => rcases a with ⟨x,y⟩; simp [instantiate,boundNums_subst,ih]

theorem instantiateCommute (r : PairRoster) (p : Form) (x y : Nat)
    (hx : x∉oldNames r) (hy : y∉oldNames r) (hz : x∉newNames r) :
    (instantiate r p).subst0 x (v y) = instantiate r (p.subst0 x (v y)) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨a,b⟩
    simp only [oldNames,newNames,List.map_cons,List.mem_cons,not_or] at hx hy hz
    simp only [instantiate]
    rw [formSubstCommute _ _ _ _ _ hx.1 (by simpa [Term.vars,v] using hz.1)
      (by simpa [Term.vars,v,eq_comm] using hy.1),ih hx.2 hy.2 hz.2]

structure RosterGood (r : PairRoster) (p : Form) : Prop where
  oldUnique : (oldNames r).Nodup
  disjoint : ∀ x∈oldNames r,x∉newNames r
  oldFree : ∀ x∈oldNames r,x∉boundNums p
  newFree : ∀ y∈newNames r,y∉boundNums p

theorem RosterGood.tail {x y : Nat} {r : PairRoster} {p : Form}
    (h : RosterGood ((x,y)::r) p) : RosterGood r p := by
  constructor
  · exact (List.nodup_cons.mp h.oldUnique).2
  · intro a ha hb; exact h.disjoint a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
  · intro a ha; exact h.oldFree a (List.mem_cons_of_mem _ ha)
  · intro a ha; exact h.newFree a (List.mem_cons_of_mem _ ha)

theorem RosterGood.subst {r : PairRoster} {p : Form} (h : RosterGood r p) (x y : Nat) :
    RosterGood r (p.subst0 x (v y)) :=
  ⟨h.oldUnique,h.disjoint,fun a ha=>by rw [boundNums_subst]; exact h.oldFree a ha,
    fun a ha=>by rw [boundNums_subst]; exact h.newFree a ha⟩

/-- A single simultaneous witness tuple implies the actual existential
projection, by explicit introductions in the source calculus. -/
theorem projectWitness {Γ : List Form} (r : PairRoster) (p : Form)
    (good : RosterGood r p) (d : D Γ (instantiate r p)) :
    D Γ (project (oldNames r) p) := by
  induction r generalizing p with
  | nil => exact d
  | cons a r ih =>
    rcases a with ⟨x,y⟩
    have hu := List.nodup_cons.mp good.oldUnique
    have hY : y∉oldNames r := by
      intro hy; exact good.disjoint y (List.mem_cons_of_mem _ hy) List.mem_cons_self
    have hX : x∉newNames r := by intro h; exact good.disjoint x List.mem_cons_self (List.mem_cons_of_mem _ h)
    rw [instantiate,instantiateCommute _ _ _ _ hu.1 hY hX] at d
    have child := ih ((p.subst0 x (v y))) (good.tail.subst x y) d
    apply ex0Intro (s:=v y) (safeVarOfNoBind _ _ _ (by
      rw [projectBoundNames]; simp only [List.mem_append,not_or]
      exact ⟨hY,good.newFree y List.mem_cons_self⟩))
    rw [projectSubst _ _ _ _ hu.1]
    exact child

def earlierR : PairRoster→Form
  | [] => Form.bot
  | [(x,y)] => .lt (v y) (v x)
  | (x,y)::r@(_::_) => .or (.lt (v y) (v x))
      (.and (.eq (v y) (v x)) (earlierR r))

theorem rejectEarlier {Γ : List Form} (r : PairRoster) (p : Form)
    (good : RosterGood r p) (hi : ∀ x∈oldNames r,5<x) (hj : ∀ y∈newNames r,5<y)
    (f1 : 1∉p.freeNumVars) (f2 : 2∉p.freeNumVars)
    (b1 : 1∉boundNums p) (b2 : 2∉boundNums p)
    (minD : ∀ f∈minima (oldNames r) p,D Γ f)
    (row : D Γ (instantiate r p)) (ed : D Γ (earlierR r)) : D Γ Form.bot := by
  induction r generalizing Γ with
  | nil => simpa [earlierR] using ed
  | cons ab r ih =>
    rcases ab with ⟨x,y⟩
    have hX := (List.nodup_cons.mp good.oldUnique).1
    have hY : y∉oldNames r := by intro h; exact good.disjoint y (List.mem_cons_of_mem _ h) List.mem_cons_self
    have hXZ : x∉newNames r := by intro h; exact good.disjoint x List.mem_cons_self (List.mem_cons_of_mem _ h)
    have bx := hi x List.mem_cons_self
    have by' := hj y List.mem_cons_self
    have small (Δ : List Form) (inc : ∀ f∈Γ,f∈Δ) (lt : D Δ (.lt (v y) (v x))) : D Δ Form.bot := by
      have m := weaken (minD _ List.mem_cons_self) inc
      have q := weaken row inc
      rw [instantiate,instantiateCommute _ _ _ _ hX hY hXZ] at q
      have witness := projectWitness r (p.subst0 x (v y)) (good.tail.subst _ _) q
      rw [←projectSubst (oldNames r) p x (v y) hX] at witness
      have oldBound (a : Nat) (h : a≤2) : a∉oldNames r := by
        intro g; have t:=hi a (List.mem_cons_of_mem _ g); omega
      have absent (a : Nat) (ha : a∉boundNums p) (h : a∉oldNames r) : a∉boundNums (project (oldNames r) p) := by
        rw [projectBoundNames]; simp [h,ha]
      have reject := firstAtReject (project (oldNames r) p) x y bx by'
        (projectFresh _ f1) (projectFresh _ f2)
        (absent 1 b1 (oldBound 1 (by decide))) (absent 2 b2 (oldBound 2 (by decide)))
        (absent y (good.newFree _ List.mem_cons_self) hY) m lt
      exact mp (mp ((under Δ).ex_falso _ _) reject) witness
    cases r with
    | nil=>exact small Γ (fun _ h=>h) (by simpa [earlierR] using ed)
    | cons cd r =>
      simp only [earlierR] at ed
      apply mp ((under _).or_elim ?_ ?_) ed
      · apply assumeF; intro lt; exact small _ (fun _ h=>List.mem_append_left _ h) lt
      · apply assumeF
        intro same
        let q := instantiate (cd::r) p
        have bY : y∉boundNums q := by rw [instantiateBound]; exact good.newFree _ List.mem_cons_self
        have prev : D (Γ++[Form.and (.eq (v y) (v x)) (earlierR (cd::r))]) q := by
          have a := lift (Γ:=Γ++[Form.and (.eq (v y) (v x)) (earlierR (cd::r))]) (.ax (.eqSubst x (v y) (v x) q) ⟨safeVarOfNoBind _ _ _ bY,L2Logic.ACA0.Context.safeNumSelf _ _⟩ trivial)
          have d := mp (mp a (left same)) (more _ row)
          rw [substNumSelf] at d
          exact d
        exact ih good.tail (fun z h=>hi z (List.mem_cons_of_mem _ h))
          (fun z h=>hj z (List.mem_cons_of_mem _ h))
          (fun f h=>more _ (minD f (List.mem_cons_of_mem _ h))) prev (right same)
#print axioms projectWitness
#print axioms rejectEarlier
end L2Logic.RCA0.Least.TupleRows
