import OrdinalAnalysisAdaptersGroundReader436.TupleRanks
import OrdinalAnalysisAdaptersGroundReader436.RestrictedArithmetic
import L2Logic.CodedNatDescent
import L2Logic.PRRecScope

/-!
# Lexicographic minima in the restricted RCA₀ calculus

Search terms · least number principle | prenex Σ₁ induction | Cantor
decomposition | tuple projections | descending graph | checked RCA₀ proofs

The least-coordinate rule uses the budget argument of TupleProofs on
arbitrary prenex ranges. Iterating it over a list of distinct coordinate
variables gives a literal lexicographic least witness. For two coordinates
we derive the projected well-order sentence for Cantor-coded numbers and
prove its standard interpretation agrees with predicate 1. Passing to the
PR graph syntax still requires the object implication in Pair.graphCheck.
-/
set_option autoImplicit false
namespace L2Logic.RCA0.Least
open L2Logic.L2 L2Logic.RCA0.Context LogicCommon.Hilbert
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context (substNumFresh safeNumSuccSelf leastFormula indPrefix boundNums safeVarOfNoBind)
open L2Logic.ACA0.Context (safeNumZero formSubstFree formBack boundNums_subst)

variable {p q : Form} {Γ : List Form}

private theorem exMap (x : Nat) (h : D [] (.imp p q)) :
    D [] (.imp (.ex0 x p) (.ex0 x q)) := by
  apply introImp
  apply ex0Elim (p := p) (x := x) (hyp List.mem_cons_self)
  · exact ex0Self x (mp (lift h) (hyp (by simp)))
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    simp [Form.ex0,Form.freeNumVars]
  · simp [Form.ex0,Form.freeNumVars]

private theorem distribute {x : Nat} (fresh : x ∉ q.freeNumVars) :
    D [] (.iff (.and (.ex0 x p) q) (.ex0 x (.and p q))) := by
  apply iffIntro
  · apply introImp
    have h : D [.and (.ex0 x p) q] (.and (.ex0 x p) q) := hyp List.mem_cons_self
    apply ex0Elim (left h)
    · exact ex0Self x (pair (hyp (by simp)) (more _ (right h)))
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simp [Form.ex0,Form.and,Form.freeNumVars,fresh]
    · simp [Form.ex0,Form.freeNumVars]
  · apply introImp
    apply ex0Elim (p:=.and p q) (x:=x) (hyp List.mem_cons_self)
    · have h : D [.ex0 x (.and p q),.and p q] (.and p q) := hyp (by simp)
      exact pair (ex0Self x (left h)) (right h)
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      simp [Form.ex0,Form.freeNumVars]
    · simp [Form.ex0,Form.and,Form.freeNumVars,fresh]

private theorem padBase (p q : Form) (hp : Bounded p) (hq : Bounded q) :
    ∃ r, SigmaOne r ∧ D [] (.iff (.and p q) r) := by
  have g : Bounded (.and p q) := by simpa [Form.and,Bounded] using And.intro hp hq
  refine ⟨_,(sigmaExact _).mp ?_,iffIntro (hilbert.imp_id (.and p q)) (hilbert.imp_id _)⟩
  exact (boundedExact _).mpr g

/-- Insert a bounded conjunct after the entire existential prefix while proving
the equivalence with the unpadded formula in the restricted calculus. -/
theorem pad (p q : Form) (hp : SigmaOne p) (hq : Bounded q)
    (fresh : ∀ x ∈ boundNums p, x ∉ q.freeNumVars) :
    ∃ r, SigmaOne r ∧ D [] (.iff (.and p q) r) := by
  fun_induction sigmaCheck p
  · rename_i x a ih
    rw [SigmaOne] at hp
    rcases hp with h|h
    · exact padBase _ _ h hq
    simp only [boundNums,List.forall_mem_cons] at fresh
    obtain ⟨r,g,e⟩ := ih h fresh.2
    refine ⟨.ex0 x r, Or.inr g,iffTrans (distribute fresh.1) ?_⟩
    exact iffIntro (exMap x ((under []).iff_mp e)) (exMap x ((under []).iff_mpr e))
  · rename_i a h
    apply padBase _ _ _ hq
    rw [SigmaOne] at hp
    exact hp
    exact h

/-- Generalized induction by a proved object equivalence. The checker sees
only the second predicate as an induction formula. -/
theorem indEquivalent {x : Nat} (guard : SigmaOne q)
    (equiv : D [] (.iff p q)) (base : D Γ (p.subst0 x .zero))
    (step : D (Γ++[p]) (p.subst0 x (.succ (.var x))))
    (fresh : ∀ f∈Γ, x∉f.freeNumVars) : D Γ (.all0 x p) := by
  have into : Derives false (.imp p q) := (under []).iff_mp equiv
  have back : Derives false (.imp q p) := (under []).iff_mpr equiv
  have b : D Γ (q.subst0 x .zero) :=
    mp (all0Elim (lift (.gen0 x into)) .zero (safeNumZero _ _)) base
  have s : D (Γ++[q]) (q.subst0 x (.succ (.var x))) :=
    mp (all0Elim (lift (.gen0 x into)) _ (safeNumSuccSelf _ _))
      (mp (more _ (introImp step)) (mp (lift back) (hyp (by simp))))
  have allQ := ind guard (safeNumZero _ _) (safeNumSuccSelf _ _) b s fresh
  exact gen0 (mp (lift back) (all0Self allQ)) fresh

abbrev v := Term.var

def bound (u i : Term) := Form.lt (.add u i) (.succ (v 4))
def budget (a : Form) (i : Term) := Form.ex0 1 (.and a (bound (v 1) i))

/-- Variables 2, 4 and 5 serve as the smaller candidate, initial bound and
step count. The given candidate is variable 1. Other parameters are free. -/
structure Fresh (a : Form) : Prop where
  free : ∀ x ∈ [2,4,5], x ∉ a.freeNumVars
  bound : ∀ x ∈ [1,2,4,5], x ∉ boundNums a

private theorem capture (h : Fresh p) {j : Nat} (hj : j ∈ [2,4,5]) :
    SafeSubst0 1 (v j) p := safeVarOfNoBind _ _ _ (h.bound _ (List.mem_cons_of_mem _ hj))

private theorem noVar {j k : Nat} (h : Fresh p)
    (hj : j=1 ∨ j∈[2,4,5]) (ne : j≠k) :
    j ∉ (p.subst0 1 (v k)).freeNumVars := by
  intro e
  rcases formSubstFree e with ⟨hp,n⟩ | a
  · exact h.free j (hj.resolve_left n) hp
  · exact ne (by simpa [v,Term.vars] using a)

private theorem budgetEquiv (h : Fresh p) (s : SigmaOne p) :
    ∃ r, SigmaOne r ∧ D [] (.iff (budget p (v 5)) r) := by
  have fresh : ∀ x ∈ boundNums p, x ∉ (bound (v 1) (v 5)).freeNumVars := by
    intro x hx e
    exact h.bound x (by simp [bound,Form.freeNumVars,v,Term.vars] at e; simp; tauto) hx
  obtain ⟨r,g,e⟩ := pad p (bound (v 1) (v 5)) s trivial fresh
  exact ⟨.ex0 1 r, Or.inr g, iffIntro (exMap 1 ((under []).iff_mp e))
    (exMap 1 ((under []).iff_mpr e))⟩

private theorem budgetSub (h : Fresh p) (t : Term) :
    (budget p (v 5)).subst0 5 t = budget p t := by
  simp [budget,bound,Form.ex0,Form.and,Form.subst0,Term.subst,v,
    substNumFresh _ _ t (h.free 5 (by decide))]

def earlier (a : Form) := indPrefix 2 1 (.neg (a.subst0 1 (v 2)))
def minimum (a : Form) := Form.ex0 1 (.and a (earlier a))
def initial (a : Form) := a.subst0 1 (v 4)
def lower (a : Form) := Form.and (.lt (v 2) (v 1)) (a.subst0 1 (v 2))

/-- An absent minimum gives an actual smaller witness for every candidate. -/
private theorem decrease (h : Fresh p) :
    D [] (.imp (.neg (minimum p)) (.imp p (.ex0 2 (lower p)))) := by
  apply introImp
  apply introImp
  let Δ := [Form.neg (minimum p), p]
  have absent : D Δ (.neg (minimum p)) := hyp (by simp [Δ])
  have live : D Δ p := hyp (by simp [Δ])
  have noEarlier : D Δ (.neg (earlier p)) :=
    mp ((under Δ).contrapos (introImp (ex0Self 1 (pair (more _ live) (hyp (by simp)))))) absent
  apply mp ((under Δ).clavius _)
  apply introImp
  let Θ := Δ ++ [Form.neg (.ex0 2 (lower p))]
  have bad : D Θ (.neg (.ex0 2 (lower p))) := hyp (by simp [Θ])
  have none : D Θ (.all0 2 (.neg (lower p))) := mp ((under Θ).dne _) bad
  have pre : D Θ (earlier p) := by
    apply gen0 (mp ((under Θ).dne _) (all0Self none))
    intro f e
    simp [Θ,Δ] at e
    rcases e with rfl|rfl|rfl <;>
      simp [minimum,earlier,indPrefix,Form.ex0,Form.and,Form.freeNumVars,h.free 2 (by decide)]
  exact mp (mp ((under Θ).ex_falso _ _) (more _ noEarlier)) pre

private theorem minFresh (h : Fresh p) {j : Nat} (m : j ∈ [1,2,4,5]) :
    j ∉ (minimum p).freeNumVars := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · simp [minimum,Form.ex0,Form.freeNumVars]
  · simp [minimum,earlier,indPrefix,Form.ex0,Form.and,Form.freeNumVars,h.free 2 (by decide)]
  · simp [minimum,earlier,indPrefix,Form.ex0,Form.and,Form.freeNumVars,h.free 4 (by decide),
      noVar (k:=2) (j:=4) h (by decide) (by decide),v,Term.vars]
  · simp [minimum,earlier,indPrefix,Form.ex0,Form.and,Form.freeNumVars,h.free 5 (by decide),
      noVar (k:=2) (j:=5) h (by decide) (by decide),v,Term.vars]

private abbrev ctx (a : Form) := [initial a, Form.neg (minimum a)]

private theorem ctxFresh (h : Fresh p) {j : Nat} (m : j ∈ [1,2,5]) :
    ∀ f ∈ ctx p, j ∉ f.freeNumVars := by
  intro f e
  simp [ctx] at e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases e with rfl|rfl
  · exact noVar h (by simp; tauto) (by omega)
  · exact minFresh h (by simp; tauto)

private theorem step (h : Fresh p) :
    D (ctx p ++ [budget p (v 5)]) (budget p (.succ (v 5))) := by
  let Δ := ctx p ++ [budget p (v 5)]
  let row := Form.and p (bound (v 1) (v 5))
  let Θ := Δ ++ [row]
  have old : D Δ (budget p (v 5)) := hyp (by simp [Δ])
  apply ex0Elim old
  · have recorded : D Θ row := hyp (by simp [Θ])
    have absent : D Θ (.neg (minimum p)) := hyp (by simp [Θ,Δ,ctx])
    have down := mp (mp (lift (decrease h)) absent) (left recorded)
    apply ex0Elim down
    · have edge : D (Θ ++ [lower p]) (lower p) := hyp (by simp)
      have b := ltBudget (left edge) (more _ (right recorded))
      apply ex0Intro (s := v 2) (show SafeSubst0 1 (v 2)
          (.and p (bound (v 1) (.succ (v 5)))) from ⟨capture h (by decide),trivial⟩)
      exact pair (right edge) b
    · intro f e
      rcases List.mem_append.mp e with e|e
      · rcases List.mem_append.mp e with e|e
        · exact ctxFresh h (by decide) f e
        · obtain rfl := List.mem_singleton.mp e
          simp [budget,bound,Form.ex0,Form.and,Form.freeNumVars,h.free 2 (by decide),v,Term.vars]
      · obtain rfl := List.mem_singleton.mp e
        simp [row,bound,Form.and,Form.freeNumVars,h.free 2 (by decide),v,Term.vars]
    · simp [budget,bound,Form.ex0,Form.and,Form.freeNumVars,h.free 2 (by decide),v,Term.vars]
  · intro f e
    rcases List.mem_append.mp e with e|e
    · exact ctxFresh h (by decide) f e
    · obtain rfl := List.mem_singleton.mp e
      simp [budget,Form.ex0,Form.freeNumVars]
  · simp [budget,Form.ex0,Form.freeNumVars]

private theorem endpoint (h : Fresh p) (s : SigmaOne p) :
    D (ctx p) (.all0 5 (budget p (v 5))) := by
  obtain ⟨r,guard,e⟩ := budgetEquiv h s
  apply indEquivalent guard e _ _ (ctxFresh h (by decide))
  · rw [budgetSub h]
    have first : D (ctx p) (initial p) := hyp (by simp [ctx])
    have b : D (ctx p) (bound (v 4) .zero) := ltSuccFromEq (lift (.ax (.pa3 (v 4)) trivial trivial))
    exact ex0Intro (s := v 4) (show SafeSubst0 1 (v 4)
      (.and p (bound (v 1) .zero)) from ⟨capture h (by decide),trivial⟩) (pair first b)
  · rw [budgetSub h]
    exact step h

private theorem initialMin (h : Fresh p) (s : SigmaOne p) :
    D [initial p] (minimum p) := by
  apply mp ((under [initial p]).clavius _)
  apply introImp
  have d : D (ctx p) (budget p (.succ (v 4))) := by
    rw [← budgetSub h]
    have safe : SafeSubst0 5 (.succ (v 4)) p := by
      have e := safeVarOfNoBind 5 4 p (h.bound 4 (by decide))
      clear h s
      induction p <;> simp_all [SafeSubst0,Term.vars]; tauto
    exact all0Elim (endpoint h s) _ (.inr ⟨by decide,⟨safe,trivial⟩⟩)
  apply ex0Elim d _ (ctxFresh h (by decide)) (minFresh h (by decide))
  have hit : D (ctx p ++ [.and p (bound (v 1) (.succ (v 4)))])
      (.and p (bound (v 1) (.succ (v 4)))) := hyp (by simp)
  exact mp (mp ((under _).ex_falso _ _) (lift (ltAddImpossible (v 1) (.succ (v 4))))) (right hit)

open L2Logic.ACA0.Context (formVarRemoved)

/-- The public ex0Rename proof needs only the restricted logical rules. -/
theorem renameBound {x y : Nat} (xy : x≠y) (yf : y∉p.freeNumVars)
    (nbx : x∉boundNums p) (nby : y∉boundNums p) (d : D Γ (.ex0 x p)) :
    D Γ (.ex0 y (p.subst0 x (.var y))) := by
  have rule : D [] (.imp (.ex0 x p) (.ex0 y (p.subst0 x (.var y)))) := by
    apply introImp
    apply ex0Elim (x:=x) (p:=p) (hyp List.mem_cons_self)
    · apply ex0Intro (s:=v x) (safeVarOfNoBind _ _ _ (by rwa [boundNums_subst]))
      rw [formBack p x y xy yf nbx nby]
      exact hyp (by simp)
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      simp [Form.ex0,Form.freeNumVars]
    · simp [Form.ex0,Form.freeNumVars,formVarRemoved p x y xy]
  exact mp (lift rule) d

/-- Literal least-number principle in RCA₀. The public arithmetical
leastWitness argument uses strong induction on the complement. Here the
induction predicate instead says that after i decreases there is still a
candidate x with x+i bounded by the initial candidate. -/
theorem leastWitness (h : Fresh p) (s : SigmaOne p) :
    Derives false (.imp (.ex0 1 p) (leastFormula 2 1 (p.subst0 1 (v 2)))) := by
  change D [] _
  have eq : leastFormula 2 1 (p.subst0 1 (v 2)) = minimum p := by
    unfold leastFormula
    rw [formBack _ _ _ (by decide) (h.free 2 (by decide))
      (h.bound 1 (by decide)) (h.bound 2 (by decide))]
    rfl
  rw [eq]
  apply introImp
  have nonempty : D [.ex0 1 p] (.ex0 1 p) := hyp List.mem_cons_self
  have init : D [.ex0 1 p] (.ex0 4 (initial p)) :=
    renameBound (x:=1) (y:=4) (by decide) (h.free 4 (by decide))
      (h.bound 1 (by decide)) (h.bound 4 (by decide)) nonempty
  apply ex0Elim init _ _ (minFresh h (by decide))
  · exact weaken (initialMin h s) (by simp)
  · intro f e
    obtain rfl := List.mem_singleton.mp e
    simp [Form.ex0,Form.freeNumVars,h.free 4 (by decide)]

/-- A single witness works for either checker. This does not select a
proof tree by a numerical algorithm. -/
theorem sharedCertificate (d : Derives false p) : ∃ c, ∀ wkl, check wkl c p = true := by
  obtain ⟨c,ok⟩ := acceptsComplete d
  refine ⟨c,fun wkl => (checkExact _ _ _).mpr ?_⟩
  cases wkl
  · exact ok
  · exact toWKL ok

theorem leastCheck (h : Fresh p) (s : SigmaOne p) :
    ∃ c, ∀ wkl, check wkl c (.imp (.ex0 1 p) (leastFormula 2 1 (p.subst0 1 (v 2)))) = true :=
  sharedCertificate (leastWitness h s)

open L2Logic.CodedOmega

open L2Logic.ACA0.Context (rangeAt)

private theorem rangeNonempty : D [totalGraph] (.ex0 1 (rangeAt (v 1))) := by
  have total : D [totalGraph] (.all0 0 (.ex0 1 (g 0 1))) := hyp List.mem_cons_self
  have start := all0Elim total .zero (safeNumZero _ _)
  apply ex0Elim start _ _ (by decide)
  · apply ex0Self 1
    apply ex0Intro (s:=.zero) (safeNumZero _ _)
    exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    decide

theorem graphRangeLeast :
    Derives false (.imp totalGraph (leastFormula 2 1 (rangeAt (v 2)))) := by
  have fresh : Fresh (rangeAt (v 1)) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl <;> decide
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> decide
  have min := leastWitness fresh ((sigmaExact _).mp rfl)
  change D [] _
  apply introImp
  exact mp (lift min) rangeNonempty

theorem graphRangeCheck :
    ∃ c, ∀ wkl, check wkl c (.imp totalGraph (leastFormula 2 1 (rangeAt (v 2)))) = true :=
  sharedCertificate graphRangeLeast

def firstAt (x : Nat) (a : Form) :=
  indPrefix 2 x (.neg ((a.subst0 x (v 1)).subst0 1 (v 2)))

/-- Least witness at an arbitrary fresh coordinate. The coordinate can then
remain fixed as a parameter in the next minimization. -/
private theorem atCoordinate {x : Nat} (n : 5 < x) (h : Fresh p) (free : 1 ∉ p.freeNumVars)
    (nb : x∉boundNums p) (s : SigmaOne (p.subst0 x (v 1))) :
    D [] (.imp (.ex0 x p) (.ex0 x (.and p (firstAt x p)))) := by
  let a := p.subst0 x (v 1)
  have ha : Fresh a := by
    constructor
    · intro j hj e
      rcases formSubstFree e with ⟨f,_⟩|m
      · exact h.free _ hj f
      · simp [Term.vars] at m
        subst j
        contradiction
    · unfold a
      rw [boundNums_subst]
      exact h.bound
  have ne : x ≠ 1 := by omega
  have fresh : x∉a.freeNumVars := formVarRemoved _ _ _ ne
  have fresh' : x∉(a.subst0 1 (v 2)).freeNumVars := by
    intro e
    rcases formSubstFree e with ⟨f,_⟩|m
    · exact fresh f
    · simp [Term.vars] at m
      omega
  have one : 1∉boundNums p := h.bound 1 (by decide)
  apply introImp
  have start : D [.ex0 x p] (.ex0 1 a) := renameBound ne free nb one (hyp List.mem_cons_self)
  have result : D [.ex0 x p] (minimum a) := by
    have d := mp (lift (leastWitness ha s)) start
    rw [leastFormula,formBack _ _ _ (by decide) (ha.free 2 (by decide))
      (ha.bound 1 (by decide)) (ha.bound 2 (by decide))] at d
    exact d
  have ne2 : x ≠ 2 := by omega
  have moved := renameBound (Ne.symm ne)
    (by simp [earlier,indPrefix,Form.and,Form.freeNumVars,fresh,fresh',v,Term.vars,ne,ne2])
    (by simp [earlier,indPrefix,Form.and,boundNums,boundNums_subst,a,one])
    (by simp [earlier,indPrefix,Form.and,boundNums,boundNums_subst,a,nb,ne2]) result
  have earlierEq : (earlier a).subst0 1 (v x) = firstAt x p := by
    simp only [earlier,indPrefix,Form.subst0,Term.subst,ite_true,
      substNumFresh _ _ _ (formVarRemoved a 1 2 (by decide)),v]
    rfl
  have back : a.subst0 1 (v x) = p := formBack p x 1 ne free nb one
  simpa only [List.nil_append,Form.and,Form.subst0,earlierEq,back] using moved

def project : List Nat → Form → Form
  | [], a => a
  | x::xs, a => .ex0 x (project xs a)

/-- A row exists and for each coordinate, at the selected earlier
coordinates, no smaller value can be extended to any row. -/
def lexMinimum : List Nat → Form → Form
  | [], a => a
  | x::xs, a => .ex0 x (.and (lexMinimum xs a) (firstAt x (project xs a)))

private theorem projectFresh {xs : List Nat} (h : Fresh p) (free : 1∉p.freeNumVars)
    (names : ∀ x∈xs,5<x) :
    Fresh (project xs p) ∧ 1∉(project xs p).freeNumVars := by
  induction xs with
  | nil => exact ⟨h,free⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y hy => names y (by simp [hy]))
    have nx := names x List.mem_cons_self
    constructor
    · constructor
      · intro j hj
        simp [project, Form.ex0, Form.freeNumVars,a.free j hj]
      · intro j hj
        have ne : j ≠ x := by simp at hj; omega
        simp [project, Form.ex0, boundNums, a.bound j hj,ne]
    · simp [project, Form.ex0, Form.freeNumVars,b]

private theorem projectSigma {xs : List Nat} {x : Nat} (ne : x∉xs)
    (g : SigmaOne (p.subst0 x (v 1))) :
    SigmaOne ((project xs p).subst0 x (v 1)) := by
  induction xs with
  | nil => exact g
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at ne
    simp only [project,Form.ex0,Form.subst0,ite_eq_right (Ne.symm ne.1)]
    exact Or.inr (ih ne.2)

private theorem projectBound {xs : List Nat} {x : Nat} (ne : x∉xs)
    (nb : x∉boundNums p) : x∉boundNums (project xs p) := by
  induction xs with
  | nil => exact nb
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at ne
    simp [project,Form.ex0,boundNums,ne.1,ih ne.2]

/-- Lexicographic least-number principle for finite tuples. Every induction
instance in the resulting proof satisfies the published Σ₁ guard. -/
theorem lexLeast {xs : List Nat} (h : Fresh p) (free : 1∉p.freeNumVars)
    (unique : xs.Nodup) (vars : ∀ x∈xs,5<x ∧ x∉boundNums p ∧ SigmaOne (p.subst0 x (v 1))) :
    Derives false (.imp (project xs p) (lexMinimum xs p)) := by
  induction xs with
  | nil => exact hilbert.imp_id p
  | cons x xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp unique
    have hv := fun y (hy : y∈xs) => vars y (List.mem_cons_of_mem x hy)
    obtain ⟨name,nb,g⟩ := vars x List.mem_cons_self
    obtain ⟨clean,f⟩ := projectFresh h free (fun y hy => (hv y hy).1)
    have obtainFirst := atCoordinate name clean f (projectBound ne nb) (projectSigma ne g)
    refine hilbert.imp_syl obtainFirst (exMap x ?_)
    apply introImp
    have row : D [.and (project xs p) (firstAt x (project xs p))]
        (.and (project xs p) (firstAt x (project xs p))) := hyp List.mem_cons_self
    exact pair (mp (lift (ih rest hv)) (left row)) (right row)

/-- The checker accepts one and the same tree for both profiles. -/
theorem lexCheck {xs : List Nat} (h : Fresh p) (free : 1∉p.freeNumVars)
    (unique : xs.Nodup) (vars : ∀ x∈xs,5<x ∧ x∉boundNums p ∧ SigmaOne (p.subst0 x (v 1))) :
    ∃ c, ∀ wkl, check wkl c (.imp (project xs p) (lexMinimum xs p)) = true :=
  sharedCertificate (lexLeast h free unique vars)

namespace Decode

private theorem addS (a b : Term) : D Γ (.eq (.add a (.succ b)) (.succ (.add a b))) :=
  lift (.ax (.pa4 a b) trivial trivial)

private theorem addZ (a : Term) : D Γ (.eq (.add a .zero) a) :=
  lift (.ax (.pa3 a) trivial trivial)

private theorem double (t : Term) :
    D Γ (.eq (.add (.succ t) (.succ t)) (.succ (.succ (.add t t)))) :=
  eqTrans (lift (succ_add _ _)) (congrSucc (addS t t))

private theorem twice (a b : Term) :
    D Γ (.eq (.add a (.succ (.succ b))) (.succ (.succ (.add a b)))) :=
  eqTrans (addS a _) (congrSucc (addS a _))

private def prod (a : Term) := Term.mul a (.succ a)

private theorem sameProd {a b : Term} (h : D Γ (.eq a b)) :
    D Γ (.eq (prod a) (prod b)) := congrMul h (congrSucc h)

private theorem grow (y : Term) :
    D Γ (.eq (prod (.succ y)) (.succ (.succ (.add (prod y) (.add y y))))) := by
  have expand : D Γ (.eq (.mul y (.succ (.succ y))) (.add (prod y) y)) :=
    lift (.ax (.pa6 y (.succ y)) trivial trivial)
  exact eqTrans (lift (succMul y (.succ (.succ y))))
    (eqTrans (congrAddLeft _ expand)
      (eqTrans (twice _ _) (congrSucc (congrSucc (lift (addAssoc (prod y) y y))))))

/-- The last entry on a Cantor diagonal advances to the next diagonal. -/
private theorem reset {x y z : Term} (h : D Γ (pairFormula x y z)) (zero : D Γ (.eq x .zero)) :
    D Γ (pairFormula (.succ y) .zero (.succ z)) := by
  have sum := eqTrans (congrAddLeft y zero) (lift (zero_add y))
  have old := eqTrans h (congrAddLeft (.add y y) (sameProd sum))
  have new : D Γ (.eq (.add (prod (.add (.succ y) .zero)) (.add .zero .zero))
      (prod (.succ y))) := eqTrans (congrAdd (sameProd (addZ _)) (addZ _)) (addZ _)
  exact eqTrans (double z) (eqTrans (congrSucc (congrSucc old))
    (eqSymm (eqTrans new (grow y))))

/-- Away from the last entry the sum of both coordinates stays fixed. -/
private theorem advance {x y z a : Term} (h : D Γ (pairFormula x y z))
    (e : D Γ (.eq x (.succ a))) : D Γ (pairFormula a (.succ y) (.succ z)) := by
  have sum := eqTrans (congrAddLeft y e) (eqTrans (lift (succ_add _ _)) (eqSymm (addS a y)))
  have old := eqTrans h (congrAddLeft (.add y y) (sameProd sum))
  have new := eqTrans (congrAddRight (prod (.add a (.succ y))) (double (Γ:=Γ) y)) (twice _ _)
  exact eqTrans (double z) (eqTrans (congrSucc (congrSucc old)) (eqSymm new))

def existsPair (z : Term) := Form.ex0 7 (.ex0 6 (pairFormula (v 6) (v 7) z))

private theorem atZero : D [] (existsPair .zero) := by
  apply ex0Intro (s:=.zero) (safeNumZero _ _)
  apply ex0Intro (s:=.zero) (safeNumZero _ _)
  have e : D [] (.eq (prod (.add .zero .zero)) .zero) :=
    eqTrans (sameProd (addZ _)) (lift (zero_mul _))
  exact eqTrans (addZ _) (eqSymm (eqTrans (congrAdd e (addZ _)) (addZ _)))

private theorem next : D [existsPair (v 8)] (existsPair (.succ (v 8))) := by
  let a := existsPair (v 8)
  let b := Form.ex0 6 (pairFormula (v 6) (v 7) (v 8))
  let c := pairFormula (v 6) (v 7) (v 8)
  let Δ := [a,b,c]
  apply ex0Elim (show D [a] a from hyp List.mem_cons_self) _ _ (by decide)
  · apply ex0Elim (show D [a,b] b from hyp (by simp)) _ _ (by decide)
    · have d : D Δ c := hyp (by simp [Δ])
      refine mp ((under Δ).or_elim (introImp ?_) (introImp ?_))
        (lift (natCases (v 6) 9 (by decide)))
      · apply ex0Intro (s:=.zero) (safeNumZero _ _)
        apply ex0Intro (s:=.succ (v 7))
        · trivial
        · exact reset (x:=v 6) (y:=v 7) (z:=v 8) (more _ d) (hyp (by simp))
      · let e := Form.eq (v 6) (.succ (v 9))
        apply ex0Elim (x:=9) (p:=e) (hyp (by simp [e,v])) _ _ (by decide)
        · apply ex0Intro (s:=.succ (v 7)) (safeNumSuccSelf _ _)
          apply ex0Intro (s:=v 9)
          · trivial
          · exact advance (x:=v 6) (y:=v 7) (z:=v 8) (a:=v 9)
              (more _ (more _ d)) (hyp (p:=e) (by simp))
        · intro f m
          simp [Δ] at m
          rcases m with rfl|rfl|rfl|rfl <;> decide
    · intro f m
      simp at m
      rcases m with rfl|rfl <;> decide
  · intro f m
    obtain rfl := List.mem_singleton.mp m
    decide

/-- Every code has a Cantor decomposition. All quantifiers in the induction
formula precede the polynomial identity of CodedOmega.pairFormula. -/
theorem total : Derives false (.all0 8 (existsPair (v 8))) :=
  ind (Γ:=[]) (x:=8) (p:=existsPair (v 8)) ((sigmaExact _).mp rfl) (safeNumZero _ _) (safeNumSuccSelf _ _) atZero next (by simp)

end Decode

/-- A decoded two-coordinate row in the range of the literal coded graph.
The code variable is 8 and the coordinates are 6 and 7. -/
def pairRow := Form.ex0 8 (.ex0 0 (.ex0 3
  (.and (.and (pairFormula (v 0) (v 8) (v 3)) (.mem (v 3) 0))
    (pairFormula (v 6) (v 7) (v 8)))))

private theorem pairHit :
    D [totalGraph] (project [6,7] pairRow) := by
  have init : D [totalGraph] (.ex0 8 (rangeAt (v 8))) :=
    renameBound (x:=1) (y:=8) (by decide) (by decide) (by decide) (by decide) rangeNonempty
  apply ex0Elim init _ _ (by decide)
  · let r := rangeAt (v 8)
    let g := graphMember 0 3 (v 0) (v 8)
    let b := Form.and (pairFormula (v 0) (v 8) (v 3)) (.mem (v 3) 0)
    let y := Form.ex0 6 (pairFormula (v 6) (v 7) (v 8))
    let c := pairFormula (v 6) (v 7) (v 8)
    apply ex0Elim (show D [totalGraph,r] r from hyp (by simp)) _ _ (by decide)
    · apply ex0Elim (show D [totalGraph,r,g] g from hyp (by simp)) _ _ (by decide)
      · have can : D [totalGraph,r,g,b] (Decode.existsPair (v 8)) :=
          all0Self (lift Decode.total)
        apply ex0Elim can _ _ (by decide)
        · apply ex0Elim (show D [totalGraph,r,g,b,y] y from hyp (by simp)) _ _ (by decide)
          · apply ex0Self 6
            apply ex0Self 7
            apply ex0Self 8
            apply ex0Self 0
            apply ex0Self 3
            exact pair (hyp (p:=b) (by simp)) (hyp (p:=c) (by simp [c]))
          · intro f e
            simp at e
            rcases e with rfl|rfl|rfl|rfl|rfl <;> decide
        · intro f e
          simp at e
          rcases e with rfl|rfl|rfl|rfl <;> decide
      · intro f e
        simp at e
        rcases e with rfl|rfl|rfl <;> decide
    · intro f e
      simp at e
      rcases e with rfl|rfl <;> decide
  · intro f e
    obtain rfl := List.mem_singleton.mp e
    decide

theorem pairMinimum : Derives false (.imp totalGraph (lexMinimum [6,7] pairRow)) := by
  have clean : Fresh pairRow := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl <;> decide
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> decide
  have step := lexLeast (xs:=[6,7]) clean (by decide) (by decide) (by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact ⟨by decide,by decide,(sigmaExact _).mp rfl⟩)
  exact hilbert.imp_syl (introImp (Γ:=[]) (p:=totalGraph) pairHit) step

theorem pairMinimumCheck :
    ∃ c, ∀ wkl, check wkl c (.imp totalGraph (lexMinimum [6,7] pairRow)) = true :=
  sharedCertificate pairMinimum

namespace Pair

def smaller (y : Term) :=
  Form.ex0 11 (.or
    (.and (.lt (v 11) (v 6)) (.ex0 10 (pairFormula (v 11) (v 10) y)))
    (.and (.lt (v 11) (v 7)) (pairFormula (v 6) (v 11) y)))

/-- An edge must take each decoding of the old code to a lexicographically
earlier decoding of the new code. This is an object-language formula. -/
def drop (y x : Term) :=
  Form.all0 6 (.all0 7 (.imp (pairFormula (v 6) (v 7) x) (smaller y)))

private abbrev lowHead := firstAt 6 (.ex0 7 pairRow)
private abbrev lowTail := firstAt 7 pairRow
private abbrev next := graphMember 0 3 (.succ (v 0)) (v 9)
private abbrev dataAt := Form.and (pairFormula (.succ (v 0)) (v 9) (v 3)) (.mem (v 3) 0)

private theorem safe {x : Nat} {t : Term} {a : Form} (h : L2Logic.ACA0.safe0 x t a = true) :
    SafeSubst0 x t a := (L2Logic.ACA0.safe0_exact _ _ _).mp h

private theorem obtainEx {x : Nat} {a b : Form} (d : D Γ (.ex0 x a))
    (fresh : x ∉ Γ.flatMap Form.freeNumVars) (clean : x ∉ b.freeNumVars)
    (proof : D (Γ ++ [a]) a → D (Γ ++ [a]) b) : D Γ b :=
  ex0Elim d (proof (hyp (by simp))) (fun f hf h => fresh (List.mem_flatMap.mpr ⟨f,hf,h⟩)) clean

private theorem headImpossible (h : D Γ lowHead) (row : D Γ dataAt)
    (lt : D Γ (.lt (v 11) (v 6))) (paired : D Γ (pairFormula (v 11) (v 10) (v 9))) :
    D Γ Form.bot := by
  have m := mp (all0Elim h (v 11) (safe rfl)) lt
  refine mp (mp ((under Γ).ex_falso _ _) m) ?_
  apply ex0Intro (s:=v 10) (safe rfl)
  apply ex0Intro (s:=v 9) (safe rfl)
  apply ex0Intro (s:=.succ (v 0)) (safe rfl)
  exact ex0Self 3 (pair row paired)

private theorem tailImpossible (h : D Γ lowTail) (row : D Γ dataAt)
    (lt : D Γ (.lt (v 11) (v 7))) (paired : D Γ (pairFormula (v 6) (v 11) (v 9))) :
    D Γ Form.bot := by
  have m := mp (all0Elim h (v 11) (safe rfl)) lt
  refine mp (mp ((under Γ).ex_falso _ _) m) ?_
  apply ex0Intro (s:=v 9) (safe rfl)
  apply ex0Intro (s:=.succ (v 0)) (safe rfl)
  exact ex0Self 3 (pair row paired)

private theorem assumeF {a b : Form} (d : D (Γ ++ [a]) a → D (Γ ++ [a]) b) :
    D Γ (.imp a b) := introImp (d (hyp (by simp)))

private theorem impossible :
    D [] (.imp lowHead (.imp lowTail (.imp next (.imp (smaller (v 9)) Form.bot)))) := by
  apply introImp
  apply introImp
  apply introImp
  apply introImp
  let Δ := [lowHead,lowTail,next,smaller (v 9)]
  have g : D Δ next := hyp (by simp [Δ])
  apply obtainEx g (by decide) (by decide)
  intro row
  have desc : D (Δ ++ [dataAt]) (smaller (v 9)) := hyp (by simp [Δ])
  apply obtainEx desc (by decide) (by decide)
  intro both
  refine mp ((under _).or_elim (assumeF ?_) (assumeF ?_)) both
  · intro branch
    apply obtainEx (right branch) (by decide) (by decide)
    intro pairD
    exact headImpossible (hyp (by simp [Δ])) (hyp (by simp [Δ])) (more _ (left branch)) pairD
  · intro branch
    exact tailImpossible (hyp (by simp [Δ])) (hyp (by simp [Δ])) (left branch) (right branch)

private abbrev desc := descendingGraph (drop (v 2) (v 1))

private theorem graphNext :
    D [] (.imp totalGraph (.ex0 9 next)) := by
  apply assumeF
  intro total
  have atNext : D [totalGraph] (.ex0 1 (graphMember 0 3 (.succ (v 0)) (v 1))) :=
    all0Elim (x:=0) (p:=.ex0 1 (g 0 1)) total (.succ (v 0)) (safe rfl)
  exact renameBound (x:=1) (y:=9) (by decide) (by decide) (by decide) (by decide) atNext

private theorem nextFails (head : D Γ lowHead) (tail : D Γ lowTail)
    (current : D Γ (g 0 8)) (decomp : D Γ (pairFormula (v 6) (v 7) (v 8)))
    (down : D Γ desc) (n : D Γ next) : D Γ Form.bot := by
  have d := all0Elim (all0Elim (all0Self down) (v 8) (safe rfl)) (v 9) (safe rfl)
  have e : D Γ (drop (v 9) (v 8)) := mp (mp d current) n
  have result := mp (all0Self (all0Self e)) decomp
  exact mp (mp (mp (mp (lift impossible) head) tail) n) result

/-- A total graph with this projection property is impossible. No
functionality of the graph or uniqueness of the decomposition is needed. -/
theorem contradiction : D [totalGraph,desc] Form.bot := by
  have lowest := mp (lift pairMinimum) (hyp (Γ:=[totalGraph,desc]) List.mem_cons_self)
  apply obtainEx lowest (by decide) (by decide)
  intro head
  apply obtainEx (left head) (by decide) (by decide)
  intro tail
  apply obtainEx (left tail) (by decide) (by decide)
  intro row
  apply obtainEx row (by decide) (by decide)
  intro entry
  apply obtainEx entry (by decide) (by decide)
  intro record
  have nextExists := mp (lift graphNext) (hyp (Γ:=[totalGraph,desc]) List.mem_cons_self)
  apply obtainEx (more _ (more _ (more _ (more _ (more _ nextExists))))) (by decide) (by decide)
  intro nextProof
  exact nextFails (more _ (more _ (more _ (more _ (more _ (right head))))))
    (more _ (more _ (more _ (more _ (right tail))))) (ex0Self 3 (more _ (left record)))
    (more _ (right record)) (hyp (by simp)) nextProof

/-- It suffices to decode actual comparison edges in the restricted
calculus. The object proof cannot use a host extensional equality. -/
theorem byComparison {cmp : Form} (h : Derives false (.imp cmp (drop (v 2) (v 1)))) :
    Derives false (wellOrderFormula (.eq .zero .zero) cmp) :=
  Ground.TupleProofs.byProjectedComparison contradiction h

theorem projectedCheck :
    ∃ c, ∀ wkl, check wkl c (wellOrderFormula (.eq .zero .zero) (drop (v 2) (v 1))) = true :=
  sharedCertificate (byComparison (hilbert.imp_id _))

open L2Logic.ACA0.PRWellFoundedness

theorem graphCheck (p : Aperture.Bridge.PR 2)
    (edge : Derives false (.imp (rel p (v 2) (v 1)) (drop (v 2) (v 1)))) :
    ∃ c, Ground.Source.check false (p,c) = true ∧ Ground.Source.check true (p,c) = true := by
  obtain ⟨c,ok⟩ := sharedCertificate (byComparison edge)
  exact ⟨c,ok false,ok true⟩

open L2Logic.Indexed L2Logic.OmegaExponent
open PALogic.Spec.PA (Env)
open Aperture.Batch

private theorem dropMeaning (x y : Nat) :
    (∀ a b, encode a b = x → ∃ c,
      (c<a ∧ ∃ d, encode c d = y) ∨ (c<b ∧ encode a c = y)) ↔
        Ground.Tuple.before 1 y x := by
  rw [Ground.Tuple.before_succ, Prod.lex_def, Ground.Tuple.before_zero]
  constructor
  · intro h
    obtain ⟨c,⟨lt,d,e⟩|⟨lt,e⟩⟩ := h _ _ (encoded x)
    · rw [← e,decoded]
      exact Or.inl lt
    · rw [← e,decoded]
      exact Or.inr ⟨rfl,lt⟩
  · intro h a b ab
    rw [← ab,decoded] at h
    rcases h with lt|⟨eq,lt⟩
    · exact ⟨_,.inl ⟨lt,_,encoded y⟩⟩
    · change (decode y).1 = a at eq
      exact ⟨_,.inr ⟨lt,by rw [← eq,encoded]⟩⟩

private theorem existsNum {U : Type} (M : U → Nat → Prop) (a : Env) (s : IndexEnv U)
    (x : Nat) (f : Form) :
    (Form.ex0 x f).holdsIndexed M a s ↔ ∃ n, f.holdsIndexed M (a.update x n) s :=
  Classical.not_forall_not

/-- Standard meaning at every assignment. No object derivation follows
from this biconditional by itself. -/
theorem sameMeaning {U : Type} (M : U → Nat → Prop) (a : Env) (s : IndexEnv U) :
    (drop (v 2) (v 1)).holdsIndexed M a s ↔
      (rel (Ground.Tuple.predicate 1) (v 2) (v 1)).holdsIndexed M a s := by
  rw [Ground.Source.relMeaning]
  refine Iff.trans ?_ (dropMeaning (a 1) (a 2))
  change (∀ u w, (pairFormula (v 6) (v 7) (v 1)).holdsIndexed M
      ((a.update 6 u).update 7 w) s →
      (smaller (v 2)).holdsIndexed M ((a.update 6 u).update 7 w) s) ↔ _
  simp only [smaller,existsNum,l2_or_holds,l2_and_holds,pairIndexed]
  rfl

/-- The same certificate cannot silently turn projected edge syntax
into the PR comparison, even when the source guard is changed. -/
theorem noRetarget {c : ACA0.Certificate} {a : Bool}
    (h : check a c (wellOrderFormula (.eq .zero .zero) (drop (v 2) (v 1))) = true)
    (b : Bool) : Ground.Source.check b (Ground.Tuple.predicate 1, c) = false := by
  have different : wellOrderFormula (.eq .zero .zero) (drop (v 2) (v 1)) ≠
      Ground.Source.sentence (Ground.Tuple.predicate 1) := by decide
  apply Bool.eq_false_iff.mpr
  intro h'
  exact different (((checkExact _ _ _).mp h).2.2.symm.trans
    ((Ground.Source.exact _ _).mp h').2.2)

end Pair
end L2Logic.RCA0.Least
