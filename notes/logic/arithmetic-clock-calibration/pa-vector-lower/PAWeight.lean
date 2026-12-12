import PAGuard
/-! Coefficient extraction from the repository's canonical E0 terms. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib

open BeeperPA.Ordinal BeeperPA.Ordinal.RawE0
namespace Chart

def tally (e : RawE0) : RawE0 → Nat
  | .zero => 0
  | .cons a t => (if e=a then 1 else 0) + tally e t

def coeff (t e : E0) := tally e.val t.val

theorem absent {e x : RawE0} (h : allExpBelow e x) : tally e x = 0 := by
  induction x with
  | zero => rfl
  | cons a t _ ih =>
    simp only [allExpBelow,Bool.and_eq_true] at h
    have m : e ≠ a := by
      intro q; subst a; exact (by simpa [ltb_irrefl] using h.1 : False)
    simp [tally,m,ih h.2]

theorem noneAbove {e a t : RawE0} (u : isCNF (cons a t)) (r : ltb a e) :
    tally e (cons a t) = 0 :=
  absent (Bool.and_eq_true_iff.mpr ⟨r,cnf_tail_exp_le a t u e r⟩)

theorem headPos (x t : RawE0) : 0 < tally x (cons x t) := by
  simp [tally];omega

theorem presentBelow {x e a : RawE0} (u : allExpBelow a x)
    (s : 0 < tally e x) : ltb e a := by
  induction x with
  | zero => contradiction
  | cons b t _ ih =>
    simp only [allExpBelow,Bool.and_eq_true] at u
    by_cases h : e=b
    · exact h.symm ▸ u.1
    · exact ih u.2 (by simpa [tally,h] using s)

theorem cut_iff (x b : E0) : x < E0.omegaPow b ↔ ∀ e, 0 < coeff x e → e < b := by
  rcases x with ⟨_ | ⟨a,t⟩,u⟩
  · exact ⟨fun _ _ v => by contradiction,fun _ => rfl⟩
  constructor
  · intro h e j
    have z := Rank.under (x:=a) (u:=t) (y:=b.val) h
    have pre : allExpBelow b.val (cons a t) = true :=
      Bool.and_eq_true_iff.mpr ⟨z,cnf_tail_exp_le a t u _ z⟩
    exact presentBelow pre (e:=e.val) j
  intro g
  exact Rank.left t zero (x:=a) (y:=b.val) (g ⟨a,(E0.isCNF_tail u).1⟩ (headPos a t))

theorem topDifference (x y : E0) (h : x < y) :
    ∃ e, coeff x e < coeff y e ∧ ∀ j, e < j → coeff x j = coeff y j := by
  rcases x with ⟨x,u⟩
  induction x generalizing y with
  | zero =>
    rcases y with ⟨_ | ⟨f,v⟩,s⟩
    · exact (E0.not_lt_zero _ h).elim
    refine ⟨⟨f,(E0.isCNF_tail s).1⟩,headPos f v,?_⟩
    exact fun j k => (noneAbove (e:=j.val) s k).symm
  | cons a t _ ih =>
    rcases y with ⟨_ | ⟨f,v⟩,s⟩
    · exact (E0.not_lt_zero _ h).elim
    rcases Rank.apart (x:=a) (u:=t) (y:=f) (v:=v) h with m|⟨rfl,l⟩
    · refine ⟨⟨f,(E0.isCNF_tail s).1⟩,?_,?_⟩
      · change tally f (cons a t) < tally f (cons f v)
        rw [noneAbove u m]
        exact headPos _ _
      intro j z
      exact (noneAbove u (ltb_trans a f j.val m z)).trans (noneAbove s z).symm
    obtain ⟨e,tall,b⟩ := ih ⟨v,(E0.isCNF_tail s).2⟩ (E0.isCNF_tail u).2 l
    refine ⟨e,Nat.add_lt_add_left tall _,?_⟩
    exact fun j p => congrArg (fun i => (if j.val=a then 1 else 0) + i) (b _ p)

theorem ext (x y : E0) (e : ∀ a, coeff x a = coeff y a) : x=y := by
  rcases E0.lt_trichotomy x y with t|t|t
  · obtain ⟨i,h,_⟩ := topDifference _ _ t; rw [e i] at h; omega
  · exact t
  · obtain ⟨i,h,_⟩ := topDifference _ _ t; rw [e i] at h; omega

def mono (e : E0) (n : Nat) : E0 := ⟨E0.repeatOmega e.val n,E0.repeatOmega_isCNF _ e.property n⟩

theorem monomial (e a : E0) (n : Nat) :
    coeff (mono e n) a = if a=e then n else 0 := by
  change tally a.val (E0.repeatOmega e.val n) = _
  induction n with
  | zero => simp [E0.repeatOmega,tally]
  | succ n g =>
    simp only [E0.repeatOmega,tally,g]
    by_cases h : a=e
    · simp [h,Nat.add_comm]
    · simp [h,show a.val ≠ e.val from fun t => h (Subtype.ext t)]

theorem combineRaw (e x y : RawE0) :
    tally e (E0.rawNatAdd x y) = tally e x + tally e y := by
  cases x with
  | zero => simp [E0.rawNatAdd,tally]
  | cons a t =>
    cases y with
    | zero => simp [E0.rawNatAdd,tally]
    | cons b s =>
      rw [E0.rawNatAdd]
      split
      · rw [tally,combineRaw e (cons a t) s]
        simp only [tally]
        omega
      · rw [tally,combineRaw e t (cons b s)]
        simp only [tally]
        omega
termination_by sizeOf x + sizeOf y

theorem combine (e x y : E0) :
    coeff (E0.oplus x y) e = coeff x e + coeff y e := combineRaw .. 

open Aperture.Bridge

structure Sheet (r : PR 2) (b : E0) where
  label : Nat → E0
  bound : ∀ x, label x < b
  onto : ∀ e, e < b → ∃ x, label x = e
  order : ∀ x y, Code.Old r x y ↔ label x < label y

variable {r : PR 2} {b : E0}

theorem sameLabel (u : Code.Linear r) (s : Sheet r b) {x y : Nat} (h : s.label x = s.label y) :
    x = y := by
  rcases u.order x y with l|a|l
  · have := (s.order x y).mp l; rw [h] at this; exact (E0.lt_irrefl _ this).elim
  · exact a
  have := (s.order y x).mp l; rw [h] at this; exact (E0.lt_irrefl _ this).elim

theorem oneTiny {e : E0} (h : e < 1) : e=0 := by
  obtain ⟨_ | ⟨a,t⟩,p⟩ := e
  · rfl
  exact (E0.not_lt_zero ⟨a,(E0.isCNF_tail p).1⟩ (Rank.under (x:=a) (u:=t) (y:=zero) h)).elim

theorem naturalLabel (i j : Nat) : i<j ↔ mono 0 i < mono 0 j := by
  constructor
  · intro p
    induction j generalizing i with
    | zero => omega
    | succ j h =>
      cases i with
      | zero => rfl
      | succ i =>
        exact Rank.right zero (u:=E0.repeatOmega zero i) (v:=E0.repeatOmega zero j)
          (h i (Nat.lt_of_succ_lt_succ p))
  intro h
  obtain ⟨e,n,_⟩ := topDifference _ _ h
  simp only [monomial] at n
  split at n
  · exact n
  · omega

def first : Sheet Code.natLT (E0.tau 2) where
  label i := mono 0 i
  bound i := (cut_iff _ 1).mpr (by
    intro e p
    rw [monomial] at p
    split at p
    next h => subst e; rfl
    next => omega)
  onto e p := by
    refine ⟨coeff e 0, ext _ _ ?_⟩
    intro j
    rw [monomial]
    split
    · subst j; rfl
    next n =>
      by_cases q : 0 < coeff e j
      · exact (n (oneTiny ((cut_iff e 1).mp p j q))).elim
      · omega
  order i j := (Code.runNat _ _).trans (naturalLabel _ _)

def polynomial (s : Sheet r b) (x : Nat) : Nat → E0
  | 0 => 0
  | n+1 => E0.oplus (polynomial s x n) (mono (s.label n) (Coeff.atIndex x n))

theorem extract (u : Code.Linear r) (s : Sheet r b) (x i n : Nat) :
    coeff (polynomial s x n) (s.label i) = if i<n then Coeff.atIndex x i else 0 := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [polynomial,combine,monomial,h]
    by_cases e : i=n
    · simp [e]
    · have r : s.label i ≠ s.label n := fun t => e (sameLabel u s t)
      rw [ite_eq_right r]
      split <;> split <;> omega

theorem inside (s : Sheet r b) (x n : Nat) :
    polynomial s x n < E0.omegaPow b := by
  induction n with
  | zero => rfl
  | succ n h =>
    apply (cut_iff ..).mpr
    intro e q
    rw [polynomial,combine,monomial] at q
    split at q
    · subst e; exact s.bound _
    exact (cut_iff ..).mp h e (by omega)

theorem evaluate (u : Code.Linear r) (s : Sheet r b) (x i : Nat) :
    coeff (polynomial s x x) (s.label i) = Coeff.atIndex x i := by
  rw [extract u]
  split
  · rfl
  · exact (Coeff.finite (by omega)).symm

theorem window (uA : Code.Linear r) (s : Sheet r b) (e : RawE0) (c : e.isCNF = true)
    (h : Rank.L e (cons b.val zero)) :
    ∃ n, ∀ i, n ≤ i → tally (s.label i).val e = 0 := by
  induction e with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | cons a t _ k =>
    have u : Rank.L a b.val := Rank.under h
    obtain ⟨j,l⟩ := s.onto ⟨a,(E0.isCNF_tail c).1⟩ u
    have v : Rank.L t (cons b.val zero) := by
      have p := cnf_tail_exp_le a t c _ u
      cases t with
      | zero => rfl
      | cons f z => exact Rank.left _ _ ((Bool.and_eq_true_iff.mp p).1)
    obtain ⟨n,e⟩ := k (E0.isCNF_tail c).2 v
    refine ⟨n+j+1,fun i pi => ?_⟩
    have neq : (s.label i).val ≠ a := fun w =>
      Nat.ne_of_gt (show j<i from by omega) (sameLabel uA s ((Subtype.ext w).trans l.symm))
    simp [tally,neq,e i (by omega)]

theorem from_lt (u : Code.Linear r) (s : Sheet r b) (x y : Nat)
    (h : polynomial s x x < polynomial s y y) : Code.Old (Code.liftOrder r) x y := by
  obtain ⟨e,t,g⟩ := topDifference _ _ h
  have b' := (cut_iff ..).mp (inside s y y) e (Nat.lt_of_le_of_lt (Nat.zero_le _) t)
  obtain ⟨i,rfl⟩ := s.onto _ b'
  simp only [evaluate u] at t
  apply (Code.comparison ..).mpr
  refine ⟨i,t,fun j l => ?_⟩
  simpa only [evaluate u] using g (s.label j) ((s.order _ _).mp l)

def power (u : Code.Linear r) (s : Sheet r b) :
    Sheet (Code.liftOrder r) (E0.omegaPow b) where
  label x := polynomial s x x
  bound x := inside s x x
  onto e l := by
    obtain ⟨n,h⟩ := window u s e.val e.property l
    let f := fun i => coeff e (s.label i)
    refine ⟨Coeff.pack f n,ext _ _ ?_⟩
    intro a
    by_cases w : a < b
    · obtain ⟨i,rfl⟩ := s.onto _ w
      rw [evaluate u]
      exact Coeff.covers f n h i
    have z (q : E0) (p : q < E0.omegaPow b) : coeff q a = 0 :=
      Nat.eq_zero_of_not_pos (fun t => w ((cut_iff _ _).mp p a t))
    exact (z _ (inside ..)).trans (z _ l).symm
  order x y := by
    refine ⟨fun l => ?_,from_lt u s x y⟩
    rcases E0.lt_trichotomy (polynomial s x x) (polynomial s y y) with p|p|p
    · exact p
    · have q : x=y := Coeff.unique (fun i => by rw [←evaluate u s x i,p,evaluate u])
      subst y
      exact ((Code.ordered u).ne _ l).elim
    exact ((Code.ordered u).ne _ ((Code.ordered u).trans l (from_lt u s y x p))).elim

def omega : Sheet Code.omegaToOmega (E0.tau 3) := power Code.ltLinear first

theorem literalMeasure (ρ : Env) :
    Code.omegaEdge.holds ρ ↔ omega.label (ρ 0) < omega.label (ρ 1) :=
  (Code.exactEdge Code.ltLinear _ Code.matchesNat ρ).trans
    ((Code.comparison ..).symm.trans (omega.order _ _))

theorem exactOmega :
    (∃ f : Nat → E0, (∀ x, f x < E0.omegaPow E0.omega) ∧
      (∀ e, e < E0.omegaPow E0.omega → ∃ x, f x = e) ∧
      (∀ x y, f x = f y → x=y) ∧
      (∀ ρ : Env, Code.omegaEdge.holds ρ ↔ f (ρ 0) < f (ρ 1))) ∧
    Derives (TI Code.omegaEdge) :=
  ⟨⟨omega.label,omega.bound,omega.onto,fun _ _ e =>
    sameLabel (Code.ordered Code.ltLinear) omega e,literalMeasure⟩,Code.source⟩

#print axioms power
#print axioms exactOmega

end Chart
end PALogic.Spec.PA.Unary.Fib
