import Std

/-! Finite-receipt diagonal obstruction. This module treats the operational
argument of Article 1, Theorem 9.6. A receipt verifier is an explicit
bounded stage predicate; the programming model's enumeration theorem
and primitive-recursive realization of its checker remain separate.
The tree does not call an unbounded interpreter in membership. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Diagonal

structure Receipts where
  result : Nat → Nat → Nat → Option Nat
  unique : ∀ {e x i j a b}, result e x i = some a → result e x j = some b →
    i = j ∧ a = b

structure Target where
  legal : Nat → Bool
  less : Nat → Nat → Bool
  wf : WellFounded (fun (a b : Nat) => legal a = true ∧ less a b = true)

structure Node where
  program : Nat
  packets : List Nat
  deriving DecidableEq

variable (R : Receipts) (A : Target) (encode : Node → Nat)

/-- Reverse packet list, so the recursive call verifies the prefix.
None means invalid; some none is the empty record; some (some a)
carries the last successful label of the parent. -/
def checked (e : Nat) : List Nat → Option (Option Nat)
  | [] => some none
  | i :: p => do
    let old ← checked e p
    let a ← R.result e (encode ⟨e,p⟩) i
    if A.legal a && (match old with | none => true | some b => A.less a b)
    then some (some a) else none

def valid (x : Node) := (checked R A encode x.program x.packets).isSome = true

def edge (y x : Node) : Prop :=
  ∃ i, y = ⟨x.program,i :: x.packets⟩ ∧ valid R A encode y

theorem checked_cons {e i : Nat} {p : List Nat} {a : Nat} :
    checked R A encode e (i::p) = some (some a) ↔
      ∃ old, checked R A encode e p = some old ∧
        R.result e (encode ⟨e,p⟩) i = some a ∧ A.legal a = true ∧
        (match old with | none => True | some b => A.less a b = true) := by
  change (do
    let old ← checked R A encode e p
    let b ← R.result e (encode ⟨e,p⟩) i
    if A.legal b && (match old with | none => true | some c => A.less b c)
    then some (some b) else none) = some (some a) ↔ _
  cases h : checked R A encode e p with
  | none => simp
  | some old =>
    cases z : R.result e (encode ⟨e,p⟩) i with
    | none => simp
    | some b =>
      cases old with
      | none =>
        by_cases ok : A.legal b = true
        · simp [ok]; intro e; subst a; exact ok
        · simp [ok]; intro e; subst a; exact Bool.eq_false_iff.mpr ok
      | some c =>
        by_cases ok : A.legal b = true ∧ A.less b c = true
        · simp [ok]; intro e; subst a; exact ok
        · simp [ok]; intro e ha; subst a; exact Bool.eq_false_iff.mpr (fun hc => ok ⟨ha,hc⟩)

theorem checked_none_iff {e : Nat} {p : List Nat} :
    checked R A encode e p = some none ↔ p = [] := by
  cases p with
  | nil => simp [checked]
  | cons i p =>
    change (do
      let old ← checked R A encode e p
      let b ← R.result e (encode ⟨e,p⟩) i
      if A.legal b && (match old with | none => true | some c => A.less b c)
      then some (some b) else none) = some none ↔ _
    cases h : checked R A encode e p with
    | none => simp
    | some old =>
      cases z : R.result e (encode ⟨e,p⟩) i with
      | none => simp
      | some b => simp

theorem childResult {x y : Node} (h : edge R A encode y x) :
    ∃ i a old, y = ⟨x.program,i :: x.packets⟩ ∧
      checked R A encode x.program x.packets = some old ∧
      checked R A encode y.program y.packets = some (some a) ∧
      R.result x.program (encode x) i = some a ∧ A.legal a = true ∧
      (match old with | none => True | some b => A.less a b = true) := by
  rcases x with ⟨e,p⟩
  obtain ⟨i,rfl,h⟩ := h
  unfold valid at h
  cases hC : checked R A encode e (i::p) with
  | none => simp [hC] at h
  | some b =>
    cases b with
    | none => have := (checked_none_iff R A encode).mp hC; contradiction
    | some a =>
      obtain ⟨old, hp, hr, hl, hd⟩ := (checked_cons R A encode).mp hC
      exact ⟨i,a,old,rfl,hp,rfl,hr,hl,hd⟩

theorem childUnique {x y z : Node} (hy : edge R A encode y x)
    (hz : edge R A encode z x) : y = z := by
  obtain ⟨i,a,old,ey,_,_,hy,_,_⟩ := childResult R A encode hy
  obtain ⟨j,b,old',ez,_,_,hz,_,_⟩ := childResult R A encode hz
  have eq := (R.unique hy hz).1
  rw [ey,ez,eq]

theorem accLabel (a : Nat) :
    ∀ x, checked R A encode x.program x.packets = some (some a) →
      Acc (edge R A encode) x := by
  induction a using A.wf.induction with
  | h a ih =>
    intro x h
    constructor
    intro y hy
    obtain ⟨i,b,old,ey,hx,hb,_,hl,hd⟩ := childResult R A encode hy
    rw [h] at hx
    have e : old = some a := Option.some.inj hx.symm
    rw [e] at hd
    exact ih b ⟨hl,hd⟩ y hb

theorem accessible (x : Node) : Acc (edge R A encode) x := by
  constructor
  intro y hy
  obtain ⟨_,a,_,_,_,hb,_,_,_⟩ := childResult R A encode hy
  exact accLabel R A encode a y hb

/-- Since there is at most one child, accessibility gives a finite
bound on every path from each branch node, not merely termination
of each individual path. -/
inductive Path (E : Node → Node → Prop) : Node → Nat → Prop
  | zero (x) : Path E x 0
  | next {x y n} : E y x → Path E y n → Path E x (n+1)

theorem finiteHeight (x : Node) : ∃ b, ∀ n, Path (edge R A encode) x n → n ≤ b := by
  induction accessible R A encode x with
  | intro x _ ih =>
    by_cases has : ∃ y, edge R A encode y x
    · obtain ⟨y,hy⟩ := has
      obtain ⟨b,hb⟩ := ih y hy
      refine ⟨b+1,?_⟩
      intro n p
      cases p with
      | zero => omega
      | @next _ z m hz p =>
        have e := childUnique R A encode hz hy
        subst z
        have := hb _ p
        omega
    · refine ⟨0,?_⟩
      intro n p
      cases p with
      | zero => omega
      | next hz _ => exact False.elim (has ⟨_,hz⟩)

/-- This is the diagonal step for any offered program for the labels.
Success follows from validity and strict decrease at the actual nodes,
not from presuming that the enumeration provides a total evaluator. -/
theorem noLabel (f : Node → Nat) (e : Nat)
    (represented : ∀ x, valid R A encode x →
      ∃ i, R.result e (encode x) i = some (f x))
    (inDomain : ∀ x, valid R A encode x → A.legal (f x) = true)
    (decreases : ∀ x y, edge R A encode y x → A.less (f y) (f x) = true) :
    False := by
  have climb (x : Node) (ex : x.program = e) (ok : valid R A encode x)
      (track : x.packets = [] ∨ ∃ y i, x = ⟨y.program,i::y.packets⟩ ∧
        edge R A encode x y ∧
        checked R A encode x.program x.packets = some (some (f y))) :
      False := by
    induction accessible R A encode x with
    | intro x _ ih =>
      obtain ⟨i, hRun⟩ := represented x ok
      let y : Node := ⟨x.program,i::x.packets⟩
      have result : R.result x.program (encode x) i = some (f x) := by
        rw [ex]; exact hRun
      have out : checked R A encode y.program y.packets = some (some (f x)) := by
        change checked R A encode x.program (i::x.packets) = _
        apply (checked_cons R A encode).mpr
        rcases track with nil | ⟨z,j,hz,hEdge,hVal⟩
        · refine ⟨none,?_,result,inDomain x ok,trivial⟩
          rw [nil]; rfl
        · refine ⟨some (f z), hVal, result,inDomain x ok,?_⟩
          exact decreases z x hEdge
      have hy : edge R A encode y x := ⟨i,rfl,by simp [valid,out]⟩
      exact ih y hy ex (by simp [valid,out])
        (Or.inr ⟨x,i,rfl,hy,out⟩)
  exact climb ⟨e,[]⟩ rfl (by simp [valid,checked]) (Or.inl rfl)

#print axioms childUnique
#print axioms finiteHeight
#print axioms noLabel
end OrdinalProperties.Diagonal
