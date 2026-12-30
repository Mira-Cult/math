import Lean

/-! Independent staged finite-support Bachmann–Howard syntax. A stage has
an initial copy of every earlier stage, a literal ω block, then a genuine
variable-dependent trace order. The adapter supplies trace validity and
comparison on finite incidence labels, not a rank oracle. -/
namespace StagedBH

universe u
structure TraceSpec (Trace : Type u) where
  legal : Nat → Nat → Trace → Nat → Bool
  cmp : Trace → Trace → (Nat → Nat → Ordering) → Ordering

inductive Term (Trace : Type u) where
  | omega (stage n : Nat)
  | psi (stage : Nat) (trace : Trace) (support : List (Term Trace))
  deriving Repr

namespace Term
variable {Trace : Type u}
def stage : Term Trace → Nat
  | .omega s _ | .psi s _ _ => s

def supports : Term Trace → List (Term Trace)
  | .omega _ _ => []
  | .psi _ _ xs => xs

/-- Built-in tree size is only used to bound recursive comparison. No
syntactic label size is used as an ordinal rank. -/
def size : Term Trace → Nat
  | .omega _ _ => 1
  | .psi _ _ xs => 1 + listSize xs
where
  listSize : List (Term Trace) → Nat
    | [] => 0
    | t :: ts => size t + listSize ts

@[simp] theorem size_omega (s n : Nat) : size (Term.omega s n : Term Trace) = 1 := rfl
@[simp] theorem size_psi (s : Nat) (t : Trace) (xs : List (Term Trace)) :
    size (.psi s t xs) = 1 + size.listSize xs := rfl

theorem supportSmaller (a b : Term Trace) (h : b ∈ a.supports) : b.size < a.size := by
  cases a with
  | omega s n => simp [supports] at h
  | psi s t xs =>
    simp only [supports] at h
    have aux : ∀ xs : List (Term Trace), b ∈ xs → b.size ≤ size.listSize xs := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro hh
        simp only [List.mem_cons] at hh
        simp only [size.listSize]
        rcases hh with he | hh
        · subst x; exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih hh) (Nat.le_add_left _ _)
    have hh := aux xs h
    simp only [size_psi]
    omega

theorem sizePos (a : Term Trace) : 0 < a.size := by cases a <;> simp only [size_omega,size_psi] <;> omega
end Term

syntax "Ψ[" term "](" term ";" term,* ")" : term
macro_rules
 | `(Ψ[$s:term]($t:term; $xs:term,*)) => `(Term.psi $s $t [$xs,*])
notation "Ω[" s ";" n "]" => Term.omega s n

variable {Trace : Type u}

def natCmp (x y : Nat) : Ordering := compareOfLessAndEq x y

def incidenceCmp (cmp : Term Trace → Term Trace → Ordering)
    (xs ys : List (Term Trace)) (i j : Nat) : Ordering :=
  match xs[i]?, ys[j]? with
  | some a, some b => cmp a b
  | _, _ => natCmp i j

/-- Argument comparison at a single stage. The previous-stage constant
block is represented directly by its old syntax, not copied by a wrapper. -/
def argumentCmp (spec : TraceSpec Trace) (cmp : Term Trace → Term Trace → Ordering) :
    Term Trace → Term Trace → Ordering
  | .omega _ n, .omega _ m => natCmp n m
  | .omega _ _, .psi _ _ _ => .lt
  | .psi _ _ _, .omega _ _ => .gt
  | .psi _ t xs, .psi _ u ys => spec.cmp t u (incidenceCmp cmp xs ys)

/-- The finite trace BH comparator. Stage comparison is definitional;
constant ω terms precede all new collapsed traces at their stage. -/
def cmpFuel (spec : TraceSpec Trace) : Nat → Term Trace → Term Trace → Ordering
  | 0, _, _ => .eq
  | n+1, a, b =>
    match natCmp a.stage b.stage with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match a,b with
      | .omega _ i, .omega _ j => natCmp i j
      | .omega _ _, .psi _ _ _ => .lt
      | .psi _ _ _, .omega _ _ => .gt
      | .psi _ t xs, .psi _ u ys =>
        if ys.any (fun y => cmpFuel spec n a y != .gt) then .lt
        else if xs.any (fun x => cmpFuel spec n b x != .gt) then .gt
        else spec.cmp t u (incidenceCmp (cmpFuel spec n) xs ys)

def fuelFor (a b : Term Trace) : Nat := a.size + b.size + 1

def compare (spec : TraceSpec Trace) (a b : Term Trace) : Ordering :=
  cmpFuel spec (fuelFor a b) a b

def strictInc (spec : TraceSpec Trace) : List (Term Trace) → Bool
  | [] | [_] => true
  | a :: b :: xs => compare spec a b == .lt && strictInc spec (b :: xs)

def legalFuel (spec : TraceSpec Trace) (grade : Nat) : Nat → Term Trace → Bool
  | 0, _ => false
  | _+1, .omega _ _ => true
  | n+1, .psi s t xs =>
    spec.legal grade s t xs.length &&
    xs.all (fun x => (x.stage ≤ s) && legalFuel spec grade n x) && strictInc spec xs

def legal (spec : TraceSpec Trace) (grade : Nat) (a : Term Trace) : Bool :=
  legalFuel spec grade (a.size+1) a

def legalMaster (spec : TraceSpec Trace) (a : Term Trace) : Bool := legal spec a.stage a

theorem natCmp_lt {a b : Nat} (h : a < b) : natCmp a b = .lt := by
  unfold natCmp compareOfLessAndEq
  simp [h]

theorem natCmp_gt {a b : Nat} (h : b < a) : natCmp a b = .gt := by
  unfold natCmp compareOfLessAndEq
  have hne : a ≠ b := by omega
  have hn : ¬a < b := by omega
  simp [hn,hne]

@[simp] theorem natCmp_same (a : Nat) : natCmp a a = .eq := by
  simp [natCmp, compareOfLessAndEq]

theorem stageLT (spec : TraceSpec Trace) {a b : Term Trace} (h : a.stage < b.stage) :
    compare spec a b = .lt := by
  simp [compare, fuelFor, cmpFuel, natCmp_lt h]

theorem stageGT (spec : TraceSpec Trace) {a b : Term Trace} (h : b.stage < a.stage) :
    compare spec a b = .gt := by
  simp [compare, fuelFor, cmpFuel, natCmp_gt h]

/-- Every finite stage embeds as an initial block in every later stage.
This direction is true even before any semantic trace theorem. -/
theorem noLaterBelow (spec : TraceSpec Trace) {a b : Term Trace} (h : compare spec a b = .lt) :
    a.stage ≤ b.stage := by
  by_cases hs : a.stage ≤ b.stage
  · exact hs
  · have hh := stageGT spec (a:=a) (b:=b) (by omega)
    rw [hh] at h; contradiction

/-- In its own stage the literal ω block is order-isomorphic to ℕ. -/
theorem omegaCompare (spec : TraceSpec Trace) (s m n : Nat) :
    compare spec (Ω[s;m]) (Ω[s;n]) = natCmp m n := by
  simp [compare, fuelFor, cmpFuel, Term.stage]

theorem omegaBelowPsi (spec : TraceSpec Trace) (s n : Nat) (t : Trace) :
    compare spec (Ω[s;n]) (Ψ[s](t;)) = .lt := by
  simp [compare, fuelFor, cmpFuel, Term.stage]

theorem omegaBelowPsi' (spec : TraceSpec Trace) (s n : Nat) (t : Trace) (xs : List (Term Trace)) :
    compare spec (Term.omega s n) (Term.psi s t xs) = .lt := by
  simp [compare, fuelFor, cmpFuel, Term.stage]

theorem psiAboveOmega (spec : TraceSpec Trace) (s n : Nat) (t : Trace) (xs : List (Term Trace)) :
    compare spec (Term.psi s t xs) (Term.omega s n) = .gt := by
  simp [compare, fuelFor, cmpFuel, Term.stage]

/-- All finite canonical supports from the ω block (the concrete source
embedding uses these actual indices, not opaque rank constants). -/
def omegaSupports (s : Nat) (ns : List Nat) : List (Term Trace) := ns.map (Term.omega s)

def indexCmp (ns ms : List Nat) (i j : Nat) : Ordering :=
  match ns[i]?, ms[j]? with
  | some a, some b => natCmp a b
  | _, _ => natCmp i j

/-- On actual source trace images, both support clauses are vacuous: every
support is a literal ω term at the same stage, below any ψ trace term. -/
theorem sourceImageCompare (spec : TraceSpec Trace) (s : Nat) (t u : Trace) (ns ms : List Nat) :
    compare spec (Term.psi s t (omegaSupports s ns)) (Term.psi s u (omegaSupports s ms)) =
      spec.cmp t u (indexCmp ns ms) := by
  have hs : ∀ n, n>0 → ∀ i, cmpFuel spec n (Term.psi s t (omegaSupports s ns)) (Term.omega s i) = .gt := by
    intro n hn i; cases n with | zero => omega | succ n => simp [cmpFuel, Term.stage]
  have ht : ∀ n, n>0 → ∀ i, cmpFuel spec n (Term.psi s u (omegaSupports s ms)) (Term.omega s i) = .gt := by
    intro n hn i; cases n with | zero => omega | succ n => simp [cmpFuel, Term.stage]
  let f := Term.size (Term.psi s t (omegaSupports s ns)) + Term.size (Term.psi s u (omegaSupports s ms))
  have hf : 0 < f := by
    have h := Term.sizePos (Term.psi s t (omegaSupports s ns)); dsimp [f]; omega
  unfold compare fuelFor
  change cmpFuel spec (f+1) (Term.psi s t (omegaSupports s ns)) (Term.psi s u (omegaSupports s ms)) = _
  simp only [cmpFuel, Term.stage, natCmp_same]
  have h1 : (omegaSupports s ms).any (fun y => cmpFuel spec f (Term.psi s t (omegaSupports s ns)) y != .gt) = false := by
    simp only [omegaSupports, List.any_eq_false, List.mem_map]
    intro y hy
    obtain ⟨i,hi,rfl⟩ := hy
    simpa [omegaSupports] using hs f hf i
  have h2 : (omegaSupports s ns).any (fun y => cmpFuel spec f (Term.psi s u (omegaSupports s ms)) y != .gt) = false := by
    simp only [omegaSupports, List.any_eq_false, List.mem_map]
    intro y hy
    obtain ⟨i,hi,rfl⟩ := hy
    simpa [omegaSupports] using ht f hf i
  simp only [h1,h2,Bool.false_eq_true,↓reduceIte]
  congr 1
  funext i j
  simp only [incidenceCmp,indexCmp,omegaSupports,List.getElem?_map]
  cases ns[i]? <;> cases ms[j]? <;> simp
  case some.some a b =>
    obtain ⟨k,hk⟩ : ∃ k, f = k+1 := ⟨f-1,by omega⟩
    rw [hk]
    simp [cmpFuel, Term.stage]


/-- Extensional congruence of a finite support callback. Invalid indices
never consult the comparator, so no trace-specific bound hypothesis is needed. -/
theorem incidenceCongr {f g : Term Trace → Term Trace → Ordering}
    {xs ys : List (Term Trace)}
    (h : ∀ x, x∈xs → ∀ y, y∈ys → f x y = g x y) :
    incidenceCmp f xs ys = incidenceCmp g xs ys := by
  funext i j
  unfold incidenceCmp
  cases hx : xs[i]? <;> cases hy : ys[j]? <;> simp
  case some.some x y => exact h x (List.mem_of_getElem? hx) y (List.mem_of_getElem? hy)

theorem listAnyCongr {T : Type u} {xs : List T} {p q : T → Bool}
    (h : ∀ a, a∈xs → p a = q a) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.any_cons]
    rw [h a (by simp),ih (fun u hu => h u (by simp [hu]))]

theorem listAllCongr {T : Type u} {xs : List T} {p q : T → Bool}
    (h : ∀ a, a∈xs → p a = q a) : xs.all p = xs.all q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons]
    rw [h a (by simp),ih (fun u hu => h u (by simp [hu]))]

/-- The finite comparison result is independent of fuel as soon as the
combined syntactic sizes fit, even for arbitrary raw traces. -/
theorem cmpFuelStable (spec : TraceSpec Trace) : ∀ n m a b,
    a.size+b.size ≤ n → a.size+b.size ≤ m → cmpFuel spec n a b = cmpFuel spec m a b := by
  intro n
  induction n with
  | zero =>
    intro m a b h _; have hp := Term.sizePos a; omega
  | succ n ih =>
    intro m a b hn hm
    cases m with
    | zero => have hp := Term.sizePos a; omega
    | succ m =>
      cases a with
      | omega s i => cases b <;> rfl
      | psi s t xs =>
        cases b with
        | omega q j => rfl
        | psi q u ys =>
          have hx : ∀ x, x∈xs → x.size < (Term.psi s t xs).size :=
            fun x h => Term.supportSmaller _ _ h
          have hy : ∀ y, y∈ys → y.size < (Term.psi q u ys).size :=
            fun y h => Term.supportSmaller _ _ h
          have hb : ys.any (fun y => cmpFuel spec n (.psi s t xs) y != .gt) =
              ys.any (fun y => cmpFuel spec m (.psi s t xs) y != .gt) := by
            apply listAnyCongr
            intro y h
            have e := hy y h
            rw [ih m (.psi s t xs) y (by omega) (by omega)]
          have ha : xs.any (fun x => cmpFuel spec n (.psi q u ys) x != .gt) =
              xs.any (fun x => cmpFuel spec m (.psi q u ys) x != .gt) := by
            apply listAnyCongr
            intro x h
            have e := hx x h
            rw [ih m (.psi q u ys) x (by omega) (by omega)]
          have hc : incidenceCmp (cmpFuel spec n) xs ys = incidenceCmp (cmpFuel spec m) xs ys := by
            apply incidenceCongr
            intro x h y hh
            have e := hx x h; have ee := hy y hh
            exact ih m x y (by omega) (by omega)
          simp only [cmpFuel, hb, ha, hc]

/-- Mathematical recursive equation with no arbitrary fuel argument. -/
theorem psiEquation (spec : TraceSpec Trace) (s : Nat) (t u : Trace)
    (xs ys : List (Term Trace)) :
    compare spec (.psi s t xs) (.psi s u ys) =
      if ys.any (fun y => compare spec (.psi s t xs) y != .gt) then .lt
      else if xs.any (fun x => compare spec (.psi s u ys) x != .gt) then .gt
      else spec.cmp t u (incidenceCmp (compare spec) xs ys) := by
  let n := (Term.psi s t xs).size + (Term.psi s u ys).size
  have hx : ∀ x, x∈xs → x.size < (Term.psi s t xs).size := fun x h => Term.supportSmaller _ _ h
  have hy : ∀ y, y∈ys → y.size < (Term.psi s u ys).size := fun y h => Term.supportSmaller _ _ h
  have hb : ys.any (fun y => cmpFuel spec n (.psi s t xs) y != .gt) =
      ys.any (fun y => compare spec (.psi s t xs) y != .gt) := by
    apply listAnyCongr
    intro y h
    have e := hy y h
    have hle : (Term.psi s t xs).size + y.size ≤ n := by dsimp only [n]; omega
    unfold compare fuelFor
    exact congrArg (fun z => z != .gt) (cmpFuelStable spec n _ _ _ hle (Nat.le_add_right _ _))
  have ha : xs.any (fun x => cmpFuel spec n (.psi s u ys) x != .gt) =
      xs.any (fun x => compare spec (.psi s u ys) x != .gt) := by
    apply listAnyCongr
    intro x h
    have e := hx x h
    have hle : (Term.psi s u ys).size + x.size ≤ n := by dsimp only [n]; omega
    unfold compare fuelFor
    exact congrArg (fun z => z != .gt) (cmpFuelStable spec n _ _ _ hle (Nat.le_add_right _ _))
  have hc : incidenceCmp (cmpFuel spec n) xs ys = incidenceCmp (compare spec) xs ys := by
    apply incidenceCongr
    intro x h y hh
    have e := hx x h; have ee := hy y hh
    have hle : x.size + y.size ≤ n := by dsimp only [n]; omega
    exact cmpFuelStable spec n (fuelFor x y) x y hle (Nat.le_add_right _ _)
  conv => lhs; unfold compare fuelFor; change cmpFuel spec (n+1) _ _
  simp only [cmpFuel,Term.stage,natCmp_same,hb,ha,hc]

/-- Legality too is stable once the raw syntactic tree fits the budget. -/
theorem legalFuelStable (spec : TraceSpec Trace) (g : Nat) : ∀ n m a,
    a.size ≤ n → a.size ≤ m → legalFuel spec g n a = legalFuel spec g m a := by
  intro n
  induction n with
  | zero => intro m a h _; have hp := Term.sizePos a; omega
  | succ n ih =>
    intro m a hn hm
    cases m with
    | zero => have hp := Term.sizePos a; omega
    | succ m =>
      cases a with
      | omega s i => rfl
      | psi s t xs =>
        have h : xs.all (fun x => (x.stage ≤ s) && legalFuel spec g n x) =
            xs.all (fun x => (x.stage ≤ s) && legalFuel spec g m x) := by
          apply listAllCongr
          intro x hh
          have hs := Term.supportSmaller (.psi s t xs) x hh
          rw [ih m x (by omega) (by omega)]
        simp only [legalFuel,h]

@[simp] theorem omegaLegal (spec : TraceSpec Trace) (g s n : Nat) :
    legal spec g (Term.omega s n) = true := by rfl

theorem psiLegalEquation (spec : TraceSpec Trace) (g s : Nat) (t : Trace) (xs : List (Term Trace)) :
    legal spec g (Term.psi s t xs) =
      (spec.legal g s t xs.length &&
       xs.all (fun x => (x.stage ≤ s) && legal spec g x) && strictInc spec xs) := by
  have h : xs.all (fun x => (x.stage ≤ s) && legalFuel spec g (Term.psi s t xs).size x) =
      xs.all (fun x => (x.stage ≤ s) && legal spec g x) := by
    apply listAllCongr
    intro x hh
    have hs := Term.supportSmaller (.psi s t xs) x hh
    have hle : x.size ≤ (Term.psi s t xs).size := by omega
    unfold legal
    exact congrArg (fun b => (x.stage ≤ s) && b) (legalFuelStable spec g _ (x.size+1) x hle (Nat.le_add_right _ _))
  conv => lhs; unfold legal; rw [legalFuel]
  rw [h]


/-- Supports of a legal trace are legal, occur no later than the root,
and form a strictly increasing finite incidence list. -/
theorem legalSupport (spec : TraceSpec Trace) {g s : Nat} {t : Trace} {xs : List (Term Trace)}
    (h : legal spec g (.psi s t xs) = true) {x : Term Trace} (hx : x∈xs) :
    x.stage ≤ s ∧ legal spec g x = true := by
  rw [psiLegalEquation] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.2 x hx

theorem supportLegal (spec : TraceSpec Trace) {g : Nat} {a b : Term Trace}
    (h : legal spec g a = true) (hb : b∈a.supports) : legal spec g b = true := by
  cases a with
  | omega s n => simp [Term.supports] at hb
  | psi s t xs => exact (legalSupport spec h hb).2

/-- Increasing the available grade never changes the comparison function.
This proves literal same-syntax inclusions from monotonic trace admission. -/
theorem legalGradeMono (spec : TraceSpec Trace)
    (mono : ∀ g h s t n, g≤h → spec.legal g s t n = true → spec.legal h s t n = true) :
    ∀ a g h, g≤h → legal spec g a = true → legal spec h a = true := by
  suffices aux : ∀ n a g h, a.size≤n → g≤h → legal spec g a = true → legal spec h a = true from
    fun a g h hle hgood => aux _ a g h (Nat.le_refl _) hle hgood
  intro n
  induction n with
  | zero => intro a g h hs _ _; have hp := Term.sizePos a; omega
  | succ n ih =>
    intro a g h hs hle hg
    cases a with
    | omega s i => rfl
    | psi s t xs =>
      rw [psiLegalEquation] at hg ⊢
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg ⊢
      refine ⟨⟨mono _ _ _ _ _ hle hg.1.1,?_⟩,hg.2⟩
      intro x hx
      have hsmall := Term.supportSmaller (.psi s t xs) x hx
      have hh := hg.1.2 x hx
      exact ⟨hh.1,ih x g h (by omega) hle hh.2⟩

/-- No arbitrary directed-limit argument is used: a strict descent from an
actor of stage n stays in that finite stage. This is the accessibility
transfer from each verified initial stage to the union. -/
theorem unionWF (spec : TraceSpec Trace) (Good : Term Trace → Prop)
    (localWF : ∀ n, WellFounded (fun a b : {x : Term Trace // Good x ∧ x.stage ≤ n} =>
      compare spec a.val b.val = .lt)) :
    WellFounded (fun a b : {x // Good x} => compare spec a.val b.val = .lt) := by
  have lift : ∀ n (a : {x : Term Trace // Good x ∧ x.stage ≤ n}),
      Acc (fun a b : {x : Term Trace // Good x ∧ x.stage ≤ n} => compare spec a.val b.val = .lt) a →
      Acc (fun a b : {x // Good x} => compare spec a.val b.val = .lt) ⟨a.val,a.property.1⟩ := by
    intro n a ha
    induction ha with
    | intro a h ih =>
      constructor
      intro b hb
      have hstage := noLaterBelow spec hb
      have hbound : b.val.stage ≤ n := Nat.le_trans hstage a.property.2
      exact ih ⟨b.val,b.property,hbound⟩ hb
  constructor
  intro a
  exact lift a.val.stage ⟨a.val,a.property,Nat.le_refl _⟩
    ((localWF a.val.stage).apply ⟨a.val,a.property,Nat.le_refl _⟩)


def strictNat : List Nat → Bool
  | [] | [_] => true
  | a :: b :: xs => (natCmp a b == .lt) && strictNat (b :: xs)

theorem omegaSupportsInc (spec : TraceSpec Trace) (s : Nat) : ∀ ns,
    strictInc spec (omegaSupports s ns) = strictNat ns := by
  intro ns
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    cases ns with
    | nil => rfl
    | cons b ns =>
      change ((compare spec (Term.omega s a) (Term.omega s b) == .lt) &&
          strictInc spec (omegaSupports s (b::ns))) = ((natCmp a b == .lt) && strictNat (b::ns))
      rw [omegaCompare,ih]

theorem sourceImageLegal (spec : TraceSpec Trace) (g s : Nat) (t : Trace) (ns : List Nat) :
    legal spec g (Term.psi s t (omegaSupports s ns)) =
      (spec.legal g s t ns.length && strictNat ns) := by
  rw [psiLegalEquation,omegaSupportsInc]
  have h : (omegaSupports s ns).all (fun x => (x.stage≤s) && legal spec g x) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [omegaSupports,List.mem_map] at hx
    obtain ⟨i,hi,rfl⟩ := hx
    simp [Term.stage,omegaLegal]
  rw [h]
  simp [omegaSupports]

#check (Ψ[2]((3 : Nat); Ω[2;0], Ω[2;1]))
#print axioms stageLT
#print axioms noLaterBelow
#print axioms omegaCompare
#print axioms sourceImageCompare
#print axioms cmpFuelStable
#print axioms psiEquation
#print axioms legalFuelStable
#print axioms psiLegalEquation
#print axioms supportLegal
#print axioms legalGradeMono
#print axioms unionWF
#print axioms sourceImageLegal
end StagedBH
