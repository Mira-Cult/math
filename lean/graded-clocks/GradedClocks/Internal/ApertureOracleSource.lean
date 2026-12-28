import GradedClocks.Internal.ApertureOracleTotal

namespace Aperture.Pure.Oracle

theorem numericResult {t} (h : ∀ x, Has x t → numbers x) : ∃ q, t = result q := by
  induction t with
  | leaf x =>
    obtain ⟨i,rfl⟩ := h x .here
    exact ⟨.answer i,rfl⟩
  | read i k ih =>
    have ex := fun j => ih j (fun x hx => h x (.next hx))
    exact ⟨.read i (fun j => Classical.choose (ex j)),
      congrArg (Dialogue.read i) (funext fun j => Classical.choose_spec (ex j))⟩

theorem oracleOK (α β) : Matches α β [.arr .ground .ground] initial := by
  intro i a e
  cases i with
  | succ i => simp at e
  | zero =>
    have eq : Syntax.Proper.arr .ground .ground = a := Option.some.inj e
    subst a
    intro x hx
    obtain ⟨i,rfl⟩ := hx
    refine ⟨_,Eval.read,?_⟩
    intro v hv
    cases hv with
    | @next _ _ n g => cases g; exact ⟨n,rfl⟩

structure Source where
  term : E
  typed : Check [.arr .ground .ground] term .ground

theorem Source.terminates (w : Source) :
    ∃ q, Eval (.run w.term initial) (result q) := by
  obtain ⟨t,h,g⟩ := w.typed.total (oracleOK (fun _ => numbers) (fun _ p => p))
  obtain ⟨q,rfl⟩ := numericResult g
  exact ⟨q,h⟩

-- Only proofs and observation statements inspect this tree.
noncomputable def Source.tree (w : Source) := Classical.choose w.terminates

theorem Source.evaluates (w : Source) : Eval (.run w.term initial) (result w.tree) :=
  Classical.choose_spec w.terminates

theorem joinEq (t : Dialogue) {f g} (h : ∀ x, Has x t → f x = g x) :
    join t f = join t g := by
  induction t with
  | leaf x => exact h x .here
  | read i k ih =>
    exact congrArg (Dialogue.read i) (funext fun j => ih j (fun x hx => h x (.next hx)))

theorem joinEqOf {t u f g} (e : t = u) (h : ∀ x, Has x t → Has x u → f x = g x) :
    join t f = join u g := by
  subst u
  exact joinEq t (fun x hx => h x hx hx)

theorem Eval.unique {j t} (d : Eval j t) : ∀ {u}, Eval j u → t = u := by
  induction d <;> intro u h <;> cases h
  all_goals first | rfl | solve_by_elim | (apply joinEqOf <;> first | grind | intros; solve_by_elim) | grind

theorem resultInjective {p q} (h : result p = result q) : p = q := by
  induction p generalizing q with
  | answer i => cases q <;> simp_all [result]
  | read i f ih =>
    cases q with
    | answer => contradiction
    | read j g =>
      obtain ⟨rfl,e⟩ := Dialogue.read.inj h
      exact congrArg (Addressed.Query.read i) (funext fun n => ih n (congrFun e n))

theorem Source.unique (w : Source) {q} (d : Eval (.run w.term initial) (result q)) :
    w.tree = q := resultInjective (w.evaluates.unique d)

end Aperture.Pure.Oracle
