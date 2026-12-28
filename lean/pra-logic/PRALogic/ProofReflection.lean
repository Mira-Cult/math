import PRALogic.ProofAutomation

/-! Finite propositional skeletons, with actual object-PRA deduction. -/
set_option autoImplicit false
namespace Aperture.PRA.Object.Automation

inductive Skeleton (n : Nat) where
  | atom (i : Fin n)
  | bot
  | imp (p q : Skeleton n)

namespace Skeleton
variable {n : Nat}

def form (atoms : Fin n → Fm) : Skeleton n → Fm
  | .atom i => atoms i
  | .bot => .bot
  | .imp p q => .imp (form atoms p) (form atoms q)

def eval (v : Fin n → Bool) : Skeleton n → Bool
  | .atom i => v i
  | .bot => false
  | .imp p q => !(eval v p) || eval v q

def neg (p : Skeleton n) := Skeleton.imp p .bot
def conj (p q : Skeleton n) := (Skeleton.imp p q.neg).neg

def signed (p : Fm) (b : Bool) : Fm := if b then p else p.neg

theorem more {A : Theory} {Γ : List Fm} {p r : Fm} (d : Derives A Γ p) :
    Derives A (r::Γ) p := .weaken (fun _ h => List.mem_cons_of_mem _ h) d

theorem byCases {A : Theory} {Γ : List Fm} {p q : Fm}
    (yes : Derives A (p::Γ) q) (no : Derives A (p.neg::Γ) q) :
    Derives A Γ q := by
  apply Derives.classical
  have nq : Derives A (q.neg::Γ) q.neg := .hyp (by simp)
  have np : Derives A (q.neg::Γ) p.neg := by
    apply Derives.impI
    exact .impE (more nq) (.weaken (fun a h => by
      rcases List.mem_cons.mp h with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) yes)
  exact .impE nq (.impE (more (.impI no)) np)

theorem signedProof (atoms : Fin n → Fm) (v : Fin n → Bool)
    (p : Skeleton n) (A : Theory) (Γ : List Fm)
    (h : ∀ i, signed (atoms i) (v i) ∈ Γ) :
    Derives A Γ (signed (p.form atoms) (p.eval v)) := by
  induction p with
  | atom i => exact .hyp (h i)
  | bot =>
    change Derives A Γ (.imp .bot .bot)
    exact .impI (.hyp (by simp))
  | imp p q hp hq =>
    cases ep : p.eval v <;> cases eq : q.eval v
    · simp [ep, eq, form, eval, signed] at hp hq ⊢
      exact .impI (.falseE (.impE (more hp) (.hyp (by simp))))
    · simp [ep, eq, form, eval, signed] at hp hq ⊢
      exact .impI (more hq)
    · simp [ep, eq, form, eval, signed] at hp hq ⊢
      exact .impI (.impE (more hq) (.impE (.hyp (by simp)) (more hp)))
    · simp [ep, eq, form, eval, signed] at hp hq ⊢
      exact .impI (more hq)

def vectors : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (vectors n).map (fun t i => Fin.cases false t i) ++
    (vectors n).map (fun t i => Fin.cases true t i)

theorem vectorsComplete {n : Nat} (v : Fin n → Bool) : v ∈ vectors n := by
  induction n with
  | zero =>
    have : v = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [vectors,this]
  | succ n ih =>
    let tail : Fin n → Bool := fun i => v i.succ
    have e : Fin.cases (v 0) tail = v := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    have ht := ih tail
    rw [vectors]
    cases h : v 0
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨tail,ht,by rw [← h,e]⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨tail,ht,by rw [← h,e]⟩

def check (p : Skeleton n) : Bool := (vectors n).all (fun v => p.eval v)

theorem allTrue (p : Skeleton n) (ok : p.check = true) (v : Fin n → Bool) :
    p.eval v = true := List.all_eq_true.mp ok v (vectorsComplete v)

def set (v : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else v j

theorem split (atoms : Fin n → Fm) (p : Skeleton n) (A : Theory)
    (ok : p.check = true) (remaining : List (Fin n))
    (Γ : List Fm) (v : Fin n → Bool)
    (h : ∀ i, i ∉ remaining → signed (atoms i) (v i) ∈ Γ) :
    Derives A Γ (p.form atoms) := by
  induction remaining generalizing Γ v with
  | nil =>
    have d := signedProof atoms v p A Γ (fun i => h i (by simp))
    rw [allTrue p ok v] at d
    exact d
  | cons i rest ih =>
    apply byCases (p := atoms i)
    · apply ih (Γ := atoms i :: Γ) (v := set v i true)
      intro j hj
      by_cases e : j = i
      · subst j; simp [set,signed]
      · have hh := h j (by simp [e,hj])
        exact List.mem_cons_of_mem _ (by simpa [set,e] using hh)
    · apply ih (Γ := (atoms i).neg :: Γ) (v := set v i false)
      intro j hj
      by_cases e : j = i
      · subst j; simp [set,signed]
      · have hh := h j (by simp [e,hj])
        exact List.mem_cons_of_mem _ (by simpa [set,e] using hh)

theorem derive (atoms : Fin n → Fm) (p : Skeleton n)
    (A : Theory) (Γ : List Fm) (ok : p.check = true) :
    Derives A Γ (p.form atoms) :=
  split atoms p A ok (List.ofFn id) Γ (fun _ => false)
    (fun i h => False.elim (h (List.mem_ofFn.mpr ⟨i,rfl⟩)))

/-- No residual sequent is needed once a finite boolean computation checks
the propositional skeleton. Atomic formulas may themselves be arbitrary. -/
def recipe (atoms : Fin n → Fm) (p : Skeleton n) (Γ : List Fm)
    (ok : p.check = true) : Recipe ⟨Γ,p.form atoms⟩ :=
  ⟨[],fun A _ => derive atoms p A Γ ok⟩

end Skeleton

/-- A finite theory roster is discharged in the same order as its source
formula list. The generator does not request a proof of its final target. -/
def rosterRecipe (rules : List Fm) {Γ : List Fm} {p : Fm}
    (d : Derives (fun a => a ∈ rules) Γ p) : Recipe ⟨Γ,p⟩ where
  obligations := rules.map fun a => ⟨[],a⟩
  assemble _ h := discharge (fun a ha => h ⟨[],a⟩ (List.mem_map.mpr ⟨a,ha,rfl⟩)) d

/-- The consistency-witness branch in the actual saturation algorithm:
the base and prospective induction step are obtained by classical
contradiction, and the alleged counterexample refutes the target.
Freshness and the three precise contextual sequents are generated. -/
def rejectInduction (Γ : List Fm) (p : Fm) (t : Tm) : Recipe ⟨Γ,.bot⟩ :=
  Recipe.combine
    (Recipe.inductionWith Γ p t
      ((Recipe.hole ⟨(p.plug .zero).neg::Γ,.bot⟩).map
        (fun _ d => Derives.classical d))
      ((Recipe.hole ⟨(p.plug (.succ (.var (Recipe.fresh Γ p)))).neg ::
          p.plug (.var (Recipe.fresh Γ p)) :: Γ,.bot⟩).map
        (fun _ d => Derives.classical d)))
    (Recipe.introWith (Recipe.hole ⟨p.plug t::Γ,.bot⟩))
    (fun _ d e => Derives.impE e d)

theorem rejectGoals (Γ : List Fm) (p : Fm) (t : Tm) :
    (rejectInduction Γ p t).obligations =
      [⟨(p.plug .zero).neg::Γ,.bot⟩,
       ⟨(p.plug (.succ (.var (Recipe.fresh Γ p)))).neg ::
          p.plug (.var (Recipe.fresh Γ p)) :: Γ,.bot⟩,
       ⟨p.plug t::Γ,.bot⟩] := rfl

end Aperture.PRA.Object.Automation
