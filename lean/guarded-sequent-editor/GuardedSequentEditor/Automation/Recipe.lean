import GuardedSequentEditor.Patch.CheckedEdit

set_option autoImplicit false
namespace GuardedSequentEditor.Automation
open Z3Source

/-- A high-level same-sequent proof recipe. The formula being padded or
used as an identity is read from the actual inferred sequent, not supplied
by the user. A literal leaf deliberately leaves an inference obligation. -/
inductive Recipe where
  | retain
  | identity
  | padLeft (child : Recipe)
  | padRight (child : Recipe)
  | literal (replacement : Pf)
  deriving Repr

def Recipe.literals : Recipe → List Pf
  | .retain | .identity => []
  | .padLeft r | .padRight r => r.literals
  | .literal p => [p]

def Recipe.compile (old : Pf) (q : Seq) : Recipe → Option Pf
  | .retain => some old
  | .identity =>
      match q.ant,q.suc with
      | [a],[b] => if a = b then some (.id a) else none
      | _,_ => none
  | .padLeft r => do
      let a ← q.ant.head?
      let p ← r.compile old q
      pure (.ctrL (.wkL a p))
  | .padRight r => do
      let a ← q.suc.head?
      let p ← r.compile old q
      pure (.ctrR (.wkR a p))
  | .literal p => some p

private theorem leftWf {c : Ctx} {p : Pf} {q : Seq} {a : Fm}
    (checked : infer c p = some q) (atHead : a ∈ q.ant) : a.wf c = true := by
  have w := OpenWf.checked checked
  simp only [Seq.wf,Bool.and_eq_true] at w
  exact List.all_eq_true.mp w.1 a atHead

private theorem rightWf {c : Ctx} {p : Pf} {q : Seq} {a : Fm}
    (checked : infer c p = some q) (atHead : a ∈ q.suc) : a.wf c = true := by
  have w := OpenWf.checked checked
  simp only [Seq.wf,Bool.and_eq_true] at w
  exact List.all_eq_true.mp w.2 a atHead

/-- Compile the recipe into original Stock proof data. The only assumptions
beyond the already checked old premise and computed shape are literal
leaf obligations. All introduced wf, weakening and contraction checks
are derived from the exact given premise. -/
theorem Recipe.sound {r : Recipe} {c : Ctx} {old out : Pf} {q : Seq}
    (oldOK : infer c old = some q)
    (made : r.compile old q = some out)
    (goals : ∀ p ∈ r.literals, infer c p = some q) :
    infer c out = some q := by
  induction r generalizing out with
  | retain =>
    cases Option.some.inj made
    exact oldOK
  | literal p =>
    cases Option.some.inj made
    exact goals _ (by simp [Recipe.literals])
  | identity =>
    rcases q with ⟨g,d⟩
    cases g with
    | nil => contradiction
    | cons a g =>
      cases g with
      | cons => contradiction
      | nil =>
        cases d with
        | nil => contradiction
        | cons b d =>
          cases d with
          | cons => contradiction
          | nil =>
            simp only [Recipe.compile] at made
            split at made
            · rename_i eq
              subst b
              cases Option.some.inj made
              have wf := leftWf oldOK (a:=a) (by simp)
              simp [infer,wf]
            · contradiction
  | padLeft r ih =>
    rcases q with ⟨g,d⟩
    cases g with
    | nil => contradiction
    | cons a g =>
      have wf := leftWf oldOK (a:=a) (by simp)
      cases h : r.compile old ⟨a::g,d⟩ with
      | none => simp [Recipe.compile,h] at made
      | some p =>
        have pOK := ih h goals
        have eq : Pf.ctrL (Pf.wkL a p) = out := by
          simpa [Recipe.compile,h] using made
        subst out
        simp [infer,wf,pOK]
  | padRight r ih =>
    rcases q with ⟨g,d⟩
    cases d with
    | nil => contradiction
    | cons a d =>
      have wf := rightWf oldOK (a:=a) (by simp)
      cases h : r.compile old ⟨g,a::d⟩ with
      | none => simp [Recipe.compile,h] at made
      | some p =>
        have pOK := ih h goals
        have eq : Pf.ctrR (Pf.wkR a p) = out := by
          simpa [Recipe.compile,h] using made
        subst out
        simp [infer,wf,pOK]

#print axioms Recipe.sound
end GuardedSequentEditor.Automation
