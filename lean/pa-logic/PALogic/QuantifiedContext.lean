import PALogic.DerivationBuilders

/-! Contextual proof builders for the existing first-order PA Hilbert
calculus. Contexts are nested implications in the original calculus,
not a new derivability relation. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Context
open Spec.PA PAControls

def close : List Form → Form → Form
  | [], p => p
  | f::Γ,p => .imp f (close Γ p)

def D (Γ : List Form) (p : Form) : Prop := Derives (close Γ p)

theorem mapImp (Γ : List Form) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (close Γ p) (close Γ q)) := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih =>
    exact Derives.mp (Derives.k2 a (close Γ p) (close Γ q))
      (Derives.mp (Derives.k1 _ a) ih)

theorem dist (Γ : List Form) (p q : Form) :
    Derives (.imp (close Γ (.imp p q)) (.imp (close Γ p) (close Γ q))) := by
  induction Γ with
  | nil => exact imp_id _
  | cons a Γ ih =>
    exact imp_syl (mapImp [a] ih) (Derives.k2 a (close Γ p) (close Γ q))

theorem mp {Γ : List Form} {p q : Form} (h : D Γ (.imp p q)) (hp : D Γ p) :
    D Γ q := Derives.mp (Derives.mp (dist Γ p q) h) hp

theorem lift (Γ : List Form) {p : Form} (h : Derives p) : D Γ p := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih => exact Derives.mp (Derives.k1 _ a) ih

theorem introConst (Γ : List Form) (p : Form) : Derives (.imp p (close Γ p)) := by
  induction Γ with
  | nil => exact imp_id _
  | cons a Γ ih => exact imp_syl ih (Derives.k1 _ a)

theorem hyp {Γ : List Form} {p : Form} (h : p∈Γ) : D Γ p := by
  induction Γ with
  | nil => simp at h
  | cons a Γ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact introConst Γ p
    · exact Derives.mp (Derives.k1 _ a) (ih h)

theorem applyClose {Γ Δ : List Form} {p : Form}
    (d : D Δ (close Γ p)) (h : ∀ a∈Γ, D Δ a) : D Δ p := by
  induction Γ with
  | nil => exact d
  | cons a Γ ih =>
    exact ih (mp d (h a (by simp))) (fun b hb => h b (by simp [hb]))

theorem weaken {Γ Δ : List Form} {p : Form} (d : D Γ p)
    (sub : ∀ a∈Γ, a∈Δ) : D Δ p :=
  applyClose (lift Δ d) (fun a ha => hyp (sub a ha))

theorem close_append (Γ Δ : List Form) (p : Form) :
    close (Γ++Δ) p = close Γ (close Δ p) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp [close,ih]

theorem introImp {Γ : List Form} {p q : Form} (h : D (Γ++[p]) q) :
    D Γ (.imp p q) := by
  simpa only [D,close_append,close] using h

theorem elimAll {Γ : List Form} {x : Nat} {p : Form}
    (d : D Γ (.all x p)) (t : Term) (safe : SafeSubst x t p) :
    D Γ (p.subst x t) :=
  mp (lift Γ (Derives.allElim x t p safe)) d

theorem elimAllSelf {Γ : List Form} {x : Nat} {p : Form}
    (d : D Γ (.all x p)) : D Γ p := by
  simpa only [form_subst_var_self] using elimAll d (.var x) (safeSubst_var_self x p)

theorem allMove (Γ : List Form) (x : Nat) (p : Form)
    (fresh : ∀ a∈Γ, x∉a.freeVars) :
    Derives (.imp (.all x (close Γ p)) (close Γ (.all x p))) := by
  induction Γ with
  | nil => exact imp_id _
  | cons a Γ ih =>
    have A : D [.all x (close (a::Γ) p),a] (.all x (close Γ p)) :=
      mp (mp (lift _ (Derives.allDist x a (close Γ p))) (hyp (by simp [close])))
        (mp (lift _ (Derives.allVacuous x a (fresh a (by simp)))) (hyp (by simp [close])))
    have B : D [.all x (close (a::Γ) p),a] (close Γ (.all x p)) :=
      mp (lift _ (ih (fun b hb => fresh b (by simp [hb])))) A
    exact B

theorem gen {Γ : List Form} {x : Nat} {p : Form} (d : D Γ p)
    (fresh : ∀ a∈Γ, x∉a.freeVars) : D Γ (.all x p) :=
  Derives.mp (allMove Γ x p fresh) (Derives.gen x d)

theorem syl {Γ : List Form} {p q r : Form}
    (d : D Γ (.imp p q)) (e : D Γ (.imp q r)) : D Γ (.imp p r) := by
  apply introImp
  exact mp (weaken e (fun a ha => List.mem_append_left _ ha))
    (mp (weaken d (fun a ha => List.mem_append_left _ ha)) (hyp (by simp)))

theorem contra {Γ : List Form} {p q : Form} (d : D Γ (.imp p q)) :
    D Γ (.imp (.neg q) (.neg p)) :=
  mp (lift Γ (Derives.k3 (.neg q) (.neg p)))
    (syl (lift Γ (dne p)) (syl d (lift Γ (dni q))))

theorem conflict {Γ : List Form} {p : Form} (d : D Γ p) (e : D Γ (.neg p)) :
    D Γ Form.bot := mp (mp (lift Γ (ex_falso p Form.bot)) e) d

theorem negIntro {Γ : List Form} {p : Form} (h : D (Γ++[p]) Form.bot) :
    D Γ (.neg p) :=
  mp (contra (introImp h)) (lift Γ (Derives.mp (dni Form.top) (Derives.eqRefl .zero)))

theorem clearDouble {Γ : List Form} {p : Form} (h : D Γ (.neg (.neg p))) :
    D Γ p := mp (lift Γ (dne p)) h

theorem andL {Γ : List Form} {p q : Form} (d : D Γ (.and p q)) : D Γ p :=
  mp (lift Γ (and_left p q)) d

theorem andR {Γ : List Form} {p q : Form} (d : D Γ (.and p q)) : D Γ q :=
  mp (lift Γ (and_right p q)) d

#print axioms mp
#print axioms gen
#print axioms negIntro
end PALogic.Context
