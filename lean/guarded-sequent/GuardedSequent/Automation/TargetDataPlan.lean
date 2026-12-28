import ArithmeticCalculus.Embedding

/-! One actual target data/evaluation declaration plan. The caller
specifies its own result carrier and bottom, and the exact three
operations where the old models differ. The remaining definitions
and scope-admissibility proofs are shared authored syntax. No
comparison or coercion between the two semantic carriers. -/
set_option hygiene false in
macro "declare_target_data " ns:ident fact:ident bot:ident
    " guardedFreshOp " freshCase:term:max " guardedEqualOp " equalCase:term:max
    " guardedQuantifyOp " allCase:term:max : command => `(
namespace $ns
open RichGentzen.Internal (Ren paint paint_id paint_congr Typed repaint closed close_agree paint_sub opened)

def D (k : Nat) : Nat → Type
  | 0 => E
  | i+1 => E × (D k i → $fact k)

variable {k i j : Nat}
def name : (i : Nat) → D k i → E
  | 0, v => v
  | _+1, v => v.1

def OKD (k : Nat) : (i : Nat) → D k i → Prop
  | 0, v => OK k [] v (.obj 0)
  | i+1, v => OK k [] v.1 (.obj (i+1)) ∧
      ∀ u : D k i, OKD k i u → Bracket (.ap v.1 (name i u)) (v.2 u)

theorem OKD.tag {v : D k i} (h : OKD k i v) : OK k [] (name i v) (.obj i) := by
  cases i with
  | zero => exact h
  | succ _ => exact h.1

abbrev Allowed (k i : Nat) := {u : D k i // OKD k i u}
abbrev Env (k : Nat) := (i : Nat) → Nat → D k i
abbrev Pack (k : Nat) := Σ i, D k i
abbrev Stack (k : Nat) := Nat → Pack k

def free (k : Nat) : Env k
  | 0, j => .p 0 j
  | i+1, j => (.p (i+1) j,fun u => $freshCase)

def read (i : Nat) (v : Pack k) : D k i :=
  if e : v.1 = i then e ▸ v.2 else free k i 0

theorem read_pack (u : D k i) : read i (k:=k) ⟨i,u⟩ = u := by simp [read]

def visible (ρ : Env k) : Ren := fun s n => name s (ρ s n)
def tags (σ : Stack k) : Nat → E := fun j => name (σ j).1 (σ j).2

def push (v : Pack k) (σ : Stack k) : Stack k
  | 0 => v
  | j+1 => σ j

def padded (k : Nat) : Stack k := fun _ => ⟨0,.zero⟩
def Ready (ρ : Env k) := ∀ i j, i < k → OKD k i (ρ i j)
def Fits (Γ : List Nat) (σ : Stack k) :=
  ∀ j i, Γ[j]? = some i → ∃ v, σ j = ⟨i,v⟩ ∧ OKD k i v

theorem freeOK (k : Nat) : Ready (free k) := by
  intro s j b
  cases s with
  | zero => exact OK.p b
  | succ i => exact ⟨.p b,fun _ _ => Bracket.ap _ _ _⟩

theorem visible_free (k : Nat) : visible (free k) = E.p := by
  funext i j; cases i <;> rfl

variable {Γ : List Nat} {ρ : Env k} {σ : Stack k}

theorem Ready.typed (g : Ready ρ) : Typed k (visible ρ) := fun s j h => (g s j h).tag
theorem Fits.typed (e : Fits Γ σ) : ∀ j i, Γ[j]? = some i → OK k [] (tags σ j) (.obj i) := by
  intro j i d
  obtain ⟨v,p,h⟩ := e j i d
  rw [tags,p]; exact h.tag

theorem Fits.more (e : Fits Γ σ) {u : D k i} (g : OKD k i u) :
    Fits (i::Γ) (push ⟨i,u⟩ σ) := by
  rintro (_|j) t h
  · simp at h; subst t; exact ⟨u,rfl,g⟩
  · exact e j t h

/-- Slots used at an opening are all ground. For the inertness law
we use an everywhere-ground tail; this is stable under every real push. -/
def Inert (σ : Stack k) := ∀ j t d, E.plug t d (tags σ j) = tags σ j
theorem Inert.more (e : Inert σ) {u : D k i} (g : OKD k i u) :
    Inert (push ⟨i,u⟩ σ) := by
  rintro (_|j) t d
  · exact g.tag.plug_inert t d (Nat.zero_le _)
  · exact e j t d

abbrev Out (k : Nat) := Pack k × $fact k
def data (v : Pack k) : Out k := (v,$bot k)
def prop (P : $fact k) : Out k := (⟨0,.zero⟩,P)
def act (w v : Pack k) : $fact k := (read (v.1+1) w).2 v.2

def eval (ρ : Env k) (σ : Stack k) : E → Out k
  | .slot j => data (σ j)
  | .p s j => data ⟨s,ρ s j⟩
  | .zero => data ⟨0,.zero⟩
  | .succ x => data ⟨0,.succ (read 0 (eval ρ σ x).1)⟩
  | .add x y => data ⟨0,.add (read 0 (eval ρ σ x).1) (read 0 (eval ρ σ y).1)⟩
  | .mul x y => data ⟨0,.mul (read 0 (eval ρ σ x).1) (read 0 (eval ρ σ y).1)⟩
  | .abs s x => data ⟨s+1,(.abs s (E.close (tags σ) 1 (paint (visible ρ) x)),
      fun u => (eval ρ (push ⟨s,u⟩ σ) x).2)⟩
  | .bot => prop ($bot k)
  | .eq x y => prop ($equalCase)
  | .ap x y => prop (act (eval ρ σ x).1 (eval ρ σ y).1)
  | .neg x => prop (eval ρ σ x).2.dual
  | .conj x y => prop ((eval ρ σ x).2.conj (eval ρ σ y).2)
  | .all s x => prop ($allCase)

def stamp (ρ : Env k) (σ : Stack k) (t : E) := E.close (tags σ) 0 (paint (visible ρ) t)

def Evidence (ρ : Env k) (σ : Stack k) (t : E) : Kind → Prop
  | .fm => Bracket (stamp ρ σ t) (eval ρ σ t).2
  | .obj s => ∃ v, (eval ρ σ t).1 = ⟨s,v⟩ ∧ OKD k s v ∧ stamp ρ σ t = name s v

end $ns
)
