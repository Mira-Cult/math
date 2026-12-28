import GradedClocks.Internal.ApertureTierOriginal

/-! The two source translations only insert closed types and continuation
arrows. They commute with hereditary specialization, even at an active
head with an argument under its own binder. -/
namespace Aperture.Tier.Native
open Scan (instAll instArr instApp plugAt)

def C (a : Ty) := Ty.arr (.arr a .ground) .ground
def I := Ty.arr N N
def Next := Ty.arr N I
def M (a : Ty) := Ty.arr N (.arr (.arr a Next) I)

inductive Pass where
  | cps
  | reader

def encode (p : Pass) : Ty → Ty
  | .ground => match p with | .cps => .ground | .reader => N
  | .var i => .var i
  | .arr u v => .arr (encode p u) (match p with
    | .cps => C (encode p v)
    | .reader => M (encode p v))
  | .all j u => .all j (encode p u)
  | .app k f u => .app k f (encode p u)

@[simp] theorem renamedN (r : Rename) : rename r N = N := rfl

@[simp] theorem instN (j c : Nat) (a : Ty) : inst j c a N = N := by
  cases j <;> rfl

theorem instGround (j c : Nat) (a : Ty) : inst j c a .ground = .ground := by
  cases j <;> rfl

theorem encodeRename (p : Pass) (r : Rename) (t : Ty) :
    encode p (rename r t) = rename r (encode p t) := by
  induction t generalizing r with
  | arr a b f g =>
    cases p <;> simp only [encode,rename,f,g,C,M,Next,I,renamedN]
  | ground => cases p <;> rfl
  | var => rfl
  | all k u i | app k _ u i => simp only [encode,rename,i]

theorem encodeOperand (p : Pass) (j k : Nat) (a : Ty) :
    encode p (operand j k a) = operand j k (encode p a) := encodeRename _ _ _

theorem encodeArg (p : Pass) (j k : Nat) (a : Ty) :
    encode p (argOperand j a k) = argOperand j (encode p a) k := by
  cases k with
  | zero => rfl
  | succ k => exact encodeOperand p j k a

theorem oneGrade (p : Pass) (j : Nat)
    (lo : ∀ a u, encode p (plugAt j a u) = plugAt j (encode p a) (encode p u))
    (c : Nat) (a u : Ty) :
    encode p (inst j c a u) = inst j c (encode p a) (encode p u) := by
  induction u generalizing a c with
  | ground => cases p <;> simp only [encode,instGround,instN]
  | var i =>
    cases j with
    | zero => by_cases e : c = i <;> simp [inst,splice,encode,e]
    | succ j => rfl
  | arr u v l r =>
    cases p <;> simp only [instArr,encode,C,M,Next,I,instN,instGround,l,r]
  | all k u i =>
    simp only [instAll,encode,i,encodeOperand]
  | app k f u i =>
    rw [instApp,encode,instApp]
    dsimp only
    split <;> simp only [lo,encode,i,encodeArg]

theorem encodeInst (p : Pass) (j c : Nat) (a u : Ty) :
    encode p (inst j c a u) = inst j c (encode p a) (encode p u) := by
  induction j generalizing c a u with
  | zero => exact oneGrade p 0 (fun _ _ => rfl) c a u
  | succ j i => exact oneGrade p (j+1) (fun b v => i 0 v b) c a u

end Aperture.Tier.Native

namespace Aperture.Tier.Native
open Aperture.Pure (S T ValueForm Scoped liftRen ren sub up plug renComp subId subRen extend
  callK applyK argK renArg plugArg renUp renVar subCall plugCall subApply plugApply bodyEnv twice
  imageOf liftNum compile compileValue seed)

abbrev V := encode .cps

/-- A specialization may be of any grade up to g. Generalization has
the same value restriction as in the original CBV rules. -/
inductive CBV (g : Nat) : List Ty → S → Ty → Type where
  | var {Γ : List Ty} {i a} : Γ[i]? = some a → CBV g Γ (.var i) a
  | lam {Γ b a u} : CBV g (a::Γ) b u → CBV g Γ (.lam b) (.arr a u)
  | app {Γ f x a b} : CBV g Γ f (.arr a b) → CBV g Γ x a → CBV g Γ (.app f x) b
  | draw {Γ} : CBV g Γ .draw N
  | gen {Γ : List Ty} {j m a} : ValueForm m → CBV g (Γ.map (rename (bump j))) m a →
      CBV g Γ m (.all j a)
  | spec {Γ m j a} (x : Ty) : j ≤ g → CBV g Γ m (.all j a) → CBV g Γ m (inst j 0 x a)

variable {Γ Δ Θ : List Ty} {ρ : Pure.Env} {r s : Nat → Nat} {a b : Ty} {m : S} {k t : T} {g j : Nat}

theorem CBV.scope (d : CBV g Γ m a) : Scoped Γ.length m := by
  induction d with
  | var e => exact (List.getElem?_eq_some_iff.mp e).choose
  | lam _ ih | spec _ _ _ ih => exact ih
  | app _ _ ih l => exact ⟨ih,l⟩
  | draw => trivial
  | gen _ _ ih => simpa using ih

/-- The compiled proof carries its specialization bound throughout
construction. No run is used to derive a grade. -/
structure Paid (g : Nat) (Γ : List Ty) (t : T) (a : Ty) where
  proof : Deriv Γ t a
  grade : Factor.used proof ≤ g

namespace Paid

def var {i} (h : Γ[i]? = some a) : Paid g Γ (.var i) a := ⟨.var h,Nat.zero_le _⟩
def z : Paid g Γ .z .ground := ⟨.z,Nat.zero_le _⟩
def lam (x : Paid g (a::Γ) t b) : Paid g Γ (.lam t) (.arr a b) := ⟨.lam x.proof,x.grade⟩
def app {u} (f : Paid g Γ t (.arr a b)) (x : Paid g Γ u a) : Paid g Γ (.app t u) b :=
  ⟨.app f.proof x.proof,Nat.max_le.mpr ⟨f.grade,x.grade⟩⟩
def q (x : Paid g Γ t (.arr N .ground)) : Paid g Γ (.q t) .ground := ⟨.q x.proof,x.grade⟩
def gen (x : Paid g (Γ.map (rename (bump j))) t a) : Paid g Γ t (.all j a) :=
  ⟨.gen x.proof,x.grade⟩
def spec (x : Ty) (jg : j ≤ g) (d : Paid g Γ t (.all j a)) : Paid g Γ t (inst j 0 x a) :=
  ⟨.spec x d.proof,Nat.max_le.mpr ⟨jg,d.grade⟩⟩

end Paid

def Ren (Γ Δ : List Ty) (r : Nat → Nat) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → Δ[r i]? = some a

theorem Ren.lift (h : Ren Γ Δ r) : Ren (a::Γ) (a::Δ) (liftRen r) := by
  intro i b e
  cases i with
  | zero => exact e
  | succ j => exact h (i := j) e

theorem Ren.map (h : Ren Γ Δ r) (f : Ty → Ty) : Ren (Γ.map f) (Δ.map f) r := by
  intro i a e
  rw [List.getElem?_map] at e ⊢
  cases e' : Γ[i]? with
  | none => simp [e'] at e
  | some b => rw [h e']; rw [e'] at e; exact e

def move {Γ Δ r t a} (d : Deriv Γ t a) (h : Ren Γ Δ r) : Deriv Δ (ren r t) a := by
  match d with
  | .var e => exact .var (h e)
  | .lam u => exact .lam (move u h.lift)
  | .app f x => exact .app (move f h) (move x h)
  | .z => exact .z
  | .q u => exact .q (move u h)
  | .gen u => exact .gen (move u (h.map _))
  | .spec x u => exact .spec x (move u h)

theorem moved (d : Deriv Γ t a) (h : Ren Γ Δ r) :
    Factor.used (move d h) = Factor.used d := by
  induction d generalizing r Δ <;> simp_all [move,Factor.used]
  case gen u ih => exact ih (h.map _)

def Paid.rename (d : Paid g Γ t a) (h : Ren Γ Δ r) : Paid g Δ (ren r t) a :=
  ⟨move d.proof h,by rw [moved]; exact d.grade⟩

-- A continuation must accept a typed value in every renamed context.
def Accept (g : Nat) (Γ : List Ty) (a : Ty) (k : T) :=
  ∀ {Δ} {r : Nat → Nat}, Ren Γ Δ r → ∀ {t}, Paid g Δ t a →
    Paid g Δ (plug (ren (liftRen r) k) t) .ground

def Accept.rename (d : Accept g Γ a k) (h : Ren Γ Δ r) :
    Accept g Δ a (ren (liftRen r) k) := by
  intro Θ s hs v hv
  have e : liftRen s ∘ liftRen r = liftRen (s ∘ r) := by funext i; cases i <;> rfl
  rw [renComp,e]
  exact d (r := s ∘ r) (fun g => hs (h g)) hv

def Accept.run (d : Accept g Γ a k) (v : Paid g Γ t a) : Paid g Γ (plug k t) .ground := by
  have e : T.var ∘ liftRen id = T.var := by funext i; cases i <;> rfl
  have g := d (r := id) (fun h => h) v
  rw [renVar,e,subId] at g
  exact g

def Accept.body (d : Accept g Γ a k) : Paid g (a::Γ) k .ground := by
  have g := d (Δ := a::Γ) (r := Nat.succ) (fun h => h) (.var (i := 0) rfl)
  have e : extend (T.var 0) T.var ∘ liftRen Nat.succ = T.var := by funext i; cases i <;> rfl
  rw [plug,subRen,e,subId] at g
  exact g

def acceptCall (d : Paid g Γ t (.arr a .ground)) : Accept g Γ a (callK t) := by
  intro Δ r h v hv
  rw [renUp,subCall,plugCall,← renVar]
  exact .app (d.rename h) hv

def acceptApply (f : Paid g Γ t (.arr a (C b))) (d : Accept g Γ b k) : Accept g Γ a (applyK t k) := by
  intro Δ r h v hv
  rw [renUp,subApply,plugApply,← renVar,← renUp]
  exact .app (.app (f.rename h) hv) (.lam (Accept.body (d.rename h)))

def typedNum (Γ : List Ty) : Paid g (N::Γ) (liftNum (.var 0)) (V N) := by
  let x := Ty.var 0
  let k := Ty.arr x .ground
  let b := Ty.arr (.arr x x) (.arr x x)
  apply Paid.gen
  apply Paid.lam
  apply Paid.lam
  refine Paid.app (.var (i := 0) rfl) ?_
  apply Paid.lam
  apply Paid.lam
  refine Paid.app (a := x) (Paid.app (a := k) (Paid.app (a := .arr k k)
    (Paid.spec (a := b) (j := 0) k (Nat.zero_le _) (.var (i := 4) rfl)) ?_) ?_) (.var (i := 1) rfl)
  · exact .lam (.lam (.app (.app (a := x) (.var (i := 5) rfl)
      (.var (i := 0) rfl)) (.var (i := 1) rfl)))
  · exact .lam (.app (a := x) (.var (i := 1) rfl) (.var (i := 0) rfl))

structure Slot (Δ : List Ty) (t : T) (a : Ty) where
  index : Nat
  term : t = .var index
  lookup : Δ[index]? = some a

def Maps (Γ Δ : List Ty) (ρ : Pure.Env) :=
  ∀ {i : Nat} {a}, Γ[i]? = some a → Slot Δ (ρ i) (V a)

def Maps.rename (d : Maps Γ Δ ρ) {Θ} (h : Ren Δ Θ r) : Maps Γ Θ (ren r ∘ ρ) := by
  intro i a e
  let j := d e
  exact ⟨r j.index, congrArg (ren r) j.term,h j.lookup⟩

def Maps.body (d : Maps Γ Δ ρ) :
    Maps (a::Γ) (.arr (V b) .ground::V a::Δ) (bodyEnv ρ) := by
  intro i u e
  cases i with
  | zero =>
    have eq : a = u := Option.some.inj e
    subst u
    exact ⟨1,rfl,rfl⟩
  | succ i =>
    let j := d (i := i) e
    exact ⟨j.index+2, congrArg twice j.term,j.lookup⟩

def Maps.bumped (d : Maps Γ Δ ρ) (j : Nat) :
    Maps (Γ.map (Tier.rename (bump j))) (Δ.map (Tier.rename (bump j))) ρ := by
  intro i u e
  rw [List.getElem?_map] at e
  cases g : Γ[i]? with
  | none => simp [g] at e
  | some a =>
    rw [g] at e
    have eq : Tier.rename (bump j) a = u := Option.some.inj e
    subst u
    let j := d g
    exact ⟨j.index,j.term, by rw [List.getElem?_map,j.lookup]; simp [V,encodeRename]⟩

structure Typed (g : Nat) (Γ : List Ty) (m : S) (a : Ty) where
  code : ∀ {Δ ρ k}, Maps Γ Δ ρ → Accept g Δ (V a) k → Paid g Δ (compile m ρ k) .ground
  value : ∀ {Δ ρ}, Maps Γ Δ ρ → ValueForm m → Paid g Δ (imageOf ρ m) (V a)

def fromValue (v : ValueForm m)
    (d : ∀ {Δ ρ}, Maps Γ Δ ρ → Paid g Δ (imageOf ρ m) (V a)) : Typed g Γ m a :=
  ⟨fun h k => by rw [compileValue v]; exact Accept.run k (d h),fun h _ => d h⟩

def atInstance (x : Ty) (jg : j ≤ g) (d : Paid g Δ t (V (.all j a))) :
    Paid g Δ t (V (inst j 0 x a)) := by
  unfold V
  rw [encodeInst]
  exact .spec _ jg d

def CBV.typed {g Γ m a} (d : CBV g Γ m a) : Typed g Γ m a := by
  match d with
  | .var e =>
    refine fromValue (by trivial) ?_
    intro Δ ρ h
    let j := h e
    rw [imageOf,j.term]
    exact .var j.lookup
  | .lam u =>
    refine fromValue (by trivial) ?_
    intro Δ ρ h
    exact .lam (.lam (u.typed.code (Maps.body h) (acceptCall (.var (i := 0) rfl))))
  | .app f x =>
    refine ⟨?_, fun _ v => False.elim v⟩
    intro Δ ρ k h cont
    apply f.typed.code (k := argK _ ρ k) h
    intro Θ r hr v hv
    rw [renArg,plugArg]
    exact x.typed.code (Maps.rename h hr) (acceptApply hv (Accept.rename cont hr))
  | .draw =>
    refine ⟨?_, fun _ v => False.elim v⟩
    intro Δ ρ k _ cont
    exact .q (.lam (Accept.run (Accept.rename cont (r := Nat.succ) (fun e => e)) (typedNum Δ)))
  | .gen v u =>
    apply fromValue v
    intro Δ ρ h
    exact .gen (u.typed.value (Maps.bumped h _) v)
  | .spec x jg u =>
    refine ⟨?_, fun h v => atInstance x jg (u.typed.value h v)⟩
    intro Δ ρ k h cont
    apply u.typed.code h
    intro Θ r hr v hv
    exact cont hr (atInstance x jg hv)

def typedSeed (d : CBV g [] m a) : Paid g [] (seed m) .ground := by
  apply d.typed.code
  · intro i b e; simp at e
  · intro Δ r h v hv; exact .z

end Aperture.Tier.Native
