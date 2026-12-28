import GradedClocks.Internal.AperturePositiveRec

/-! The opposite CPS graph implication. Extract an equation *under*
a continuation, never by deciding an arbitrary realizability predicate. -/
namespace Aperture.Bridge.Reflect
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt exT andT bundleT packedT imageTy baseT stepT stT gdT PRel Real
  Atom J Both Ex Bundle Packed St Gd image)
variable {n m : Nat} {g : Stream} {R P Q : PRel} {ρ : Pure.Oracle.Env}
  {u v : E} {Γ : List Proper} {a b : Proper} {i : Nat} {p q r : Prop}

def D (p : Prop) : PRel := fun v => v = .num 0 ∧ p

abbrev Typed (u : E) (a : Proper) := ∀ Γ, Check Γ u (fn a (jt N))
abbrev Valid (g : Stream) (R : PRel) (u : E) (P : PRel) (p : Prop) :=
  ∀ ρ, Comp g (Arr g P (J g R (D p))) (.run u ρ)

structure Decoder (t : PR n) where
  term : E
  typed : Typed term (imageTy t)
  sound : ∀ g R xs y, Valid g R term (image g R t xs y) (y = t.eval xs)

def pass (i : Nat) : E := .bind .zero (.call (i+1) 0)
def passTyped (h : Γ[i]? = some (fn N N)) : Check Γ (pass i) N :=
  .bind .zero (.call (a := N) h rfl)
theorem passSound (h : Arr g (D p) R (ρ i)) (e : p) :
    Comp g R (.run (pass i) ρ) := by
  obtain ⟨y,hy,ok⟩ := h _ ⟨rfl,e⟩
  exact ⟨y,.bind .zero (.call hy),ok⟩

-- Bind the continuation *first*, so its body sees just one new slot.
def demand (u : E) (i : Nat) (cont : E) : E :=
  .bind (.lam cont) (.bind u (.bind (.call 0 (i+2)) (.call 0 2)))
def demandTyped (tu : Typed u a) (h : Γ[i]? = some a) (tb : Check (N::Γ) v N) :
    Check Γ (demand u i v) N :=
  .bind (.lam tb) (.bind (tu _) (.bind (a := jt N)
    (.call (a := a) rfl h) (.call (a := fn N N) rfl rfl)))
theorem demandSound (hu : Valid g R u P p) (h : P (ρ i))
    (next : p → Comp g R (.run v (extend (.num 0) ρ))) :
    Comp g R (.run (demand u i v) ρ) := by
  obtain ⟨f,hf,fx⟩ := hu (extend (.clos v ρ) ρ)
  obtain ⟨t,ht,tx⟩ := fx _ h
  have k : Arr g (D p) R (.clos v ρ) := by
    rintro d ⟨rfl,e⟩
    obtain ⟨y,hy,ok⟩ := next e
    exact ⟨y,.beta hy,ok⟩
  obtain ⟨y,hy,ok⟩ := tx _ k
  exact ⟨y,.bind .lam (.bind hf (.bind (.call ht) (.call hy))),ok⟩

def openBoth (i : Nat) (cont : E) : E :=
  .bind (.lam (.lam cont)) (.call (i+1) 0)
def openTyped (h : Γ[i]? = some (andT a b)) (tu : Check (b::a::Γ) u N) :
    Check Γ (openBoth i u) N :=
  .bind (.lam (.lam tu)) (.call (a := fn a (fn b N)) h rfl)
theorem openSound (h : Both g R P Q (ρ i))
    (next : ∀ x y, P x → Q y → Comp g R (.run u (extend y (extend x ρ)))) :
    Comp g R (.run (openBoth i u) ρ) := by
  have pair : Arr g P (Arr g Q R) (.clos (.lam u) ρ) := by
    intro x hx
    refine ⟨_,.beta .lam,?_⟩
    intro y hy
    obtain ⟨z,hz,ok⟩ := next x y hx hy
    exact ⟨z,.beta hz,ok⟩
  obtain ⟨y,hy,ok⟩ := h _ pair
  exact ⟨y,.bind .lam (.call hy),ok⟩

def both (u v : E) : E :=
  .lam (.lam (openBoth 1 (demand u 1 (demand v 1 (pass 4)))))
def bothTyped (tu : Typed u a) (tv : Typed v b) : Typed (both u v) (andT a b) :=
  fun _ => .lam (.lam (openTyped (a := a) (b := b) rfl
    (demandTyped tu rfl (demandTyped tv rfl (passTyped rfl)))))
theorem bothSound (hu : Valid g R u P p) (hv : Valid g R v Q q)
    (e : p → q → r) : Valid g R (both u v) (Both g R P Q) r := by
  intro σ
  refine ⟨_,.lam,?_⟩
  intro t ht
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  have go : Comp g R (.run (openBoth 1 (demand u 1 (demand v 1 (pass 4))))
      (extend k (extend t σ))) := by
    refine openSound ht (fun x y hx hy => ?_)
    exact demandSound hu hx (fun a => demandSound hv hy (fun b => passSound hk (e a b)))
  obtain ⟨z,hz,ok⟩ := go
  exact ⟨z,.beta hz,ok⟩

def group : (m : Nat) → (Fin m → E) → E
  | 0, _ => .lam (.lam (pass 0))
  | m+1, f => both (f 0) (group m (fun i => f i.succ))
def groupTyped (m : Nat) (f : Fin m → E) (A : Fin m → Proper)
    (h : ∀ i, Typed (f i) (A i)) : Typed (group m f) (bundleT m A) := by
  induction m with
  | zero => exact fun _ => .lam (.lam (passTyped rfl))
  | succ m ih => exact bothTyped (h 0) (ih _ _ (fun i => h i.succ))
theorem groupSound (m : Nat) (f : Fin m → E) (A : Fin m → PRel) (e : Fin m → Prop)
    (h : ∀ i, Valid g R (f i) (A i) (e i)) :
    Valid g R (group m f) (Bundle g R m A) (∀ i, e i) := by
  induction m with
  | zero =>
    intro σ
    refine ⟨_,.lam,?_⟩
    intro x _
    refine ⟨_,.beta .lam,?_⟩
    intro k hk
    obtain ⟨z,hz,ok⟩ := passSound (ρ := extend k (extend x σ)) (i := 0) hk
      (fun i => Fin.elim0 i)
    exact ⟨z,.beta hz,ok⟩
  | succ m ih =>
    exact bothSound (h 0) (ih (fun i => f i.succ) (fun i => A i.succ)
      (fun i => e i.succ) (fun i => h i.succ)) (fun a b i => Fin.cases a b i)

def unpack (u : E) : E :=
  .lam (.lam (.bind (.lam (.lam (demand u 0 (pass 3)))) (.call 2 0)))
def unpackTyped (tu : Typed u a) : Typed (unpack u) (exT a) :=
  fun _ => .lam (.lam (.bind (a := fn N (fn a N))
    (.lam (.lam (demandTyped tu rfl (passTyped rfl)))) (.call (a := fn N (fn a N)) rfl rfl)))
theorem unpackSound {A : Nat → PRel} (h : ∀ n, Valid g R u (A n) p) :
    Valid g R (unpack u) (Ex g R A) p := by
  intro σ
  refine ⟨_,.lam,?_⟩
  intro t ht
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  have go : Positive.All g (fun n => Arr g (A n) R)
      (.clos (.lam (demand u 0 (pass 3))) (extend k (extend t σ))) := by
    intro n
    refine ⟨_,.beta .lam,?_⟩
    intro x hx
    obtain ⟨z,hz,ok⟩ := demandSound (h n) (i := 0)
      (ρ := extend x (extend (.num n) (extend k (extend t σ))))
      (v := pass 3) hx (fun a => passSound hk a)
    exact ⟨z,.beta hz,ok⟩
  obtain ⟨z,hz,ok⟩ := ht _ go
  exact ⟨z,.beta (.bind .lam (.call hz)),ok⟩

def unpackAll : Nat → E → E
  | 0, u => u
  | m+1, u => unpackAll m (unpack u)
def unpackAllTyped (m : Nat) (tu : Typed u a) : Typed (unpackAll m u) (packedT m a) := by
  induction m generalizing u a with
  | zero => exact tu
  | succ m ih => exact ih (unpackTyped tu)
theorem unpackAllSound (m : Nat) (A : Slots m → PRel)
    (h : ∀ xs, Valid g R u (A xs) p) : Valid g R (unpackAll m u) (Packed g R m A) p := by
  induction m generalizing u with
  | zero => exact h Fin.elim0
  | succ m ih =>
    exact ih (fun xs => Ex g R fun x => A (cons x xs))
      (fun xs => unpackSound (fun x => h (cons x xs)))

def atom (t : PR n) (ty : imageTy t = jt N)
    (e : ∀ g R xs y, image g R t xs y = Atom g R y (t.eval xs)) : Decoder t where
  term := .lam (.ret 0)
  typed := by intro Γ; rw [ty]; exact .lam (.ret rfl)
  sound := by
    intro g R xs y σ
    rw [e]
    exact ⟨_,.lam,fun x hx => ⟨_,.beta .ret,hx⟩⟩

def combine (f : PR m) (ps : Fin m → PR n)
    (c : Decoder f) (cs : ∀ i, Decoder (ps i)) :
    Decoder (.comp f ps) where
  term := unpackAll m (both (group m fun i => (cs i).term) c.term)
  typed :=
    unpackAllTyped m (bothTyped (groupTyped m _ _ (fun i => (cs i).typed)) c.typed)
  sound := by
    intro g R xs y
    rw [image,PR.eval]
    refine unpackAllSound m _ (fun zs => ?_)
    refine bothSound
      (groupSound m _ _ (fun i => zs i = (ps i).eval xs)
        (fun i => (cs i).sound g R xs (zs i)))
      (c.sound g R zs y) ?_
    intro h k
    rw [← funext h]
    exact k

end Aperture.Bridge.Reflect
