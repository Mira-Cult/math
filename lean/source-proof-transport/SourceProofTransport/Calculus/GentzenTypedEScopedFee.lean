import SourceProofTransport.Calculus.GentzenTypedEQuotedCombinators
import SourceProofTransport.Calculus.GentzenTypedEPaidSyntax

namespace Aperture.Tier.GentzenTypedECompositional.Scoped
open Aperture.Pure.Oracle (E Data Dialogue Has IsValue atomic)
open Aperture.Pure (extend)

-- One uniform finite invocation interface. This deliberately admits
-- fewer closures than the full unweighted proof-language semantics.
def alg (bound : Nat) : Alg Candidate where
  base := Aperture.Pure.Oracle.numbers
  arrow A B := BFn bound A B
  forallR _ A v := ∀ x, A x v
  ap _ F x := F x

theorem strict (k : Nat) : Strict (alg k) := by intro _ _ _; rfl

abbrev M (k : Nat) (α : Dict Candidate) (a : Ty) := sem (alg k) a α

def EnvOK (k : Nat) (α : Dict Candidate) (Γ : List Ty) (ρ : Env) :=
  ∀ {i a}, Γ[i]? = some a → M k α a (ρ i)

theorem EnvOK.add {k α Γ ρ a x} (e : EnvOK k α Γ ρ) (p : M k α a x) :
    EnvOK k α (a::Γ) (extend x ρ) := by
  intro i b h
  cases i with
  | zero => cases Option.some.inj h; exact p
  | succ i => exact e (i:=i) h

theorem EnvOK.weaken {k α Γ ρ} (e : EnvOK k α Γ ρ) (j : Nat) (Y : Obj Candidate j) :
    EnvOK k (push α j Y) (Γ.map (rename (bump j))) ρ := by
  intro i b h
  rw [List.getElem?_map] at h
  cases c : Γ[i]? with
  | none => simp [c] at h
  | some a =>
    rw [c] at h
    rw [← Option.some.inj h, M,viaSem (alg k) (Via.bumped α j Y)]
    exact e c

theorem valueBill {e : E} (v : IsValue e) (ρ : Env) :
    Bill (.run e ρ) (.leaf (atomic ρ e)) 1 := by
  cases e <;> first | exact .ret | exact .zero | exact .lam | contradiction

theorem valueBound {e : E} {ρ : Env} {n P} (v : IsValue e) (b : Budget (.run e ρ) n P) :
    P (atomic ρ e) :=
  Aperture.Pure.Oracle.valueTotal v b.erases

/-- Structural certificate at finite scope. All arrow invocations share
a declared ceiling k; lambdas must independently fit it. A polymorphic
value quotes one constructor, but the universal result candidate must
hold at every admissible scoped instantiation. -/
inductive Fit (k g : Nat) : List Ty → E → Ty → Nat → Type where
  | ret {Γ : List Ty} {i a} : Γ[i]? = some a → Fit k g Γ (.ret i) a 1
  | lam {Γ m a b n} : Fit k g (a::Γ) m b n → n+1 ≤ k →
      Fit k g Γ (.lam m) (.arr a b) 1
  | zero {Γ} : Fit k g Γ .zero .ground 1
  | succ {Γ : List Ty} {i} : Γ[i]? = some .ground → Fit k g Γ (.succ i) .ground 1
  | call {Γ : List Ty} {i j a b} : Γ[i]? = some (.arr a b) → Γ[j]? = some a →
      Fit k g Γ (.call i j) b (k+1)
  | bind {Γ m b a d n q} : Fit k g Γ m a n → Fit k g (a::Γ) b d q →
      Fit k g Γ (.bind m b) d (n+q+1)
  | gen {Γ j e a n} : IsValue e → Fit k g (Γ.map (rename (bump j))) e a n →
      Fit k g Γ e (.all j a) 1
  | spec {Γ j e b n} (a : Ty) : j ≤ g → IsValue e →
      Fit k g Γ e (.all j b) n → Fit k g Γ e (inst j 0 a b) 1

theorem Fit.sound {k g Γ e a n} (d : Fit k g Γ e a n) {α ρ} (h : EnvOK k α Γ ρ) :
    Budget (.run e ρ) n (M k α a) := by
  induction d generalizing α ρ with
  | ret r => exact Budget.leaf .ret (h r)
  | lam _ cap ih =>
    apply Budget.leaf .lam
    intro x hx
    exact ((ih (h.add hx)).map Bill.beta (fun _ e => e)).weaken cap
  | zero => exact Budget.leaf .zero ⟨0,rfl⟩
  | succ s =>
    obtain ⟨n,h⟩ := h s
    exact Budget.leaf (.succ h) ⟨_,rfl⟩
  | call f a => exact (h f _ (h a)).map Bill.call (fun _ e => e)
  | bind _ _ ih jh => exact (ih h).chain (fun _ e => jh (h.add e)) Bill.bind
  | gen v _ ih =>
    apply Budget.leaf (valueBill v ρ)
    intro Y
    exact valueBound v (ih (h.weaken _ Y))
  | spec a low v _ ih =>
    apply Budget.leaf (valueBill v ρ)
    rw [M,semInst (strict k)]
    exact valueBound v (ih h) _

/-- Constructive check of the structural side conditions from a typed E
derivation, with no access to any concrete runtime values. It deliberately
rejects unknown recN, independently of qualitative logical totality. -/
def annotate (k : Nat) {g Γ e a} (d : Native.Ask.Check g Γ e a) :
    Option (Σ n, Fit k g Γ e a n) :=
  match d with
  | .ret r => some ⟨1,.ret r⟩
  | .lam b => do
    let ⟨n,p⟩ ← annotate k b
    if cap : n+1 ≤ k then some ⟨1,.lam p cap⟩ else none
  | .zero => some ⟨1,.zero⟩
  | .succ s => some ⟨1,.succ s⟩
  | .call f a => some ⟨k+1,.call f a⟩
  | .bind m b => do
    let ⟨n,p⟩ ← annotate k m
    let ⟨q,h⟩ ← annotate k b
    some ⟨n+q+1,.bind p h⟩
  | .recN _ _ _ => none
  | .gen v b => do
    let ⟨_,p⟩ ← annotate k b
    some ⟨1,.gen v p⟩
  | .spec a low v b => do
    let ⟨_,p⟩ ← annotate k b
    some ⟨1,.spec a low v p⟩

theorem rank_from_closed_quote {k g Γ e a n} (d : Fit k g Γ e a n) {α ρ}
    (h : EnvOK k α Γ ρ) (g₀ : Aperture.Descent.Stream) :
    ∃ (t : Dialogue) (p : Bill (.run e ρ) t n) (visits : Nat),
      (∀ x, Has x t → M k α a x) ∧ visits ≤ n ∧ Steps g₀ visits [certified p] [] := by
  obtain ⟨t,b,s⟩ := d.sound h
  obtain ⟨v,n,p⟩ := clears_within_budget g₀ [certified b]
  exact ⟨t,b,v,s,by simpa [weight,certified] using n,p⟩

def name : Nat → Ty
  | 0 => .var 0
  | j+1 => .app j 0 .ground

def scopedId (g j : Nat) :
    Fit 2 g [] (.lam (.ret 0)) (.all j (.arr (name j) (name j))) 1 :=
  .gen trivial (.lam (.ret rfl) (by decide))

def openScopedId (g j : Nat) (h : j ≤ g) (w : Ty) :
    Fit 2 g [] (.lam (.ret 0)) (inst j 0 w (.arr (name j) (name j))) 1 :=
  .spec w h trivial (scopedId g j)

/-- One rejected effect interface can still be a perfectly legal
polymorphic program. The closure needs two paid E constructors. -/
def typedId : Native.Ask.Check 0 [] (.lam (.ret 0)) (.all 0 (.arr (.var 0) (.var 0))) :=
  .gen trivial (.lam (.ret rfl))

theorem exact_small_controls :
    (annotate 1 typedId).isNone = true ∧ (annotate 2 typedId).isSome = true := ⟨rfl,rfl⟩

#print axioms Fit.sound
#print axioms rank_from_closed_quote
#print axioms exact_small_controls

end Aperture.Tier.GentzenTypedECompositional.Scoped
