import SourceProofTransport.Calculus.GentzenEffectiveCompScopes

namespace Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher
open Aperture.Pure.Oracle (E Data Job initial)
open Aperture.Pure (extend)
open Aperture.Descent (Stream)
open Aperture.Tier.Native.Ask (Check)

local notation "Nₜ" => Ty.ground
abbrev O := Ty.arr Nₜ Nₜ

/-- Hereditary exact closure contracts built only from generated code
on a closed-with-oracle launch. Unsupported type heads are not admitted
as actual input values here; their old erased code is not type evidence. -/
def Value : Ty → Data → Type
  | .ground => fun x => {n : Nat // x = .num n}
  | .arr a b => Invω (Value a) (Value b)
  | .all _ _ | .var _ | .app _ _ _ => fun _ => Empty

def EnvMatches (Γ : List Ty) (ρ : Env) : Type :=
  ∀ {i a}, Γ[i]? = some a → Value a (ρ i)

def EnvMatches.push {Γ ρ a x} (h : EnvMatches Γ ρ) (v : Value a x) :
    EnvMatches (a::Γ) (extend x ρ) := by
  intro i b found
  cases i with
  | zero =>
    have same : a = b := Option.some.inj found
    exact same ▸ v
  | succ i => exact h (i:=i) found

/-- Finite original E shape with no arbitrary value-level provider.
A lambda retains the actual lexical capture, and all substitution
appears as exact frame extension at the actual call. -/
inductive Code : List Ty → E → Ty → Type where
  | ret {Γ i a} : Γ[i]? = some a → Code Γ (.ret i) a
  | lam {Γ m a b} : Code (a::Γ) m b → Code Γ (.lam m) (.arr a b)
  | zero {Γ} : Code Γ .zero Nₜ
  | succ {Γ i} : Γ[i]? = some Nₜ → Code Γ (.succ i) Nₜ
  | call {Γ i j a b} : Γ[i]? = some (.arr a b) → Γ[j]? = some a → Code Γ (.call i j) b
  | bind {Γ m b a c} : Code Γ m a → Code (a::Γ) b c → Code Γ (.bind m b) c
  | recN {Γ i j l a} : Γ[i]? = some a →
      Γ[j]? = some (.arr Nₜ (.arr a a)) → Γ[l]? = some Nₜ → Code Γ (.recN i j l) a

def Code.typed {Γ e a} (p : Code Γ e a) (g : Nat) : Check g Γ e a :=
  match p with
  | .ret h => .ret h
  | .lam d => .lam (d.typed g)
  | .zero => .zero
  | .succ h => .succ h
  | .call f x => .call f x
  | .bind d q => .bind (d.typed g) (q.typed g)
  | .recN z f n => .recN z f n

/-- Checks the actual original typing tree; type-level Gen/Spec must
be handled by their separate scoped reindexing proofs, not erased
and then read as a quantitative certificate. -/
def extract {g Γ e a} (p : Check g Γ e a) : Option (Code Γ e a) :=
  match p with
  | .ret h => some (.ret h)
  | .lam body => (extract body).map Code.lam
  | .zero => some .zero
  | .succ h => some (.succ h)
  | .call f x => some (.call f x)
  | .bind src body => do
    let s ← extract src
    let b ← extract body
    pure (.bind s b)
  | .recN z f n => some (.recN z f n)
  | .gen _ _ | .spec _ _ _ _ => none

theorem extract_typed {Γ e a} (p : Code Γ e a) (g : Nat) :
    extract (p.typed g) = some p := by
  induction p with
  | ret => rfl
  | lam _ ih => simp [Code.typed,extract,ih]
  | zero => rfl
  | succ => rfl
  | call => rfl
  | bind _ _ ih jh => simp [Code.typed,extract,ih,jh]
  | recN => rfl

def Code.normalize {Γ e a} (term : Code Γ e a) (ρ : Env) (old : EnvMatches Γ ρ) :
    Online (.run e ρ) (Value a) :=
  match term with
  | .ret h => Online.value (old h) (fun _ => .ret)
  | .lam body => Online.value (fun x hx =>
      (body.normalize (extend x ρ) (old.push hx)).parent Actual.beta) (fun _ => .lam)
  | .zero => Online.value ⟨0,rfl⟩ (fun _ => .zero)
  | .succ h =>
    let n := old h
    Online.value ⟨n.1+1,rfl⟩ (fun _ => .succ n.2)
  | .call f a => ((old f) _ (old a)).parent Actual.call
  | .bind p q => (p.normalize ρ old).bindE
      (fun x hx => q.normalize (extend x ρ) (old.push hx))
  | .recN z f h =>
    let n := old h
    ((Online.iterate (old z) (fun p => (old f) (.num p) ⟨p,rfl⟩) n.1).parent (Actual.recN n.2))

def starts : EnvMatches [O] initial := by
  intro i a h
  cases i with
  | zero =>
    have shape : O = a := Option.some.inj h
    subst a
    intro x proof
    exact (Online.read proof.1).reindex (congrArg (Job.invoke .oracle) proof.2.symm)
  | succ i =>
    simp only [List.getElem?_cons_succ,List.getElem?_nil] at h
    contradiction

def Code.source {e a} (p : Code [O] e a) : Online (.run e initial) (Value a) :=
  p.normalize initial starts

theorem Code.source_exact {e a} (p : Code [O] e a) (g : Stream) :
    let plan := p.source.plan
    Aperture.Pure.Oracle.Run g (.run e initial) (plan.result g).1 :=
  (p.source.sound g).erases

theorem Code.source_rank_decreases {e a} (p : Code [O] e a) (g : Stream) :
    Acc (TreeAdvance g) p.source.plan :=
  (planTreeWF g _).apply _

#print axioms Code.normalize
#print axioms Code.source_exact
#print axioms Code.source_rank_decreases
end Aperture.Tier.GentzenTypedECompositional.OnlineQuote.Higher
