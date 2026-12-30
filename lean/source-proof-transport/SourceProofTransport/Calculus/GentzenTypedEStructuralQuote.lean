import SourceProofTransport.Calculus.GentzenTypedECompositional

namespace Aperture.Tier.GentzenTypedECompositional
open Aperture.Pure.Oracle (E Data Dialogue Job Eval Has Total join)
open Aperture.Pure (extend)

 /-- Cost is one per selected E derivation constructor. The common
 continuation budget covers every actual branch, but is not charged on
 all alternatives. Padding is an inequality, not an execution step. -/
inductive Bill : Job → Dialogue → Nat → Prop where
  | ret {i : Nat} {ρ : Env} : Bill (.run (.ret i) ρ) (.leaf (ρ i)) 1
  | lam {m : E} {ρ : Env} : Bill (.run (.lam m) ρ) (.leaf (.clos m ρ)) 1
  | zero {ρ : Env} : Bill (.run .zero ρ) (.leaf (.num 0)) 1
  | succ {i n : Nat} {ρ : Env} : ρ i = .num n →
      Bill (.run (.succ i) ρ) (.leaf (.num (n+1))) 1
  | call {i j : Nat} {ρ : Env} {t : Dialogue} {cost : Nat} :
      Bill (.invoke (ρ i) (ρ j)) t cost → Bill (.run (.call i j) ρ) t (cost+1)
  | bind {m b : E} {ρ : Env} {t : Dialogue} {k : Data → Dialogue} {cost extra : Nat} :
      Bill (.run m ρ) t cost →
      (∀ x, Has x t → Bill (.run b (extend x ρ)) (k x) extra) →
      Bill (.run (.bind m b) ρ) (join t k) (cost+extra+1)
  | beta {b : E} {ρ : Env} {x : Data} {t : Dialogue} {cost : Nat} :
      Bill (.run b (extend x ρ)) t cost → Bill (.invoke (.clos b ρ) x) t (cost+1)
  | read {i : Nat} :
      Bill (.invoke .oracle (.num i)) (.read i (fun j => .leaf (.num j))) 1
  | base {z h : Data} : Bill (.iter z h 0) (.leaf z) 1
  | step {z h : Data} {n cost extra : Nat} {t : Dialogue} {k : Data → Dialogue} :
      Bill (.iter z h n) t cost →
      (∀ a, Has a t → Bill (.advance h n a) (k a) extra) →
      Bill (.iter z h (n+1)) (join t k) (cost+extra+1)
  | advance {h a : Data} {n cost extra : Nat} {t : Dialogue} {k : Data → Dialogue} :
      Bill (.invoke h (.num n)) t cost →
      (∀ f, Has f t → Bill (.invoke f a) (k f) extra) →
      Bill (.advance h n a) (join t k) (cost+extra+1)
  | pad {j : Job} {t : Dialogue} {a b : Nat} : Bill j t a → a ≤ b → Bill j t b

theorem Bill.readback {j t n} (p : Bill j t n) : Eval j t := by
  induction p with
  | ret => exact .ret
  | lam => exact .lam
  | zero => exact .zero
  | succ e => exact .succ e
  | call p ih => exact .call ih
  | bind p h ih jh => exact .bind ih jh
  | beta p ih => exact .beta ih
  | read => exact .read
  | base => exact .base
  | step p h ih jh => exact .step ih jh
  | advance p h ih jh => exact .advance ih jh
  | pad p ht ih => exact ih

def Budget (j : Job) (n : Nat) (P : Candidate) :=
  ∃ t, Bill j t n ∧ ∀ x, Has x t → P x

theorem Budget.erases {j n P} (h : Budget j n P) : Total j P := by
  obtain ⟨t,b,p⟩ := h
  exact ⟨t,b.readback,p⟩

theorem Budget.leaf {j x n P} (h : Bill j (.leaf x) n) (px : P x) : Budget j n P :=
  ⟨_,h,fun _ h => by cases h; exact px⟩

theorem Budget.map {j l n m P Q} (h : Budget j n P)
    (moves : ∀ {t}, Bill j t n → Bill l t m) (imp : ∀ x, P x → Q x) :
    Budget l m Q := by
  obtain ⟨t,e,p⟩ := h
  exact ⟨t,moves e,fun x h => imp x (p x h)⟩

theorem Budget.chain {j l n m cost P Q} {f : Data → Job}
    (h : Budget j n P) (cont : ∀ x, P x → Budget (f x) m Q)
    (joinSteps : ∀ {t k}, Bill j t n → (∀ x, Has x t → Bill (f x) (k x) m) →
      Bill l (join t k) cost) : Budget l cost Q := by
  classical
  obtain ⟨t,e,p⟩ := h
  have casesF : ∀ x, ∃ u, Has x t → Bill (f x) u m ∧ ∀ y, Has y u → Q y := by
    intro x
    by_cases yes : Has x t
    · obtain ⟨u,a,b⟩ := cont x (p x yes)
      exact ⟨u,fun _ => ⟨a,b⟩⟩
    · exact ⟨.leaf x,fun impossible => False.elim (yes impossible)⟩
  let k := fun x => Classical.choose (casesF x)
  have hk := fun x => Classical.choose_spec (casesF x)
  refine ⟨join t k,joinSteps e (fun x hx => (hk x hx).1),?_⟩
  intro y hy
  obtain ⟨x,hx,v⟩ := Aperture.Pure.Oracle.decompose hy
  exact (hk x hx).2 y v

def BFn (fee : Nat) (A B : Candidate) : Candidate :=
  fun f => ∀ x, A x → Budget (.invoke f x) fee B

/-- Counted latent arrow interfaces, not a claim about all values with
the same unannotated simple type. Order is arbitrary but finite. -/
inductive QTy where
  | num
  | arr (arg result : QTy) (latent : Nat)

def QVal : QTy → Candidate
  | .num => Aperture.Pure.Oracle.numbers
  | .arr a b n => BFn n (QVal a) (QVal b)

def QEnv (Γ : List QTy) (ρ : Env) :=
  ∀ {i a}, Γ[i]? = some a → QVal a (ρ i)

theorem QEnv.extend {Γ ρ a x} (h : QEnv Γ ρ) (p : QVal a x) :
    QEnv (a::Γ) (Aperture.Pure.extend x ρ) := by
  intro i b eq
  cases i with
  | zero => cases Option.some.inj eq; exact p
  | succ i => exact h (i:=i) eq

/-- Restricted E: no unbounded recN or unsponsored arbitrary higher
input. Bind computes ordered sum, lambda stores its latent quote. -/
inductive TypedQuote : List QTy → E → QTy → Nat → Type where
  | ret {Γ : List QTy} {i a} : Γ[i]? = some a → TypedQuote Γ (.ret i) a 1
  | lam {Γ m a b n} : TypedQuote (a::Γ) m b n →
      TypedQuote Γ (.lam m) (.arr a b (n+1)) 1
  | zero {Γ} : TypedQuote Γ .zero .num 1
  | succ {Γ : List QTy} {i} : Γ[i]? = some .num → TypedQuote Γ (.succ i) .num 1
  | call {Γ : List QTy} {i j a b n} :
      Γ[i]? = some (.arr a b n) → Γ[j]? = some a → TypedQuote Γ (.call i j) b (n+1)
  | bind {Γ m b a d n k} : TypedQuote Γ m a n → TypedQuote (a::Γ) b d k →
      TypedQuote Γ (.bind m b) d (n+k+1)

theorem TypedQuote.sound {Γ m a n} (term : TypedQuote Γ m a n) {ρ} (h : QEnv Γ ρ) :
    Budget (.run m ρ) n (QVal a) := by
  induction term generalizing ρ with
  | ret r => exact Budget.leaf .ret (h r)
  | lam _ ih =>
    refine Budget.leaf .lam ?_
    intro x hx
    exact (ih (h.extend hx)).map Bill.beta (fun _ p => p)
  | zero => exact Budget.leaf .zero ⟨0,rfl⟩
  | succ s =>
    obtain ⟨n,e⟩ := h s
    exact Budget.leaf (.succ e) ⟨n+1,rfl⟩
  | call f a =>
    exact (h f _ (h a)).map Bill.call (fun _ p => p)
  | bind k l ih jh =>
    exact (ih h).chain (fun _ p => jh (h.extend p)) Bill.bind

theorem boundedOracle : BFn 1 (QVal .num) (QVal .num) .oracle := by
  intro x hx
  obtain ⟨i,rfl⟩ := hx
  refine ⟨_,Bill.read,?_⟩
  intro y hy
  cases hy with
  | @next _ _ k h =>
    cases h
    exact ⟨k,rfl⟩

theorem repeated_finite {P : Candidate} {f z : Data} {c : Nat} {ρ : Env}
    (hz : P z) (h : BFn c P P f) (n : Nat) :
    Budget (.iter z (repeatValue f ρ) n) (1+n*(c+4)) P := by
  induction n with
  | zero => simpa using (Budget.leaf (show Bill (.iter z (repeatValue f ρ) 0) (.leaf z) 1 from .base) hz)
  | succ i ih =>
    have phase : ∀ a, P a → Budget (.advance (repeatValue f ρ) i a) (c+3) P := by
      intro a ha
      have name : Budget (.invoke (repeatValue f ρ) (.num i)) 2 (BFn c P P) :=
        Budget.leaf
          (show Bill (.invoke (repeatValue f ρ) (.num i)) (.leaf f) 2 from .beta .ret) h
      have e := name.chain (f:=fun q => .invoke q a) (fun q hq => hq a ha) Bill.advance
      have sum : 2+c+1 = c+3 := by omega
      exact sum ▸ e
    have billed := ih.chain phase Bill.step
    have sum : (1+i*(c+4))+(c+3)+1 = 1+(i+1)*(c+4) := by rw [Nat.add_mul]; omega
    exact sum ▸ billed

/-- The local rank is furnished directly by the produced exact bill.
This is the certificate-directed constructor clock, not Raw ticks. -/
structure Cfg where
  job : Job
  dialogue : Dialogue
  balance : Nat
  proof : Bill job dialogue balance

def IsPaidMove (after before : Cfg) : Prop := after.balance < before.balance

theorem constructed_local_rank : WellFounded IsPaidMove :=
  InvImage.wf Cfg.balance Nat.lt_wfRel.wf

#print axioms TypedQuote.sound
#print axioms repeated_finite
#print axioms constructed_local_rank

end Aperture.Tier.GentzenTypedECompositional
