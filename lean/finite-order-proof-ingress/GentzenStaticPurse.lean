import GentzenQuietWriterTyping

namespace Aperture.Gentzen.TypedRedexEnvelope.WriterTyping
open Aperture.Pure (S T Locals Value Config Stack extend)
open Aperture.Pure.Oracle.EagerPairIngress (QuietValue QuietStep Span)

def Reducible : Ty → Value → Prop
  | .atom, _ => True
  | .arr a b, v => ∃ (m : S) (ρ : Locals), v = .clos m ρ ∧
      ∀ x, Reducible a x → ∃ y n, QuietValue m (extend x ρ) y n ∧ Reducible b y

def Fits (Γ : List Ty) (ρ : Locals) :=
  ∀ {i : Nat} {a : Ty}, Γ[i]? = some a → Reducible a (ρ i)

theorem Fits.extend {Γ : List Ty} {ρ : Locals} {a : Ty} {v : Value}
    (h : Fits Γ ρ) (g : Reducible a v) : Fits (a::Γ) (extend v ρ) := by
  intro i b e
  cases i with
  | zero =>
    have q : a=b := Option.some.inj e
    subst b
    exact g
  | succ j => exact h (i:=j) e

theorem selectedQuiet {Γ : List Ty} {m : S} {a : Ty} (D : SimpleS Γ m a)
    {ρ : Locals} (h : Fits Γ ρ) :
    ∃ v n, QuietValue m ρ v n ∧ Reducible a v := by
  induction D generalizing ρ with
  | var look => exact ⟨_,1,.var,h look⟩
  | lam d ih =>
    refine ⟨_,1,.lam,_,_,rfl,?_⟩
    intro x hx
    exact ih (h.extend hx)
  | app f x ih jh =>
    obtain ⟨g,p,rf,m,σ,rfl,rec⟩ := ih h
    obtain ⟨a,q,ra,av⟩ := jh h
    obtain ⟨v,r,rb,vv⟩ := rec a av
    exact ⟨v,p+q+r+4,.app rf ra rb,vv⟩

theorem closedSelected {m : S} {a : Ty} (D : SimpleS [] m a) (ρ : Locals) :
    ∃ v n, QuietValue m ρ v n :=
  let ⟨v,n,h,_⟩ := selectedQuiet D (ρ:=ρ) (fun {i} {a} e => by cases i <;> contradiction)
  ⟨v,n,h⟩

theorem quietDet {a b c : Config} (p : QuietStep a b) (q : QuietStep a c) : b=c := by
  cases p <;> cases q <;> rfl

theorem prefixLeTerminal {a b last : Config} {m n : Nat}
    (p : Span a m b) (fin : Span a n last) (stop : ∀ dst, ¬ QuietStep last dst) : m≤n := by
  induction fin generalizing b m with
  | nil =>
    cases p with
    | nil => exact Nat.le_refl _
    | cons here _ => exact False.elim (stop _ here)
  | cons q _ ih =>
    cases p with
    | nil => exact Nat.zero_le _
    | cons r rest =>
      cases quietDet r q
      exact Nat.succ_le_succ (ih rest stop)

theorem prefixLeFinished {a b : Config} {m n : Nat} {v : Value}
    (p : Span a m b) (fin : Span a n (.ret v .done)) : m≤n :=
  prefixLeTerminal p fin (fun _ h => by cases h)

theorem everyPrefixWithin {m : S} {a : Ty} (D : SimpleS [] m a) {ρ : Locals}
    {q : Config} {used : Nat} (pre : Span (.eval m ρ .done) used q) :
    used ≤ exactStaticQuote D := by
  obtain ⟨v,n,run⟩ := closedSelected D ρ
  exact Nat.le_trans (prefixLeFinished pre (run.exactSpan .done)) (runWithinStaticQuote D run)

theorem everyNextSpends {m : S} {a : Ty} (D : SimpleS [] m a) {ρ : Locals}
    {q q' : Config} {used : Nat} (pre : Span (.eval m ρ .done) used q)
    (actual : QuietStep q q') :
    exactStaticQuote D-(used+1) < exactStaticQuote D-used := by
  have h : used+1 ≤ exactStaticQuote D :=
    everyPrefixWithin D (pre.append (Span.cons actual Span.nil))
  omega

#print axioms closedSelected
#print axioms prefixLeFinished
#print axioms everyPrefixWithin
#print axioms everyNextSpends
end Aperture.Gentzen.TypedRedexEnvelope.WriterTyping
