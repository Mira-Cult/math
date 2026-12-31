import L2Logic.WeakKonigPaths

/-! Reuse the ACA₀ proof-tree datatype and its Boolean structural
checker, restricting induction and excluding unrestricted comprehension.
The only extra axioms are literal Δ₁ comprehension instances and,
in the WKL₀ profile, the single binary-tree sentence. -/
set_option autoImplicit false
namespace L2Logic.RCA0
open L2Logic.L2
open ACA0 (AxCertificate Certificate)

def Allowed : AxCertificate → Prop
  | .ind _ p => SigmaOne p
  | .arithComp .. => False
  | _ => True

def allowedCheck : AxCertificate → Bool
  | .ind _ p => sigmaCheck p
  | .arithComp .. => false
  | _ => true

theorem allowedExact (a : AxCertificate) : allowedCheck a=true ↔ Allowed a := by
  cases a <;> simp [allowedCheck,Allowed,sigmaExact]

def Extra (wkl : Bool) (p : Form) : Prop :=
  DeltaAxiom p ∨ (wkl=true ∧ p=WKL0.sentence)

def extraCheck (wkl : Bool) (p : Form) : Bool :=
  deltaCheck p || (wkl && decide (p=WKL0.sentence))

theorem extraExact (wkl : Bool) (p : Form) : extraCheck wkl p=true ↔ Extra wkl p := by
  simp [extraCheck,Extra,deltaExact]

def Restricted : Certificate → Prop
  | .ax a => Allowed a
  | .extra _ => True
  | .mp _ _ a b => Restricted a ∧ Restricted b
  | .gen0 _ _ c | .gen1 _ _ c => Restricted c

def restrictCheck : Certificate → Bool
  | .ax a => allowedCheck a
  | .extra _ => true
  | .mp _ _ a b => restrictCheck a && restrictCheck b
  | .gen0 _ _ c | .gen1 _ _ c => restrictCheck c

theorem restrictExact (c : Certificate) : restrictCheck c=true ↔ Restricted c := by
  induction c <;> simp_all [restrictCheck,Restricted,allowedExact]

def Accepts (wkl : Bool) (c : Certificate) (p : Form) : Prop :=
  Restricted c ∧ c.Accepts (Extra wkl) p

def check (wkl : Bool) (c : Certificate) (p : Form) : Bool :=
  restrictCheck c && c.check (extraCheck wkl) p

theorem checkExact (wkl : Bool) (c : Certificate) (p : Form) :
    check wkl c p=true ↔ Accepts wkl c p := by
  simp [check,Accepts,restrictExact,ACA0.Certificate.checkExact (extraExact wkl)]

inductive Derives (wkl : Bool) : Form → Prop where
  | ax (a : AxCertificate) : a.Valid → Allowed a → Derives wkl a.conclusion
  | extra {p : Form} : Extra wkl p → Derives wkl p
  | mp {p q : Form} : Derives wkl (.imp p q) → Derives wkl p → Derives wkl q
  | gen0 (x : Nat) {p : Form} : Derives wkl p → Derives wkl (.all0 x p)
  | gen1 (X : Nat) {p : Form} : Derives wkl p → Derives wkl (.all1 X p)

theorem certificateSound {wkl : Bool} (c : Certificate) (h : Restricted c)
    (v : c.Valid (Extra wkl)) : Derives wkl c.conclusion := by
  induction c with
  | ax a => exact .ax a v h
  | extra p => exact .extra v
  | mp p q a b iha ihb =>
    obtain ⟨⟨⟨va,vb⟩,ea⟩,eb⟩ := v
    have ma := iha h.1 va
    have mb := ihb h.2 vb
    rw [ea] at ma
    rw [eb] at mb
    exact .mp ma mb
  | gen0 x p c ih =>
    have d := ih h v.1
    rw [v.2] at d
    exact .gen0 x d
  | gen1 X p c ih =>
    have d := ih h v.1
    rw [v.2] at d
    exact .gen1 X d

theorem acceptsSound {wkl : Bool} {c : Certificate} {p : Form}
    (h : Accepts wkl c p) : Derives wkl p := by
  have d := certificateSound c h.1 h.2.1
  rwa [h.2.2] at d

theorem acceptsComplete {wkl : Bool} {p : Form} (d : Derives wkl p) :
    ∃ c, Accepts wkl c p := by
  induction d with
  | ax a v h => exact ⟨.ax a,h,v,rfl⟩
  | extra h => exact ⟨.extra _,trivial,h,rfl⟩
  | @mp p q _ _ iha ihb =>
    obtain ⟨a,ha,va,ea⟩ := iha
    obtain ⟨b,hb,vb,eb⟩ := ihb
    exact ⟨.mp p q a b,⟨ha,hb⟩,⟨⟨⟨va,vb⟩,ea⟩,eb⟩,rfl⟩
  | @gen0 x p _ ih =>
    obtain ⟨c,h,v,e⟩ := ih
    exact ⟨.gen0 x p c,h,⟨v,e⟩,rfl⟩
  | @gen1 X p _ ih =>
    obtain ⟨c,h,v,e⟩ := ih
    exact ⟨.gen1 X p c,h,⟨v,e⟩,rfl⟩

theorem derivesIffCheck (wkl : Bool) (p : Form) :
    Derives wkl p ↔ ∃ c, check wkl c p=true := by
  constructor
  · intro d
    obtain ⟨c,h⟩ := acceptsComplete d
    exact ⟨c,(checkExact wkl c p).mpr h⟩
  · rintro ⟨c,h⟩
    exact acceptsSound ((checkExact wkl c p).mp h)

#print axioms checkExact
#print axioms acceptsSound
#print axioms acceptsComplete
#print axioms derivesIffCheck
end L2Logic.RCA0
