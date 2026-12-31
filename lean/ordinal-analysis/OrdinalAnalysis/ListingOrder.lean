import OrdinalAnalysis.ExactCover

/-! Calibration by listing certificates: the actual sum in certificate-code
order, with one separator even for a rejected code. This proves the
ordering, well-foundedness and concrete cofinal bounded prefixes;
the PR transcript checker and theory-specific certificate syntax are
separate. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing

structure Certificates where
  accepted : Nat → Bool
  legal : Nat → Nat → Bool
  prior : Nat → Nat → Nat → Bool

namespace Certificates
variable (T : Certificates)

abbrev Carrier (p : Nat) := {n : Nat // T.legal p n = true}
def before (p : Nat) (a b : T.Carrier p) := T.prior p a.val b.val = true

def localLegal (p : Nat) : Option Nat → Prop
  | none => True
  | some m => T.accepted p = true ∧ T.legal p m = true

def localBefore (p : Nat) : Option Nat → Option Nat → Prop
  | some a, some b => T.prior p a b = true
  | some _, none => True
  | _, _ => False

abbrev Item := Nat × Option Nat
def valid (x : Item) := T.localLegal x.1 x.2
def less (a b : Item) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ T.localBefore a.1 a.2 b.2

def pred (a b : Item) := T.valid a ∧ T.less a b
def localPred (p : Nat) (a b : Option Nat) :=
  T.localLegal p a ∧ T.localBefore p a b

theorem eachEntryAcc
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p))
    (p : Nat) (a : T.Carrier p) (accepted : T.accepted p = true) :
    Acc (T.localPred p) (some a.val) := by
  induction a using (sound p accepted).induction with
  | h a ih =>
    constructor
    intro b h
    cases b with
    | none => exact False.elim h.2
    | some b =>
      exact ih ⟨b,h.1.2⟩ h.2

theorem localAcc
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p))
    (p : Nat) (a : Option Nat) (ok : T.localLegal p a) :
    Acc (T.localPred p) a := by
  cases a with
  | some a => exact T.eachEntryAcc sound p ⟨a,ok.2⟩ ok.1
  | none =>
    constructor
    intro b h
    cases b with
    | none => exact False.elim h.2
    | some b => exact T.eachEntryAcc sound p ⟨b,h.1.2⟩ h.1.1

/-- Actual listing order is well-founded. Lower-code blocks are handled
by natural-number induction; intra-block descents by the certified
well-order in that block. -/
theorem listingAcc
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p))
    (p : Nat) (a : Option Nat) (ok : T.localLegal p a) :
    Acc T.pred (p,a) := by
  induction p using Nat.strongRecOn generalizing a with
  | _ p ih =>
    induction T.localAcc sound p a ok with
    | intro a _ loc =>
      constructor
      rintro ⟨q,b⟩ ⟨legal, h⟩
      rcases h with lt | ⟨eq,lt⟩
      · exact ih q lt b legal
      · change q = p at eq
        subst q
        exact loc b ⟨legal,lt⟩ legal

abbrev Listing := {x : Item // T.valid x}
def listingBefore (a b : T.Listing) := T.less a.val b.val

theorem listingWF
    (sound : ∀ p, T.accepted p = true → WellFounded (T.before p)) :
    WellFounded T.listingBefore := by
  have lift (x : Item) (ac : Acc T.pred x) :
      ∀ h : T.valid x, Acc T.listingBefore ⟨x,h⟩ := by
    induction ac with
    | intro x _ ih =>
      intro h
      constructor
      rintro ⟨y,hy⟩ hxy
      exact ih y ⟨hy,hxy⟩ hy
  exact ⟨fun a => lift a.val (T.listingAcc sound a.val.1 a.val.2 a.property) a.property⟩

/-- Every certified order embeds exactly in its own block. -/
def embed (p : Nat) (ok : T.accepted p = true) (a : T.Carrier p) : T.Listing :=
  ⟨(p,some a.val),⟨ok,a.property⟩⟩

theorem embedExact (p : Nat) (ok : T.accepted p = true) (a b : T.Carrier p) :
    T.listingBefore (T.embed p ok a) (T.embed p ok b) ↔ T.before p a b := by
  simp [listingBefore,less,embed,localBefore,before]

def separator (p : Nat) : T.Listing := ⟨(p,none),trivial⟩

theorem blockBelowSeparator (p : Nat) (ok : T.accepted p = true) (a : T.Carrier p) :
    T.listingBefore (T.embed p ok a) (T.separator p) :=
  Or.inr ⟨rfl,trivial⟩

def Prefix (d : Nat) := {x : T.Listing // x.val.1 ≤ d}

def incl (d : Nat) (x : T.Prefix d) : T.Listing := x.val

theorem boundedBySeparator (d : Nat) (x : T.Prefix d) :
    T.incl d x = T.separator d ∨ T.listingBefore (T.incl d x) (T.separator d) := by
  rcases x with ⟨⟨⟨p,a⟩,ok⟩,le⟩
  by_cases h : p = d
  · subst p
    cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl,trivial⟩)
  · have lp : p ≤ d := le
    exact Or.inr (Or.inl (by change p < d; omega))

theorem separatorCofinal (x : T.Listing) :
    ∃ d, x = T.separator d ∨ T.listingBefore x (T.separator d) := by
  exact ⟨x.val.1,T.boundedBySeparator x.val.1 ⟨x,Nat.le_refl _⟩⟩

/-- The prefix constructor acts on actual numerical certificates. This is
an executable recursion given the supplied singleton and finite-sum proof
constructors. Their syntactic soundness and presentation-level ordered
sum interpretation are not proved by host recursion. -/
structure Builders where
  unitCode : Nat
  orderedSumCode : Nat → Nat → Nat
  unitAccepted : T.accepted unitCode = true
  sumAccepted : ∀ x y, T.accepted x = true → T.accepted y = true →
    T.accepted (orderedSumCode x y) = true

def Builders.blockCode (B : T.Builders) (n : Nat) : Nat :=
  if T.accepted n then B.orderedSumCode n B.unitCode else B.unitCode

def Builders.prefixCode (B : T.Builders) : Nat → Nat
  | 0 => blockCode T B 0
  | d+1 => B.orderedSumCode (prefixCode B d) (blockCode T B (d+1))

theorem Builders.blockAccepted (B : T.Builders) (n : Nat) :
    T.accepted (blockCode T B n) = true := by
  unfold Builders.blockCode
  split
  · rename_i h; exact B.sumAccepted _ _ h B.unitAccepted
  · exact B.unitAccepted

theorem Builders.prefixAccepted (B : T.Builders) (n : Nat) :
    T.accepted (prefixCode T B n) = true := by
  induction n with
  | zero => exact blockAccepted T B _
  | succ n ih => exact B.sumAccepted _ _ ih (blockAccepted T B _)

#print axioms listingWF
#print axioms embedExact
#print axioms separatorCofinal
#print axioms Builders.prefixAccepted
end Certificates
end OrdinalProperties.Listing
