import OrdinalAnalysis.LimitSequences
import OrdinalAnalysis.Capability.Derivation
import OrdinalAnalysis.Capability.Notation
import OrdinalAnalysis.Capability.Calibration
import OrdinalAnalysis.ListingOrder

/-!
# What must stay fixed in a capability transfer?

Search terms · hidden oracle | diagonal proof printer | canonical codec relabelling |
uniform proof family | vacuous fundamental sequence | proof listing separators

These are negative controls. None instantiates a theory profile.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.TransferBoundaries

open Capability.Derivation Capability.Realization

/-! ## A unique proof for each index, with no uniform printer in a fixed ABI

Fix even the input and output encodings before constructing the predicate.
Use as proof the index together with one bit, chosen to defeat the program
of that index. The checker is exact but has access to the whole evaluator.
No computability assumption on that evaluator is needed. -/

abbrev Ticket := Nat × Bool

variable (N : NumericABI) (I : CodeEncoding Nat) (R : CodeEncoding (Option Ticket))

def bit (i : Nat) : Bool :=
  decide (N.denote i (I.encode i) = R.encode (some (i, false)))

abbrev tickets : Calculus where
  name := "diagonal tickets"
  Formula := Nat
  Judgment := Nat
  Proof := Ticket
  closed := id
  checks p i := decide (p = (i, bit N I R i))
  accepts p i := p = (i, bit N I R i)

theorem checker : CheckerExact (tickets N I R) :=
  ⟨fun _ _ h => of_decide_eq_true h, fun _ _ h => decide_eq_true h⟩

def family : UniformProofFamily (tickets N I R).accepts (id : Nat → Nat) :=
  ⟨fun i => (i, bit N I R i), fun _ => rfl⟩

/-- Applies also to producers obtained by classical choice from proof existence. -/
theorem noPrinter (F : UniformProofFamily (tickets N I R).accepts (id : Nat → Nat)) :
    ¬ Nonempty (NumericProofFamily F N I R) := by
  rintro ⟨P⟩
  have h := P.exact (I.encode P.index)
  rw [I.decodeEncode, Option.map_some] at h
  have eq : F.produce P.index = (P.index, bit N I R P.index) := F.accepted _
  rw [eq] at h
  unfold bit at h
  by_cases e : N.denote P.index (I.encode P.index) = R.encode (some (P.index, false))
  · rw [decide_eq_true e, e] at h
    have c := congrArg R.decode h
    rw [R.decodeEncode, R.decodeEncode] at c
    cases c
  · rw [decide_eq_false e] at h
    exact e h

/-- Test the false ticket and return the opposite bit on rejection.
This routine uses only one call to a nominated program, pairing, coding
and a test against one. -/
def recover (P : CodeEncoding Ticket) (e i : Nat) : Ticket :=
  (i, decide (N.denote e (N.pairInput (P.encode (i, false)) (I.encode i)) ≠ 1))

/-- A concrete remedy for the hidden evaluator is to demand a raw checker
in an ABI closed under the preceding routine. The diagonal calculus
cannot supply that stronger witness. -/
theorem noRawChecker (P : CodeEncoding Ticket) (D : PairDecoding N)
    (closed : ∀ e, N.check e = true →
      Nonempty (RawFunctionRealization N I R (recover N I P e))) :
    ¬ Nonempty (RawProofCheck (tickets N I R) P I N D) := by
  rintro ⟨H⟩
  apply noPrinter N I R (family N I R)
  have eq : recover N I P H.index = (family N I R).produce := by
    funext i
    have h : N.denote H.index (N.pairInput (P.encode (i,false)) (I.encode i)) = 1 ↔
        (i, false) = (i, bit N I R i) := H.encoded (i,false) i
    change recover N I P H.index i = (i, bit N I R i)
    unfold recover
    cases e : bit N I R i
    · have ok := h.mpr (by rw [e])
      simp [ok]
    · have bad := mt h.mp (by simp [e])
      simp [bad]
  unfold NumericProofFamily
  rw [← eq]
  exact closed H.index H.checked

/-! ## Hiding the work in the boundary

Swapping the two proof names at selected indices preserves **both** codec
laws and even the rejection of malformed outputs. The new decoder performs
the hard step. To claim effective invariance one needs checked translations
to the original codes in the prescribed realization class. -/

def flipTag (b : Nat → Bool) (p : Ticket) : Ticket :=
  (p.1, if b p.1 then !p.2 else p.2)

theorem twice (b : Nat → Bool) (x : Option Ticket) :
    (x.map (flipTag b)).map (flipTag b) = x := by
  rcases x with _ | ⟨i, t⟩
  · rfl
  · cases e : b i <;> simp [flipTag, e]

def renamed (b : Nat → Bool) : CodeEncoding (Option Ticket) where
  encode x := R.encode (x.map (flipTag b))
  decode n := (R.decode n).map (Option.map (flipTag b))
  decodeEncode x := by rw [R.decodeEncode, Option.map_some, twice]
  canonical n x h := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [twice]
    exact R.canonical n y hy

/-- Under a different canonical coding of exactly the same tickets, a program
that only outputs a fixed false tag suffices. It uses the original ABI. -/
def maskedPrinter (P : RawFunctionRealization N I R (fun i => (i, false))) :
    NumericProofFamily (family N I R) N I (renamed R (bit N I R)) where
  index := P.index
  checked := P.checked
  exact n := by
    rw [P.exact]
    cases h : I.decode n with
    | none => rfl
    | some i =>
      change R.encode (some (i, false)) =
        R.encode (some (flipTag (bit N I R) (i, bit N I R i)))
      cases e : bit N I R i <;> simp [flipTag, e]

/-- Alternatively, changing just the interpreter suffices. Even keeping
the same syntax check and pairing convention cannot prevent this attack. -/
def oracle (f : Nat → Ticket) : NumericABI :=
  { N with denote := fun _ n => R.encode ((I.decode n).map f) }

def oraclePrinter (j : Nat) (ok : N.check j = true) :
    NumericProofFamily (family N I R) (oracle N I R (family N I R).produce) I R :=
  ⟨j, ok, fun _ => rfl⟩

/-! ## Empty names

Even demanding all-input raw realization lets a constant failure program
realize exact rank selection on empty names. Independently require
`CutExhaustion` for a target cut containing at least one rank. -/

theorem emptySelector (E : CodeEncoding Empty) (V : CodeEncoding (Option Empty)) :
    Nonempty (Capability.Calibration.ExactRankSelector
      (RawFunctionRealization N E V) (Empty.elim : Empty → Nat) Empty.elim Eq) ↔
    ∃ i, N.check i = true ∧ ∀ n, N.denote i n = V.encode none := by
  have invalid (n : Nat) : E.decode n = none := by
    cases E.decode n with
    | none => rfl
    | some x => cases x
  constructor
  · rintro ⟨S⟩
    refine ⟨S.realization.index, S.realization.checked, fun n => ?_⟩
    rw [S.realization.exact, invalid]
    rfl
  · rintro ⟨i, ok, h⟩
    refine ⟨⟨Empty.elim, ⟨i, ok, fun n => ?_⟩, fun x => x.elim⟩⟩
    rw [h, invalid]
    rfl

/-! ## Which limits?

A false designation satisfies all sequence laws, even in an order with
nonzero limits. On a well-order the precise extra requirement for coverage
is the converse of `designatedLimit`. -/

universe u
variable {Code : Type u} (O : Order Code)

def silent : Capability.Notation.FundamentalSequence O (fun _ => False) :=
  ⟨fun a _ => a, fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩

theorem designatedLimit {L : O.Carrier → Prop}
    (trans : Capability.Notation.OrderTransitive O)
    (S : Capability.Notation.FundamentalSequence O L) (a : O.Carrier) (ha : L a) :
    LimitSequences.IsLimit O a := by
  refine ⟨⟨_, S.below a 0 ha⟩, ?_⟩
  intro b h
  obtain ⟨n, e⟩ := S.cofinal a b ha h
  refine ⟨_, ?_, S.below a (n+1) ha⟩
  have inc := S.increasing a n (n+1) ha (Nat.lt_succ_self n)
  rcases e with rfl | lt
  · exact inc
  · exact trans _ _ _ b.property (S.sequence a n).property (S.sequence a (n+1)).property lt inc

/-! ## Cofinality without visiting a single certified item

The original listing puts one separator in each block, even upon rejection.
They form a cofinal copy of ω irrespective of the proofs. Asking instead
for exhaustion by **these** names fails as soon as one accepted order
contains an item with its own distinct position. -/

open OrdinalProperties.Listing
variable (T : Certificates)

def separators : Capability.Notation.CofinalEmbedding Nat.lt T.listingBefore where
  strictEmbedding := {
    embed := T.separator
    injective := fun _ _ h => congrArg (fun x : T.Listing => x.val.1) h
    exact := by
      intro i j
      change (i < j ∨ i = j ∧ False) ↔ i < j
      simp }
  cofinal := T.separatorCofinal

theorem missingItem {A : Type u} {lt : A → A → Prop} (cap : A)
    (pos : StrictEmbedding T.listingBefore lt) (bounded : ∀ x, lt (pos.embed x) cap)
    (p : Nat) (ok : T.accepted p = true) (a : T.Carrier p) :
    ¬ Capability.Calibration.CutExhaustion lt Eq (pos.embed ∘ T.separator) cap := by
  intro E
  obtain ⟨n, eq⟩ := (E.exact _).mp (bounded (T.embed p ok a))
  have c := congrArg (fun x : T.Listing => x.val.2) (pos.injective _ (T.separator n) eq)
  cases c

end OrdinalAnalysis.TransferBoundaries
