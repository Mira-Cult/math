import Mathlib.SetTheory.Ordinal.Exponential
import GradedClocks.Internal.ApertureCompare

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersReadingFiniteOrder436.WordOrdinal
open Ordinal

noncomputable section

/-- Evaluation of a fixed-length digit list, with leading zeros allowed. -/
def digits : List Nat→Ordinal.{0}
  | [] => 0
  | a::w => omega0^(w.length : Ordinal.{0})*a + digits w

/-- A nonempty list receives a nonzero leading coefficient. This
identifies length-first words with the finite CNF vectors. -/
def value : List Nat→Ordinal.{0}
  | [] => 0
  | a::w => digits ((a+1)::w)

theorem digitsBound (w : List Nat) : digits w < omega0^(w.length : Ordinal.{0}) := by
  induction w with
  | nil => simp [digits]
  | cons a w ih =>
    change omega0^(w.length : Ordinal.{0})*a+digits w < omega0^((w.length+1 : Nat) : Ordinal.{0})
    rw [Nat.cast_succ,opow_add_one]
    calc
      _ < omega0^(w.length : Ordinal.{0})*a+omega0^(w.length : Ordinal.{0}) := add_lt_add_right ih _
      _ = omega0^(w.length : Ordinal.{0})*((a : Ordinal.{0})+1) := by rw [mul_add,mul_one]
      _ < _ := mul_lt_mul_of_pos_left (by simpa using natCast_lt_omega0 (a+1)) (opow_pos _ omega0_pos)

theorem valueBound (w : List Nat) : value w<omega0^(w.length : Ordinal.{0}) := by
  cases w with
  | nil => simp [value]
  | cons a w =>
    exact digitsBound ((a+1)::w)

theorem valueLower (a : Nat) (w : List Nat) :
    omega0^(w.length : Ordinal.{0}) ≤ value (a::w) := by
  change omega0^(w.length : Ordinal.{0})≤omega0^(w.length : Ordinal.{0})*(↑(a+1) : Ordinal.{0})+digits w
  have h : (1 : Ordinal.{0})≤↑(a+1) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le a)
  calc
    _ = omega0^(w.length : Ordinal.{0})*1 := by simp
    _ ≤ omega0^(w.length : Ordinal.{0})*(↑(a+1) : Ordinal.{0}) := mul_le_mul_right h _
    _ ≤ _ := le_self_add

theorem shorter (a b : List Nat) (h : a.length<b.length) : value a<value b := by
  cases b with
  | nil => simp at h
  | cons i b =>
    have l : (a.length : Ordinal.{0}) ≤ (b.length : Ordinal.{0}) := by
      have h' : a.length≤b.length := by simpa using h
      exact_mod_cast h'
    exact (valueBound a).trans_le ((opow_le_opow_right omega0_pos l).trans (valueLower i b))

theorem headLt (a b : Nat) (u v : List Nat) (len : u.length=v.length) (h : a<b) :
    digits (a::u)<digits (b::v) := by
  simp only [digits,len]
  calc
    _ < omega0^(v.length : Ordinal.{0})*a+omega0^(v.length : Ordinal.{0}) :=
      add_lt_add_right (by simpa only [len] using digitsBound u) _
    _ = omega0^(v.length : Ordinal.{0})*((a : Ordinal.{0})+1) := by rw [mul_add,mul_one]
    _ ≤ omega0^(v.length : Ordinal.{0})*b := mul_le_mul_right (by
      exact_mod_cast (Nat.succ_le_of_lt h)) _
    _ ≤ _ := le_self_add

theorem digitsCompare (a b : List Nat) (len : a.length=b.length) :
    Aperture.KB.before a b=true ↔ digits a<digits b := by
  induction a generalizing b with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp len.symm
    subst b
    simp [Aperture.KB.before,digits]
  | cons a u ih =>
    cases b with
    | nil => simp at len
    | cons b v =>
      have eq : u.length=v.length := by simpa using len
      rcases Nat.lt_trichotomy a b with lt|same|gt
      · simp [Aperture.KB.before,lt,headLt a b u v eq lt]
      · subst b
        simp only [Aperture.KB.before,Nat.lt_irrefl,decide_false,beq_self_eq_true,Bool.false_or,Bool.true_and]
        rw [ih v eq]
        simp only [digits,eq,add_lt_add_iff_left]
      · have ne : a≠b := gt.ne'
        simp [Aperture.KB.before,ne,not_lt_of_ge gt.le,not_lt_of_ge (headLt b a v u eq.symm gt).le]

theorem equalLengthCompare (a b : List Nat) (len : a.length=b.length) :
    Aperture.KB.before a b=true ↔ value a<value b := by
  cases a with
  | nil =>
    have e : b=[] := List.length_eq_zero_iff.mp len.symm
    subst b
    simp [Aperture.KB.before,value]
  | cons i u =>
    cases b with
    | nil => simp at len
    | cons j v =>
      rw [show value (i::u)=digits ((i+1)::u) from rfl,show value (j::v)=digits ((j+1)::v) from rfl,
        ←digitsCompare _ _ (by simpa using len)]
      simp [Aperture.KB.before]

def wordLess (a b : List Nat) : Prop :=
  a.length<b.length ∨ a.length=b.length ∧ Aperture.KB.before a b=true

theorem valueCompare (a b : List Nat) : wordLess a b ↔ value a<value b := by
  rcases Nat.lt_trichotomy a.length b.length with lt|eq|gt
  · simp [wordLess,lt,shorter a b lt]
  · simpa [wordLess,eq] using equalLengthCompare a b eq
  · simp [wordLess,gt.ne',not_lt_of_ge gt.le,not_lt_of_ge (shorter b a gt).le]

theorem valueInjective : Function.Injective value := by
  intro a b eq
  by_contra ne
  rcases Aperture.KB.linear a b with e|lt|gt
  · exact ne e
  · rcases Nat.lt_trichotomy a.length b.length with h|h|h
    · exact (shorter a b h).ne eq
    · exact ((equalLengthCompare a b h).mp lt).ne eq
    · exact (shorter b a h).ne eq.symm
  · rcases Nat.lt_trichotomy a.length b.length with h|h|h
    · exact (shorter a b h).ne eq
    · exact ((equalLengthCompare b a h.symm).mp gt).ne eq.symm
    · exact (shorter b a h).ne eq.symm

theorem digitsSurj : ∀ (n : Nat) (o : Ordinal.{0}), o<omega0^(n : Ordinal.{0}) →
    ∃ w : List Nat, w.length=n ∧ digits w=o := by
  intro n
  induction n with
  | zero =>
    intro o h
    refine ⟨[],rfl,?_⟩
    have eq : o=0 := by simpa using h
    exact eq.symm
  | succ n ih =>
    intro o h
    let p := omega0^(n : Ordinal.{0})
    have pp : p>0 := opow_pos _ omega0_pos
    have h' : o<p*omega0 := by simpa [p,Nat.cast_succ,opow_add_one] using h
    have q : o/p<omega0 := (lt_mul_iff_div_lt pp.ne').mp h'
    obtain ⟨a,ha⟩ := lt_omega0.mp q
    obtain ⟨w,len,hw⟩ := ih (o%p) (mod_lt _ pp.ne')
    refine ⟨a::w,by simp [len],?_⟩
    simp only [digits,len,hw,←ha]
    exact div_add_mod o p

theorem valueSurj (o : Ordinal.{0}) (h : o<omega0^omega0) : ∃ w,value w=o := by
  by_cases hz : o=0
  · exact ⟨[],hz.symm⟩
  have lg : log omega0 o<omega0 := (lt_opow_iff_log_lt one_lt_omega0 hz).mp h
  obtain ⟨n,hn⟩ := lt_omega0.mp lg
  let p := omega0^(n : Ordinal.{0})
  have pp : 0<p := opow_pos _ omega0_pos
  have low : p≤o := by dsimp [p]; rw [←hn]; exact opow_log_le_self omega0 hz
  have high : o<p*omega0 := by dsimp [p]; rw [←hn,←opow_add_one,←Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 o
  have q : o/p<omega0 := (lt_mul_iff_div_lt pp.ne').mp high
  obtain ⟨a,ha⟩ := lt_omega0.mp q
  have one : 1≤o/p := (mul_le_iff_le_div pp.ne').mp (by simpa using low)
  have ap : 0<a := by rw [ha] at one; exact_mod_cast one
  obtain ⟨w,len,hw⟩ := digitsSurj n (o%p) (mod_lt _ pp.ne')
  refine ⟨(a-1)::w,?_⟩
  unfold value
  simp only [digits,len,hw,show a-1+1=a by omega,←ha]
  exact div_add_mod o p

theorem valueLtOmega (w : List Nat) : value w<omega0^omega0 :=
  (valueBound w).trans_le (opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le)

def iso : wordLess ≃r ((· < ·) : Set.Iio (omega0^omega0 : Ordinal.{0})→Set.Iio (omega0^omega0 : Ordinal.{0})→Prop) := by
  refine ⟨Equiv.ofBijective (fun w=>⟨value w,valueLtOmega w⟩) ⟨?_,?_⟩,?_⟩
  · exact fun u v e=>valueInjective (congrArg Subtype.val e)
  · intro a
    obtain ⟨w,e⟩ := valueSurj a.val a.property
    exact ⟨w,Subtype.ext e⟩
  · intro a b
    change value a<value b ↔ wordLess a b
    exact (valueCompare a b).symm

def numericOrder : Nat→Nat→Prop := fun a b=>wordLess (Aperture.KB.unpack a) (Aperture.KB.unpack b)

def numericIso : numericOrder ≃r wordLess :=
  ⟨⟨Aperture.KB.unpack,Aperture.KB.pack,Aperture.KB.pack_unpack,Aperture.KB.unpack_pack⟩,by rfl⟩

def ordinalIso := numericIso.trans iso

instance numericWO : IsWellOrder Nat numericOrder := ordinalIso.toRelEmbedding.isWellOrder

theorem numericType : Ordinal.type numericOrder=omega0^omega0 := by
  simpa using ordinalIso.ordinal_lift_type_eq

#print axioms numericType
end
end OrdinalAnalysisAdaptersReadingFiniteOrder436.WordOrdinal
