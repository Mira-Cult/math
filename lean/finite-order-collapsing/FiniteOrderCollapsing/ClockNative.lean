import CollapsingOrdinals.StagedBH
import GradedClocks.Numerical

/-! Clock-native history collapse (Article 4, Section 7).
No source program or typing certificate is used in the trace or marker.
This file verifies the canonical history image and its literal local descent,
not the object-PRA compiler or the well-foundedness calibration.
-/
namespace FiniteTrace.ClockNative

open StagedBH
open Aperture.KB (pack unpack)
open Aperture.Code (constant)

inductive Trace where
  | history (grade width : Nat) (incidence : List (List Nat))
  | endpoint (grade width : Nat)
  deriving Repr

def Trace.grade : Trace → Nat
  | .history g _ _ | .endpoint g _ => g

def Trace.width : Trace → Nat
  | .history _ d _ | .endpoint _ d => d

def Trace.weight (t : Trace) := t.grade + t.width

def maxDigit : List Nat → Nat
  | [] => 0
  | a::w => max a (maxDigit w)

theorem digit_le (w : List Nat) : ∀ a ∈ w, a ≤ maxDigit w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    intro a ha
    cases List.mem_cons.mp ha with
    | inl e => subst a; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih a h) (Nat.le_max_right _ _)

theorem belowMax_covered (w : List Nat) (i : Nat) (hi : i < maxDigit w) :
    ∃ a ∈ w, i < a := by
  induction w with
  | nil => simp [maxDigit] at hi
  | cons b w ih =>
    have hs : i < b ∨ i < maxDigit w := by
      simp only [maxDigit] at hi
      omega
    rcases hs with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨a, ha, h'⟩ := ih h
      exact ⟨a, by simp [ha], h'⟩

def lists (w : List Nat) := w.map List.range

def accepted (g d : Nat) (w : List Nat) : Bool :=
  Aperture.Code.unary
    (Aperture.Graded.Wide.Dynamic.accept (constant g) (constant d) (constant (pack w))) 0 == 1

theorem accepted_exact (g d : Nat) (w : List Nat) :
    accepted g d w = Aperture.KB.valid (Aperture.Graded.cap g d true) w := by
  unfold accepted
  rw [Aperture.Graded.Wide.Dynamic.acceptSpec]
  simp only [Aperture.Code.constEq, Aperture.KB.unpack_pack]
  cases Aperture.KB.valid (Aperture.Graded.cap g d true) w <;> rfl

def incidenceOK (n : Nat) (w : List (List Nat)) : Bool :=
  w.all (fun u => strictNat u && u.all (· < n)) &&
    (List.range n).all (fun i => w.any (fun u => u.contains i))

theorem strict_range (n : Nat) : strictNat (List.range n) = true := by
  have aux : ∀ xs : List Nat, xs.Pairwise (· < ·) → strictNat xs = true := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons a xs ih =>
      intro h
      cases xs with
      | nil => rfl
      | cons b xs =>
        rw [strictNat, Bool.and_eq_true]
        obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
        exact ⟨by simp [natCmp_lt (h₁ b (by simp))], ih h₂⟩
  exact aux _ List.pairwise_lt_range

theorem canonical_incidence (w : List Nat) : incidenceOK (maxDigit w) (lists w) = true := by
  simp only [incidenceOK, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    refine ⟨strict_range a, ?_⟩
    intro i hi
    exact decide_eq_true (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (digit_le w a ha))
  · intro i hi
    obtain ⟨a, ha, h⟩ := belowMax_covered w i (List.mem_range.mp hi)
    rw [List.any_eq_true]
    exact ⟨List.range a, List.mem_map.mpr ⟨a,ha,rfl⟩, by simp [List.mem_range,h]⟩

def lexCmp (cross : Nat → Nat → Ordering) : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | a::as, b::bs => if cross a b = .eq then lexCmp cross as bs else cross a b

def listCmp (cross : Nat → Nat → Ordering) (a b : List Nat) : Ordering :=
  match natCmp a.length b.length with
  | .eq => lexCmp cross a b
  | s => s

def historyCmp (cross : Nat → Nat → Ordering) : List (List Nat) → List (List Nat) → Ordering
  | [], [] => .eq
  | [], _::_ => .gt
  | _::_, [] => .lt
  | a::as, b::bs => if listCmp cross a b = .eq then historyCmp cross as bs else listCmp cross a b

def traceCmp (t u : Trace) (cross : Nat → Nat → Ordering) : Ordering :=
  match natCmp t.weight u.weight with
  | .eq =>
    match natCmp t.grade u.grade with
    | .eq =>
      match t,u with
      | .history _ _ w, .history _ _ v => historyCmp cross w v
      | .history .., .endpoint .. => .lt
      | .endpoint .., .history .. => .gt
      | .endpoint .., .endpoint .. => .eq
    | o => o
  | o => o

def traceLegal (cutoff : Nat) (_stage : Nat) (t : Trace) (n : Nat) : Bool :=
  (t.weight ≤ cutoff) && match t with
    | .history g d w => incidenceOK n w && accepted g d (w.map List.length)
    | .endpoint .. => n == 0

def spec : TraceSpec Trace := ⟨traceLegal, traceCmp⟩

def mark (g d : Nat) (w : List Nat) : Term Trace :=
  .psi 0 (.history g d (lists w)) (omegaSupports 0 (List.range (maxDigit w)))

def endpoint (g d : Nat) : Term Trace := .psi 0 (.endpoint g d) []

theorem mark_legal (g d cutoff : Nat) (w : List Nat)
    (hc : g+d ≤ cutoff) (hw : accepted g d w = true) :
    legal spec cutoff (mark g d w) = true := by
  unfold mark
  rw [sourceImageLegal]
  have hl : (lists w).map List.length = w := by
    simp [lists, List.map_map, Function.comp_def]
  simp [spec,traceLegal,Trace.weight,Trace.grade,Trace.width,hl,
    strict_range,canonical_incidence,hw,hc]

theorem endpoint_legal (g d cutoff : Nat) (hc : g+d ≤ cutoff) :
    legal spec cutoff (endpoint g d) = true := by
  change legal spec cutoff (.psi 0 (.endpoint g d) (omegaSupports 0 [])) = true
  rw [sourceImageLegal]
  simp [spec,traceLegal,Trace.weight,Trace.grade,Trace.width,hc,strictNat]

theorem mark_below_endpoint (g d : Nat) (w : List Nat) :
    compare spec (mark g d w) (endpoint g d) = .lt := by
  change compare spec (.psi 0 (.history g d (lists w)) (omegaSupports 0 _))
    (.psi 0 (.endpoint g d) (omegaSupports 0 [])) = .lt
  rw [sourceImageCompare]
  simp [spec,traceCmp,Trace.weight,Trace.grade,Trace.width]

def wordCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _::_ => .gt
  | _::_, [] => .lt
  | a::as, b::bs => if natCmp a b = .eq then wordCmp as bs else natCmp a b

theorem range_same (m n a : Nat) (hm : a ≤ m) (hn : a ≤ n) :
    lexCmp (indexCmp (List.range m) (List.range n)) (List.range a) (List.range a) = .eq := by
  have aux : ∀ u : List Nat, (∀ i ∈ u, i < m ∧ i < n) →
      lexCmp (indexCmp (List.range m) (List.range n)) u u = .eq := by
    intro u
    induction u with
    | nil => intros; rfl
    | cons i u ih =>
      intro h
      obtain ⟨h₁,h₂⟩ := h i (by simp)
      have ec : indexCmp (List.range m) (List.range n) i i = .eq := by
        simp [indexCmp,List.getElem?_range h₁,List.getElem?_range h₂]
      simp [lexCmp,ec,ih (fun j hj => h j (by simp [hj]))]
  exact aux _ (fun i hi => ⟨Nat.lt_of_lt_of_le (List.mem_range.mp hi) hm,
    Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn⟩)

theorem canonical_compare (m n : Nat) (u v : List Nat)
    (hm : ∀ a ∈ u, a ≤ m) (hn : ∀ a ∈ v, a ≤ n) :
    historyCmp (indexCmp (List.range m) (List.range n)) (lists u) (lists v) =
      wordCmp u v := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h₁ : ∀ i ∈ u, i ≤ m := fun i hi => hm i (by simp [hi])
      have h₂ : ∀ i ∈ v, i ≤ n := fun i hi => hn i (by simp [hi])
      have hcmp : natCmp a b = .eq → a = b := by
        unfold natCmp compareOfLessAndEq
        split <;> simp_all
      cases hc : natCmp a b with
      | lt => simp [lists,historyCmp,listCmp,wordCmp,hc]
      | eq =>
        obtain rfl := hcmp hc
        have he := range_same m n a (hm a (by simp)) (hn a (by simp))
        simp only [lists,List.map_cons,historyCmp,listCmp,List.length_range,natCmp_same,
          he,ite_true,wordCmp]
        exact ih v h₁ h₂
      | gt => simp [lists,historyCmp,listCmp,wordCmp,hc]

theorem mark_compare (g d : Nat) (u v : List Nat) :
    compare spec (mark g d u) (mark g d v) = wordCmp u v := by
  unfold mark
  rw [sourceImageCompare]
  simp only [spec,traceCmp,Trace.weight,Trace.grade,Trace.width,natCmp_same]
  exact canonical_compare _ _ u v (digit_le u) (digit_le v)

theorem extension_first (w : List Nat) (a : Nat) :
    wordCmp (w ++ [a]) w = .lt := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [wordCmp,ih]

theorem physical_step (g d : Nat) (w : List Nat) (a : Nat) :
    compare spec (mark g d (w ++ [a])) (mark g d w) = .lt := by
  rw [mark_compare,extension_first]


theorem wordCmp_lt_iff (u v : List Nat) :
    wordCmp u v = .lt ↔ Aperture.KB.before u v = true := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordCmp,Aperture.KB.before]
  | cons a u ih =>
    cases v with
    | nil => simp [wordCmp,Aperture.KB.before]
    | cons b v =>
      rcases Nat.lt_trichotomy a b with h | rfl | h
      · simp [wordCmp,Aperture.KB.before,natCmp_lt h,h]
      · simpa [wordCmp,Aperture.KB.before] using ih v
      · have hn : ¬ a < b := by omega
        have he : a ≠ b := by omega
        simp [wordCmp,Aperture.KB.before,natCmp_gt h,hn,he]

theorem mark_order_exact (g d : Nat) (u v : List Nat) :
    compare spec (mark g d u) (mark g d v) = .lt ↔ Aperture.KB.before u v = true := by
  rw [mark_compare,wordCmp_lt_iff]

theorem mark_valid_exact (g d cutoff : Nat) (w : List Nat) :
    legal spec cutoff (mark g d w) = ((g+d ≤ cutoff) && accepted g d w) := by
  unfold mark
  rw [sourceImageLegal]
  have hl : (lists w).map List.length = w := by
    simp [lists, List.map_map, Function.comp_def]
  simp [spec,traceLegal,Trace.weight,Trace.grade,Trace.width,hl,
    strict_range,canonical_incidence]
  rfl

theorem legal_physical_step {g d cutoff : Nat} {w : List Nat} {a : Nat}
    (hc : g+d ≤ cutoff)
    (hw : Aperture.KB.valid (Aperture.Graded.cap g d true) w = true)
    (hnext : Aperture.KB.valid (Aperture.Graded.cap g d true) (w ++ [a]) = true) :
    legal spec cutoff (mark g d w) = true ∧
    legal spec cutoff (mark g d (w ++ [a])) = true ∧
    compare spec (mark g d (w ++ [a])) (mark g d w) = .lt ∧
    compare spec (mark g d (w ++ [a])) (endpoint g d) = .lt := by
  rw [← accepted_exact] at hw hnext
  exact ⟨mark_legal g d cutoff w hc hw, mark_legal g d cutoff _ hc hnext,
    physical_step g d w a, mark_below_endpoint g d _⟩

end FiniteTrace.ClockNative

#print axioms FiniteTrace.ClockNative.mark_legal
#print axioms FiniteTrace.ClockNative.endpoint_legal
#print axioms FiniteTrace.ClockNative.mark_below_endpoint
#print axioms FiniteTrace.ClockNative.mark_compare
#print axioms FiniteTrace.ClockNative.physical_step

#print axioms FiniteTrace.ClockNative.mark_order_exact
#print axioms FiniteTrace.ClockNative.mark_valid_exact
#print axioms FiniteTrace.ClockNative.legal_physical_step
