import OrdinalAnalysisAdaptersBuchholzMathlib436.TermInterpretation
import OrdinalAnalysisAdaptersBuchholzMathlib436.Horizon
import OrdinalAnalysisAdaptersBuchholzMathlib436.UExactMarker
import ParameterFreeReaders.BuchholzRelativeOrder
import ParameterFreeReaders.BuchholzUCollapse
set_option autoImplicit false
universe u
namespace ClassicalBuchholz.RelativeInterpretation
open Ordinal Order ClassicalBuchholz ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal
variable {X : Type u} {r : X→X→Prop}
noncomputable section

structure LowEmbedding (X : Type u) (r : X→X→Prop) where
  shift : Nat
  val : X→Ord
  principal : ∀ x, Principal (val x)
  below : ∀ x, val x<marker (shift+1)
  strict : ∀ x y,r x y→val x<val y

variable (m : Nat) (L : LowEmbedding X r)
def relValue : Word X→Ord
  | .zero=>0
  | .atom x t=>L.val x+relValue t
  | .pos i a t=>psi (L.shift+m) (L.shift+i) (relValue a)+relValue t

def relValues : Word X→List Ord
  | .zero=>[]
  | .atom x t=>L.val x::relValues t
  | .pos i a t=>psi (L.shift+m) (L.shift+i) (relValue m L a)::relValues t

theorem relValueWord (t : Word X) : wordValue (relValues m L t)=relValue m L t := by
  induction t <;> simp_all [relValues,relValue]

def RelNormal : Word X→Prop
  | .zero=>True
  | .atom x t=>RelNormal t ∧ ∀ p∈relValues m L t,p≤L.val x
  | .pos i a t => (0 < i ∧ i ≤ m) ∧ RelNormal a ∧ RelNormal t ∧
      relValue m L a∈C (L.shift+m) (relValue m L a) (L.shift+i) ∧ ∀ p∈relValues m L t,p≤psi (L.shift+m) (L.shift+i) (relValue m L a)

theorem relNormalWord {t : Word X} (h : RelNormal m L t) : NormalWord (relValues m L t) := by
  induction t with
  | zero=>exact ⟨List.Pairwise.nil,by simp [relValues]⟩
  | atom x t it=>exact normal_cons (L.principal x) (it h.1) h.2
  | pos i a t ia it=>exact normal_cons (psi_principal _ _ _) (it h.2.2.1) h.2.2.2.2

theorem relNonzero {t : Word X} (h : RelNormal m L t) (ht : t≠.zero) : 0<relValue m L t := by
  rw [←relValueWord]
  cases t with
  | zero=>exact (ht rfl).elim
  | atom=>exact normal_nonzero (relNormalWord m L h)
  | pos=>exact normal_nonzero (relNormalWord m L h)

theorem headDominance {a b : Word X} (ha : RelNormal m L a) (hb : RelNormal m L b)
    {p q : Ord} {as bs : List Ord} (ea : relValues m L a=p::as)
    (eb : relValues m L b=q::bs) (h : p<q) :
    relValue m L a<relValue m L b := by
  have hn := relNormalWord m L ha
  have hm := relNormalWord m L hb
  rw [ea] at hn;rw [eb] at hm
  rw [←relValueWord,←relValueWord,ea,eb]
  exact (normal_head_lt hn (normal_head hm) h).trans_le (component_le_value (by simp))

theorem relSemanticLT {a b : Word X} (ha : RelNormal m L a) (hb : RelNormal m L b)
    (h : Before r a b) : relValue m L a<relValue m L b := by
  induction h with
  | zeroAtom=>exact relNonzero m L hb (by intro h;cases h)
  | zeroPos=>exact relNonzero m L hb (by intro h;cases h)
  | atom h=>exact headDominance m L ha hb rfl rfl (L.strict _ _ h)
  | atomTail h ih=>exact (isNormal_add_right _).strictMono (ih ha.1 hb.1)
  | atomPos=>
    exact headDominance m L ha hb rfl rfl
      ((L.below _).trans_le ((marker_mono (show L.shift+1≤_ by have h:=hb.1.1;omega)).trans (marker_le_psi _ _ _)))
  | index h=>
    exact headDominance m L ha hb rfl rfl
      ((psi_lt_marker _ _ _).trans_le ((marker_mono (show _+1≤_ by omega)).trans (marker_le_psi _ _ _)))
  | arg h ih=>
    exact headDominance m L ha hb rfl rfl (psi_strict (Nat.add_le_add_left ha.1.2 L.shift) (ih ha.2.1 hb.2.1) ha.2.2.2.1)
  | tail h ih=>
    exact (isNormal_add_right _).strictMono (ih ha.2.2.1 hb.2.2.1)

theorem relCValueIff {t : Word X} (h : RelNormal m L t) (v : Nat) (hv : 0<v) (a : Ord) :
    relValue m L t∈C (L.shift+m) a (L.shift+v) ↔ ∀ u∈gen v t,relValue m L u<a := by
  induction t with
  | zero=>exact ⟨fun _=>by simp [gen],fun _=>C_zero _ _ _⟩
  | atom x t it=>
    have hh := C_cons_iff (m:=L.shift+m) (v:=L.shift+v) (a:=a) (relNormalWord m L h)
    change wordValue (L.val x::relValues m L t)∈C (L.shift+m) a (L.shift+v) ↔ _ at hh
    simp only [wordValue_cons,relValueWord] at hh
    rw [relValue,hh,it h.1]
    have hb : L.val x∈C (L.shift+m) a (L.shift+v) := C_base ((L.below x).trans_le (marker_mono (show L.shift+1≤L.shift+v by omega)))
    simp [gen,hb]
  | pos i t u it iu=>
    have hh := C_cons_iff (m:=L.shift+m) (v:=L.shift+v) (a:=a) (relNormalWord m L h)
    change wordValue (psi (L.shift+m) (L.shift+i) (relValue m L t)::relValues m L u)∈C (L.shift+m) a (L.shift+v) ↔ _ at hh
    simp only [wordValue_cons,relValueWord] at hh
    rw [relValue,hh,psi_mem_iff (Nat.add_le_add_left h.1.2 L.shift) h.2.2.2.1,it h.2.1,iu h.2.2.1]
    by_cases hi:i<v
    · simp [gen,hi]
    · simp [gen,hi,List.mem_append,List.mem_cons]
      constructor
      · rintro ⟨⟨ht,hG⟩,hr⟩
        refine ⟨ht,?_⟩
        intro z hz
        rcases hz with h|h
        · exact hG _ h
        · exact hr _ h
      · rintro ⟨ht,h⟩
        exact ⟨⟨ht,fun z hz=>h _ (.inl hz)⟩,fun z hz=>h _ (.inr hz)⟩

theorem relGenNormal {t : Word X} (h : RelNormal m L t) (v : Nat) {u : Word X} (hu : u∈gen v t) :
    RelNormal m L u := by
  induction t with
  | zero=>simp [gen] at hu
  | atom x t it=>exact it h.1 hu
  | pos i a t ia it=>
    simp only [gen,List.mem_append] at hu
    rcases hu with ha|ht
    · by_cases hi:i<v
      · simp [hi] at ha
      · simp [hi] at ha
        rcases ha with rfl|ha
        · exact h.2.1
        · exact ia h.2.1 ha
    · exact it h.2.2.1 ht

#print axioms relSemanticLT
#print axioms relCValueIff
end
end ClassicalBuchholz.RelativeInterpretation
