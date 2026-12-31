import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostFiniteSum
import FiniteOrderCollapsing.Lazy.CostCanonical
set_option autoImplicit false
set_option maxHeartbeats 60000
open scoped Classical
namespace FiniteTrace.LazyFlat
open Aperture.Tier
open FiniteTrace.OperatorCertificate
open StructuralMajorant

def wordsOfLength (m : Nat) : Nat→List (List Nat)
  | 0=>[[]]
  | n+1=>(List.range (m+1)).flatMap fun a=>(wordsOfLength m n).map (a::·)

theorem wordInEnum (m : Nat) (w : List Nat) (h : ∀ a∈w,a≤m) :
    w∈wordsOfLength m w.length := by
  induction w with
  | nil=>simp [wordsOfLength]
  | cons a t ih=>
    simp only [List.length_cons,wordsOfLength,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by have := h a List.mem_cons_self;omega),
      List.mem_map.mpr ⟨t,ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)),rfl⟩⟩

def wordsUpTo (m n : Nat) : List (List Nat) :=
  (List.range (n+1)).flatMap (wordsOfLength m)

theorem wordInUpTo (m n : Nat) (w : List Nat) (hl : w.length≤n) (h : ∀ a∈w,a≤m) :
    w∈wordsUpTo m n := by
  exact List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (by omega),wordInEnum m w h⟩

theorem tyTokensBound (a : Ty) : ∀ i∈tyTokens a,i≤tySize a+5 := by
  induction a with
  | ground=>simp [tyTokens,tySize]
  | var i=>simp [tyTokens,tySize];omega
  | arr a b ia ib=>
    intro i h
    simp only [tyTokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|h)|h
    · simp [tySize]
    · have := ia i h;simp [tySize];omega
    · have := ib i h;simp [tySize];omega
  | all j a ih=>
    intro i h
    simp only [tyTokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl)|h
    · simp [tySize]
    · simp [tySize];omega
    · have := ih i h;simp [tySize];omega
  | app j f a ih=>
    intro i h
    simp only [tyTokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl)|h
    · simp [tySize]
    · simp [tySize];omega
    · simp [tySize];omega
    · have := ih i h;simp [tySize];omega

theorem certTokensBound (c : Cert) : ∀ i∈tokens c,i≤costSize c+5 := by
  induction c with
  | var i=>simp [tokens,costSize];omega
  | draw=>simp [tokens,costSize]
  | lam a b ih=>
    intro i h
    simp only [tokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|h)|h
    · simp [costSize]
    · have := tyTokensBound a i h;simp [costSize];omega
    · have := ih i h;simp [costSize];omega
  | app f x ih ix=>
    intro i h
    simp only [tokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|h)|h
    · simp [costSize]
    · have := ih i h;simp [costSize];omega
    · have := ix i h;simp [costSize];omega
  | gen j b ih=>
    intro i h
    simp only [tokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl)|h
    · simp [costSize]
    · simp [costSize];omega
    · have := ih i h;simp [costSize];omega
  | spec j a b ih=>
    intro i h
    simp only [tokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((rfl|rfl)|h)|h
    · simp [costSize]
    · simp [costSize];omega
    · have := tyTokensBound a i h;simp [costSize];omega
    · have := ih i h;simp [costSize];omega

def parseClosed (N : Nat) (w : List Nat) : Option Cert :=
  match parse N w with
  | some (c,[])=>if certWeight c≤N ∧ (infer 0 [] c).isSome then some c else none
  | _=>none

def rawRoster (N : Nat) : List Cert :=
  (wordsUpTo (N+5) (3*N)).filterMap (parseClosed N)

theorem rosterSound (N : Nat) {c : Cert} (h : c∈rawRoster N) :
    certWeight c≤N ∧ FiniteOrderAnalysis.HenkinCostAccessibility.Accepted0 c := by
  obtain ⟨w,hw,hc⟩:=List.mem_filterMap.mp h
  unfold parseClosed at hc
  split at hc
  · rename_i e he
    split at hc
    · rename_i d hd
      simp at hc;subst e
      exact ⟨hd.1,Option.isSome_iff_exists.mp hd.2⟩
    · contradiction
  · contradiction

theorem rosterComplete (N : Nat) {c : Cert} (h : certWeight c≤N)
    (hc : FiniteOrderAnalysis.HenkinCostAccessibility.Accepted0 c) : c∈rawRoster N := by
  apply List.mem_filterMap.mpr
  refine ⟨tokens c,?_,?_⟩
  · apply wordInUpTo
    · exact Nat.le_trans (tokensLength c) (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_left _ _) h))
    · intro i hi
      have hh:=certTokensBound c i hi
      have hs:=Nat.le_trans (Nat.le_max_left (costSize c) (actualGrade c)) h
      omega
  · unfold parseClosed
    have hs:=Nat.le_trans (Nat.le_max_left (costSize c) (actualGrade c)) h
    have hr:=roundtrip c [] N hs
    rw [List.append_nil] at hr
    obtain ⟨a,ha⟩:=hc
    simp [hr,h,ha]

#print axioms rosterComplete
end FiniteTrace.LazyFlat

namespace FiniteTrace.LazyFlat
open FiniteTrace.OperatorCertificate StructuralMajorant

theorem tokensCmpOfLex {l k : List Nat} (h : List.Lex (·<·) l k) : pathCmp l k=.lt := by
  induction h with
  | nil=>rfl
  | rel h=>simp [pathCmp,Nat.compare_eq_lt.mpr h]
  | cons h ih=>simp [pathCmp,ih]

theorem operatorIrrefl (c : Cert) : ¬operatorLT c c := by
  rintro (h|⟨_,h⟩)
  · exact Nat.lt_irrefl _ h
  · exact List.lex_irrefl Nat.lt_irrefl _ (tokenCmpStrict _ _ h)

theorem operatorTrans {a b c : Cert} (h : operatorLT a b) (g : operatorLT b c) : operatorLT a c := by
  rcases h with h|⟨e,h⟩ <;> rcases g with g|⟨f,g⟩
  · exact .inl (Nat.lt_trans h g)
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ g)
  · exact .inr ⟨e.trans f,tokensCmpOfLex (List.lex_trans Nat.lt_trans (tokenCmpStrict _ _ h) (tokenCmpStrict _ _ g))⟩

theorem tokenTrichotomy (l k : List Nat) : pathCmp l k=.lt ∨ l=k ∨ pathCmp k l=.lt := by
  induction l generalizing k with
  | nil=>cases k <;> simp [pathCmp]
  | cons a l ih=>
    cases k with
    | nil=>exact .inr (.inr rfl)
    | cons b k=>
      rcases Nat.lt_trichotomy a b with lt|e|gt
      · exact .inl (by simp [pathCmp,Nat.compare_eq_lt.mpr lt])
      · subst b
        rcases ih k with h|e|h
        · exact .inl (by simp [pathCmp,h])
        · exact .inr (.inl (e ▸ rfl))
        · exact .inr (.inr (by simp [pathCmp,h]))
      · exact .inr (.inr (by simp [pathCmp,Nat.compare_eq_lt.mpr gt]))

theorem operatorTrichotomy (a b : Cert) : operatorLT a b ∨ a=b ∨ operatorLT b a := by
  rcases Nat.lt_trichotomy (certWeight a) (certWeight b) with lt|e|gt
  · exact .inl (.inl lt)
  · rcases tokenTrichotomy (tokens a) (tokens b) with h|f|h
    · exact .inl (.inr ⟨e,h⟩)
    · exact .inr (.inl (tokensInjective f))
    · exact .inr (.inr (.inr ⟨e.symm,h⟩))
  · exact .inr (.inr (.inl gt))

instance (a b : Cert) : Decidable (operatorLT a b) := by unfold operatorLT;infer_instance

def operatorLEB (a b : Cert) : Bool := decide (operatorLT a b ∨ a=b)

theorem operatorLEBIff (a b : Cert) : operatorLEB a b=true ↔ operatorLT a b∨a=b := by simp [operatorLEB]

theorem operatorLEBTrans (a b c : Cert) (h : operatorLEB a b=true) (g : operatorLEB b c=true) :
    operatorLEB a c=true := by
  apply (operatorLEBIff a c).mpr
  rcases (operatorLEBIff a b).mp h with h|e <;> rcases (operatorLEBIff b c).mp g with g|f
  · exact .inl (operatorTrans h g)
  · exact .inl (f ▸ h)
  · exact .inl (e.symm ▸ g)
  · exact .inr (e.trans f)

theorem operatorLEBTotal (a b : Cert) : (operatorLEB a b || operatorLEB b a)=true := by
  simp only [Bool.or_eq_true,operatorLEBIff]
  rcases operatorTrichotomy a b with h|e|h
  · exact .inl (.inl h)
  · exact .inl (.inr e)
  · exact .inr (.inl h)

def sortedRoster (N : Nat) := (rawRoster N).mergeSort operatorLEB

theorem sortedRosterPairwise (N : Nat) : (sortedRoster N).Pairwise (fun a b=>operatorLT a b∨a=b) :=
  (List.pairwise_mergeSort operatorLEBTrans operatorLEBTotal (rawRoster N)).imp
    (fun {a b} h=>(operatorLEBIff a b).mp h)

theorem sortedRosterSound (N : Nat) {c : Cert} (h : c∈sortedRoster N) :
    certWeight c≤N ∧ FiniteOrderAnalysis.HenkinCostAccessibility.Accepted0 c :=
  rosterSound N ((List.mergeSort_perm _ _).mem_iff.mp h)

theorem sortedRosterComplete (N : Nat) {c : Cert} (h : certWeight c≤N)
    (hc : FiniteOrderAnalysis.HenkinCostAccessibility.Accepted0 c) : c∈sortedRoster N :=
  (List.mergeSort_perm _ _).mem_iff.mpr (rosterComplete N h hc)

#print axioms sortedRosterComplete
#print axioms sortedRosterPairwise
end FiniteTrace.LazyFlat
