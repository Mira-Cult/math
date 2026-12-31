import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostFiniteRoster
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open FiniteTrace.OperatorCertificate StructuralMajorant

def AcceptedAt (g : Nat) (c : Cert) := ∃ a,infer g [] c=some a

def parseClosedAt (g N : Nat) (w : List Nat) : Option Cert :=
  match parse N w with
  | some (c,[])=>if certWeight c≤N ∧ (infer g [] c).isSome then some c else none
  | _=>none

def rawRosterAt (g N : Nat) : List Cert :=
  (wordsUpTo (N+5) (3*N)).filterMap (parseClosedAt g N)

theorem rosterSoundAt (g N : Nat) {c : Cert} (h : c∈rawRosterAt g N) :
    certWeight c≤N ∧ AcceptedAt g c := by
  obtain ⟨w,hw,hc⟩:=List.mem_filterMap.mp h
  unfold parseClosedAt at hc
  split at hc
  · rename_i e he
    split at hc
    · rename_i d hd
      simp at hc;subst e
      exact ⟨hd.1,Option.isSome_iff_exists.mp hd.2⟩
    · contradiction
  · contradiction

theorem rosterCompleteAt (g N : Nat) {c : Cert} (h : certWeight c≤N)
    (hc : AcceptedAt g c) : c∈rawRosterAt g N := by
  apply List.mem_filterMap.mpr
  refine ⟨tokens c,?_,?_⟩
  · apply wordInUpTo
    · exact Nat.le_trans (tokensLength c) (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_max_left _ _) h))
    · intro i hi
      have hh:=certTokensBound c i hi
      have hs:=Nat.le_trans (Nat.le_max_left (costSize c) (actualGrade c)) h
      omega
  · unfold parseClosedAt
    have hs:=Nat.le_trans (Nat.le_max_left (costSize c) (actualGrade c)) h
    have hr:=roundtrip c [] N hs
    rw [List.append_nil] at hr
    obtain ⟨a,ha⟩:=hc
    simp [hr,h,ha]

def sortedRosterAt (g N : Nat) := (rawRosterAt g N).mergeSort operatorLEB

theorem sortedRosterPairwiseAt (g N : Nat) : (sortedRosterAt g N).Pairwise (fun a b=>operatorLT a b∨a=b) :=
  (List.pairwise_mergeSort operatorLEBTrans operatorLEBTotal (rawRosterAt g N)).imp
    (fun {a b} h=>(operatorLEBIff a b).mp h)

theorem sortedRosterSoundAt (g N : Nat) {c : Cert} (h : c∈sortedRosterAt g N) :
    certWeight c≤N ∧ AcceptedAt g c :=
  rosterSoundAt g N ((List.mergeSort_perm _ _).mem_iff.mp h)

theorem sortedRosterCompleteAt (g N : Nat) {c : Cert} (h : certWeight c≤N)
    (hc : AcceptedAt g c) : c∈sortedRosterAt g N :=
  (List.mergeSort_perm _ _).mem_iff.mpr (rosterCompleteAt g N h hc)


#print axioms sortedRosterCompleteAt
end FiniteTrace.LazyFlat
