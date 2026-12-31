import ParameterFreeReadersCoding.PrincipalSliceTI

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz

/-- Actual packed arithmetic checker for the graph p = encode(i,t). -/
def principalPairGraphPR : PR 2 := packedBinaryGraphPR pairPR

theorem principalPairGraphExact (i t p : Nat) :
    test principalPairGraphPR (pack [i,t,p]) 0=1 ↔ encode i t=p := by
  unfold principalPairGraphPR
  rw [packedBinaryGraphExact,pairPRExact]

/-- Same-tag principal comparison reflects the actual comparison of
term arguments, without any well-foundedness assumptions. -/
theorem principalPairOrderExact (i t u p q : Nat)
    (hp : test principalPairGraphPR (pack [i,t,p]) 0=1)
    (hq : test principalPairGraphPR (pack [i,u,q]) 0=1)
    (hlt : test principalComparePR q p=1) :
    test comparePR u t=1 := by
  have ep := (principalPairGraphExact i t p).mp hp
  have eq := (principalPairGraphExact i u q).mp hq
  have hpc : principalCode (i,uncode t)=p := by
    simpa [principalCode,code_uncode] using ep
  have hqc : principalCode (i,uncode u)=q := by
    simpa [principalCode,code_uncode] using eq
  rw [← hpc,← hqc] at hlt
  have h := (principalCompareExact _ _).mp hlt
  change i<i ∨ i=i ∧ LT (uncode u) (uncode t) at h
  have ht := h.resolve_left (Nat.lt_irrefl _) |>.2
  simpa only [code_uncode] using (comparePRTerm _ _).mpr ht

/-- A later principal tag cannot lie below an earlier one. -/
theorem principalPairCrossExact (i j t u p q : Nat)
    (hp : test principalPairGraphPR (pack [i,t,p]) 0=1)
    (hq : test principalPairGraphPR (pack [j,u,q]) 0=1)
    (hij : i<j) :
    test principalComparePR q p≠1 := by
  intro hlt
  have ep := (principalPairGraphExact i t p).mp hp
  have eq := (principalPairGraphExact j u q).mp hq
  have hpc : principalCode (i,uncode t)=p := by simpa [principalCode,code_uncode] using ep
  have hqc : principalCode (j,uncode u)=q := by simpa [principalCode,code_uncode] using eq
  rw [← hpc,← hqc] at hlt
  have h := (principalCompareExact _ _).mp hlt
  change j<i ∨ j=i ∧ LT (uncode u) (uncode t) at h
  rcases h with h|⟨h,_⟩ <;> omega

#print axioms principalPairGraphExact
#print axioms principalPairOrderExact
#print axioms principalPairCrossExact

end ParameterFreeReaders.ObjectID
