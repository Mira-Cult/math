import ParameterFreeReadersCoding.InternalRN

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

def cutTagMatrix (m k : Nat) : Formula :=
  .imp (legalAtom (.var 2)) (.imp (ltAtom (.var 2) (.lit (code (D 0 (B m k)))))
    (.imp (memberAtom (.var 1) (.var 2)) (principalPairAtom 0 (.var 0) (.var 1))))
def cutTagStatement (m k : Nat) : Formula := .all (.all (existsF (cutTagMatrix m k)))

theorem cutTagCorrect (m k : Nat) (ν : Nat → Nat) (ha : ν 0=(Aperture.Batch.decode (ν 1)).2) :
    formulaTruth rowPrefixTruth ν (cutTagMatrix m k) := by
  intro hL hlt hm
  change rowPrefixTruth 0 [ν 2] at hL
  change rowPrefixTruth 3 [ν 2,code (D 0 (B m k))] at hlt
  change rowPrefixTruth 0 [11,ν 1,ν 2] at hm
  change rowPrefixTruth 0 [12,0,ν 0,ν 1]
  have hleg := (rowLegalTruth _).mp hL
  have hlt' : LT (uncode (ν 2)) (D 0 (B m k)) := by
    simpa only [uncode_code] using (rowLTTruth _ _).mp hlt
  have hmem := (rowMemberTruth _ _).mp hm
  have h := letter_below_single hleg hlt' hmem
  have he : (principalDecode (ν 1)).1=0 := by
    rcases h with h|⟨h,_⟩
    · omega
    · exact h
  change (Aperture.Batch.decode (ν 1)).1=0 at he
  apply (rowPrincipalPairTruth _ _ _).mpr
  apply (principalPairGraphExact _ _ _).mpr
  rw [ha,← he]
  exact Aperture.Batch.encoded _

def cutTagWitness (m k : Nat) : QFWitnessGenerator rowPrefixOp rowPrefixTruth (cutTagMatrix m k) where
  term ρ := .prim 8 (.var (ρ 0)) (.num 0)
  witness ν := (Aperture.Batch.decode (ν 0)).2
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 0 (by simp [cutTagMatrix,Formula.vars,Argument.vars,legalAtom,ltAtom,memberAtom,principalPairAtom])) (natAtLevel 0)) .num
  eval := by
    intro ρ ν E h
    rw [← principalBodySlot]
    exact .prim (.var (h 0 (by simp [cutTagMatrix,Formula.vars,Argument.vars,legalAtom,ltAtom,memberAtom,principalPairAtom]))) .num
  correct := fun ν => cutTagCorrect m k (numExtend _ ν) rfl

def cutTagPlan (m k : Nat) : WitnessPlan rowPrefixOp rowPrefixTruth (cutTagStatement m k) :=
  .all (.all (.exists (by simp [cutTagMatrix,Formula.qf,legalAtom,ltAtom,memberAtom,principalPairAtom])
    (cutTagWitness m k)))

def cutTagAxiom (grade m k : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .witnessed (cutTagStatement m k) (by simp [cutTagStatement,existsF,cutTagMatrix,Formula.vars,
      Argument.vars,legalAtom,ltAtom,memberAtom,principalPairAtom])
    (by simp [cutTagStatement,existsF,cutTagMatrix,AvoidFrom,rowSymbol,legalAtom,ltAtom,memberAtom,principalPairAtom])
    (cutTagPlan m k)

def cutLegalMatrix (m k : Nat) : Formula :=
  .imp (legalAtom (.var 2)) (.imp (ltAtom (.var 2) (.lit (code (D 0 (B m k)))))
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom 0 (.var 0) (.var 1))
        ((legalAtom (.var 0)).conj ((OAtom 0 (.var 0)).conj (ltAtom (.var 0) (.lit (code (B m k)))))))))
def cutLegalStatement (m k : Nat) : Formula := allClose 3 (cutLegalMatrix m k)

theorem cutLegalTruth (m k : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (cutLegalStatement m k) := by
  intro t p a hL hlt hm hp hn
  change rowPrefixTruth 0 [t] at hL
  change rowPrefixTruth 3 [t,code (D 0 (B m k))] at hlt
  change rowPrefixTruth 0 [11,p,t] at hm
  change rowPrefixTruth 0 [12,0,a,p] at hp
  have hleg := (rowLegalTruth _).mp hL
  have hmem := (rowMemberTruth _ _).mp hm
  rw [principalDecodedOfGraph _ _ _ hp] at hmem
  have harg := letterLegal hleg hmem
  have hb : LT (uncode t) (D 0 (B m k)) := by
    simpa only [uncode_code] using (rowLTTruth _ _).mp hlt
  have ht := letter_below_single hleg hb hmem
  have ha := (ht.resolve_left (Nat.lt_irrefl _)).2
  apply hn
  · exact (rowLegalTruth _).mpr harg.1
  · intro hneg
    have ho : rowPrefixTruth 1 [0,a] := (rowOTruth _ _).mpr harg.2
    have hl : rowPrefixTruth 3 [a,code (B m k)] := (rowLTTruth _ _).mpr (by simpa only [uncode_code] using ha)
    exact hneg ho hl

def cutLegalAxiom (grade m k : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (cutLegalStatement m k)
    (by simp [cutLegalStatement,allClose,cutLegalMatrix,Formula.conj,Formula.neg,Formula.universalQF,Formula.qf,
      legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom])
    (by simp [cutLegalStatement,allClose,cutLegalMatrix,Formula.conj,Formula.neg,Formula.vars,Argument.vars,
      legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom])
    (by simp [cutLegalStatement,allClose,cutLegalMatrix,Formula.conj,Formula.neg,AvoidFrom,rowSymbol,
      legalAtom,ltAtom,memberAtom,principalPairAtom,OAtom]) (cutLegalTruth m k)

#print axioms cutTagCorrect
#print axioms cutLegalTruth

end ParameterFreeReaders.ObjectID
