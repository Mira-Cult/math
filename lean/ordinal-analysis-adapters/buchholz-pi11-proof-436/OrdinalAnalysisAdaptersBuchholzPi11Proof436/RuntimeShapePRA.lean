import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCandidateCore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
variable {B : Bank}
namespace PRAReady

theorem lamShapeClause (history : PR 2) (op : PR 3) (t : Nat) (e v : NTerm) :
    PRAReady history op (Candidates.lamShapeClause (B:=B) history op t e v) := by
  intro A hA
  have eq : A=[.arith 3 [v] true,(graphAtom lamValuePR [.num t,e] v).neg] := by
    simpa [Candidates.lamShapeClause,StandardProof.atomicRoster] using hA
  subst A
  apply arithmeticImpModel history op _ [graphAtom lamValuePR [.num t,e] v]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν hg
  have h := hg _ List.mem_cons_self
  have eq : lamValuePR=constructorPR 1 2 := rfl
  rw [eq] at h
  have hv := (constructorGuardModel history op 1 2 [.num t,e] rfl v ν).mp h
  simp only [termValues,List.map_cons,List.map_nil] at hv
  apply (lambdaAtomModel history op v ν).mpr
  rw [hv]
  simp only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem polyShapeClause (history : PR 2) (op : PR 3) (t : Nat) (e v : NTerm) :
    PRAReady history op (Candidates.polyShapeClause (B:=B) history op t e v) := by
  intro A hA
  have eq : A=[.arith 5 [v] true,(graphAtom polyValuePR [.num t,e] v).neg] := by
    simpa [Candidates.polyShapeClause,StandardProof.atomicRoster] using hA
  subst A
  apply arithmeticImpModel history op _ [graphAtom polyValuePR [.num t,e] v]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν hg
  have h := hg _ List.mem_cons_self
  have eq : polyValuePR=constructorPR 2 2 := rfl
  rw [eq] at h
  have hv := (constructorGuardModel history op 2 2 [.num t,e] rfl v ν).mp h
  simp only [termValues,List.map_cons,List.map_nil] at hv
  apply (polyAtomModel history op v ν).mpr
  rw [hv]
  simp only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem numeralGraphCandidate (history : PR 2) (op : PR 3) (i : Nat) (j v : NTerm) (ρ : Nat→NTerm) :
    PRAReady history op (Candidates.numeralGraphCandidate (B:=B) history op i j v ρ) := by
  intro A hA
  have eq : A=[.arith 1 [v] true,(graphAtom numeralPR [j] v).neg] := by
    simpa [Candidates.numeralGraphCandidate,StandardProof.atomicRoster,id,recNumeralPred,inst,Formula.subst,NTerm.subst,argSub,codedRuntimeSymbols] using hA
  subst A
  apply arithmeticImpModel history op _ [graphAtom numeralPR [j] v]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν hg
  have h := hg _ List.mem_cons_self
  rw [numeralPR] at h
  have hv := (constructorGuardModel history op 0 1 [j] rfl v ν).mp h
  simp only [termValues,List.map_cons,List.map_nil] at hv
  apply (numeralAtomModel history op v ν).mpr
  rw [hv]
  simp only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem numeralLiteralClause (history : PR 2) (op : PR 3) (n : Nat) :
    ClauseProof history op [.arith 1 [.num (pack [0,n])] true] := by
  apply clauseProofOfModel
  · simp [Formula.arithmeticLiteral]
  · intro M _ _ ν
    refine ⟨_,List.mem_cons_self,(numeralAtomModel history op _ ν).mpr ?_⟩
    rw [numeralTermM,numeralPackM]
    simp only [List.map_cons,List.map_nil,slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

theorem candidateEquality (history : PR 2) (op : PR 3) (C : Formula) (a b : NTerm) (ρ : Nat→NTerm) :
    PRAReady history op (Candidates.candidateEquality (B:=B) history op C a b ρ) := by
  unfold Candidates.candidateEquality
  all_goals (repeat' first | strip_ready_id | strip_ready_cast | apply PRAReady.equalityTransport | rfl | simp [instShiftAt])
theorem primValueShape (history : PR 2) (op : PR 3) (c : Nat) (v w z : NTerm) :
    PRAReady history op (Candidates.primValueShape (B:=B) history op c v w z) := by
  intro A hA
  have eq : A=[.arith 1 [z] true,(graphAtom (primValuePR op) [.num c,v,w] z).neg] := by
    simpa [Candidates.primValueShape,StandardProof.atomicRoster] using hA
  subst A
  apply arithmeticImpModel history op _ [graphAtom (primValuePR op) [.num c,v,w] z]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν hg
  have hz := (primValueGuardModel history op c v w z ν).mp (hg _ List.mem_cons_self)
  apply (numeralAtomModel history op z ν).mpr
  rw [hz]
  simp only [slotPackM,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

#print axioms candidateEquality
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates
