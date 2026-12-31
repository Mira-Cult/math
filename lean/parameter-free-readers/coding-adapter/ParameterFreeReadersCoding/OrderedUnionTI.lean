import ParameterFreeReadersCoding.PrincipalSliceSyntax

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Negative disjunction fitting the literal implication/forall
language. Its elementary introduction rules use explicit DNE. -/
def unionFormula (A B : Formula) : Formula := .imp (.imp A .bot) B

def crossStatement (A B L : Formula) : Formula :=
  .all (.all (.imp A.shift (.imp L (.imp (underY B) .bot))))

def unionInitialDNE (A : Formula) : Formula := allClose 2 (dneStatement (underY A))
def unionRightDNE (B : Formula) : Formula := allClose 1 (dneStatement B)

namespace ScopedProof

def unionLeft (A B : Formula) :
    ScopedProof [unionRightDNE B] (subset A (unionFormula A B)) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := (.imp A .bot)::A::[unionRightDNE B].map Formula.shift
  change ScopedProof Γ B 1
  have hd : ScopedProof Γ (dneStatement B) 1 :=
    weakenLeft (weakenLeft (openShifted (show ScopedProof [unionRightDNE B] (unionRightDNE B) 0 from .hyp 0 rfl)))
  exact exfalso hd (.impE (.hyp 0 rfl) (.hyp 1 rfl))

def unionRight (A B : Formula) :
    ScopedProof [] (subset B (unionFormula A B)) 0 :=
  .allI (.impI (.impI (.hyp 1 rfl)))

def unionCover (A B : Formula) :
    ScopedProof [] (cover A B (unionFormula A B)) 0 :=
  .allI (.impI (.hyp 0 rfl))

/-- A has no predecessors from B, hence A is initial in their
negative union. No hidden totality or disjointness axiom. -/
def unionInitial (A B L : Formula) :
    ScopedProof [crossStatement A B L,unionInitialDNE A] (Initial A (unionFormula A B) L) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [crossStatement A B L,unionInitialDNE A]
  let U := unionFormula A B
  let Γy := underY U::L::(A::Γ.map Formula.shift).map Formula.shift
  change ScopedProof Γy (underY A) 2
  have hd : ScopedProof Γy (dneStatement (underY A)) 2 :=
    weakenLeft (weakenLeft (openShifted (weakenLeft (openShifted
      (show ScopedProof Γ (unionInitialDNE A) 0 from .hyp 1 rfl)))))
  have hc : ScopedProof Γy (.imp A.shift (.imp L (.imp (underY B) .bot))) 2 :=
    weakenLeft (weakenLeft (openShifted (weakenLeft (openShifted
      (show ScopedProof Γ (crossStatement A B L) 0 from .hyp 0 rfl)))))
  apply ScopedProof.impE hd
  apply ScopedProof.impI
  let ΓN := (.imp (underY A) .bot)::Γy
  have hB : ScopedProof ΓN (underY B) 2 :=
    .impE (.hyp 1 rfl) (.hyp 0 rfl)
  exact .impE (.impE (.impE (weakenLeft hc) (.hyp 3 rfl)) (.hyp 2 rfl)) hB

end ScopedProof

def orderedUnionTIStatement (A B L P : Formula) : Formula :=
  .imp (crossStatement A B L) (.imp (transfinite A L P)
    (.imp (transfinite B L P) (transfinite (unionFormula A B) L P)))

def orderedUnionRoster (A B P : Formula) : List Formula :=
  [unionRightDNE B,unionInitialDNE A,dneAll P]

/-- A literal two-sector TI sum using the exact cross-order premise.
The only other inputs are the two TI instances themselves. -/
def orderedUnionScoped (A B L P : Formula) :
    ScopedProof (orderedUnionRoster A B P) (orderedUnionTIStatement A B L P) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let U := unionFormula A B
  let Γ := transfinite B L P::transfinite A L P::crossStatement A B L::orderedUnionRoster A B P
  change ScopedProof Γ (transfinite U L P) 0
  have hA : ScopedProof Γ (subset A U) 0 :=
    .impE (.weaken (by simp) (ScopedProof.unionLeft A B).discharge) (.hyp 3 rfl)
  have hB : ScopedProof Γ (subset B U) 0 := .weaken (by simp) (ScopedProof.unionRight A B)
  have hC : ScopedProof Γ (cover A B U) 0 := .weaken (by simp) (ScopedProof.unionCover A B)
  have hI0 : ScopedProof Γ (dischargeFormula [crossStatement A B L,unionInitialDNE A]
      (Initial A U L)) 0 := .weaken (by simp) (ScopedProof.unionInitial A B L).discharge
  have hI := ScopedProof.impE (ScopedProof.impE hI0 (.hyp 4 rfl)) (.hyp 2 rfl)
  have hT : ScopedProof Γ (dischargeFormula [subset A U,subset B U,Initial A U L,cover A B U,dneAll P,
      transfinite A L P,transfinite B L P] (transfinite U L P)) 0 :=
    .weaken (by simp) (ScopedProof.discharge ⟨ProofData.finiteSumTI A B U L P,
      Nat.le_of_eq (finiteSumTINeed A B U L P)⟩)
  exact .impE (.impE (.impE (.impE (.impE (.impE (.impE hT (.hyp 0 rfl))
    (.hyp 1 rfl)) (.hyp 5 rfl)) hC) hI) hB) hA

def orderedUnionProgram (A B L P : Formula) : Term :=
  (orderedUnionScoped A B L P).proof.linked [
    closedDNEProgram 1 B,closedDNEProgram 2 (underY A),closedDNEProgram 1 P]

theorem orderedUnionProgramLevel (m : Nat) (T : Nat → Ty) (h : ∀ s, AtLevel m (T s))
    (A B L P : Formula) :
    LevelTyped m [] (orderedUnionProgram A B L P)
      ((orderedUnionTIStatement A B L P).readerType (fun s => RowReaders.J (T s))) := by
  apply (orderedUnionScoped A B L P).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (orderedUnionScoped A B L P).need) (fun s => J_atLevel (h s))
  exact ⟨closedDNELevel T h 1 B,closedDNELevel T h 2 (underY A),closedDNELevel T h 1 P,True.intro⟩

theorem orderedUnionProgramReal (op : Op) (R : Candidate) (T : AtomReal)
    (A B L P : Formula) (ν : Nat → Nat) :
    RealComp op ((orderedUnionTIStatement A B L P).real op R
      (fun s xs => RowRealizability.J op R (T s xs)) ν) (orderedUnionProgram A B L P) [] := by
  apply (orderedUnionScoped A B L P).proof.linkedReal
    (Nat.eq_zero_of_le_zero (orderedUnionScoped A B L P).need)
  exact ⟨closedDNEReal op R T 1 B ν,closedDNEReal op R T 2 (underY A) ν,
    closedDNEReal op R T 1 P ν,True.intro⟩

#print axioms orderedUnionProgramLevel
#print axioms orderedUnionProgramReal

end ParameterFreeReaders.ObjectID
