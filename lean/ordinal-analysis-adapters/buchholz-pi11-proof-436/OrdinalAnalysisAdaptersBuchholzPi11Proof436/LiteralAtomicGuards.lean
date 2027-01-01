import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralGraphAtom
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert

def onlyArith : Formula→Bool
  | .arith ..=>true
  | _=>false

def conflictGuard : Formula→Formula→Option Formula
  | .row i a true,.row j b false=>if i=j then some (.arith eqSymbol [a,b] true) else none
  | _,_=>none

def atomicGuards (Δ : Sequent) : Sequent :=
  Δ.filter onlyArith ++ Δ.flatMap (fun A=>Δ.filterMap (conflictGuard A))

theorem conflictGuardRead {P Q G : Formula} (h : conflictGuard P Q=some G) :
    ∃ i a b,P=.row i a true ∧ Q=.row i b false ∧ G=.arith eqSymbol [a,b] true := by
  cases P <;> cases Q <;> simp only [conflictGuard] at h
  all_goals try contradiction
  rename_i i a u j b v
  cases u <;> cases v <;> simp at h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨i,a,b,rfl,rfl,rfl⟩

theorem atomicGuardArith (Δ : Sequent) : ∀ A∈atomicGuards Δ,A.arithmeticLiteral := by
  intro A h
  rcases List.mem_append.mp h with h|h
  · have he := List.mem_filter.mp h |>.2
    cases A <;> simp_all [onlyArith,Formula.arithmeticLiteral]
  · obtain ⟨P,hP,hh⟩:=List.mem_flatMap.mp h
    obtain ⟨Q,hQ,hG⟩:=List.mem_filterMap.mp hh
    obtain ⟨i,a,b,_,_,rfl⟩:=conflictGuardRead hG
    trivial

theorem eqSymbolRead {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    {n : Nat} (ts : Fin n→PATerm) (a b : NTerm) :
    FormEquiv T (litFormula p op ts (.arith eqSymbol [a,b] true)) (.eq (ntermAt ts a) (ntermAt ts b)) := by
  apply FormEquiv.ofDerives
  intro Γ
  have h : Deriv T Γ (litFormula p op ts (.arith eqSymbol [a,b] true)) ↔
      Deriv T Γ (graph (runtimePredicatePR p op eqSymbol 2) (vec2 (ntermAt ts a) (ntermAt ts b)) (.num 1)) :=
    arithAtomReadback (T:=T) (Γ:=Γ) ts p op eqSymbol [a,b]
  have e : runtimePredicatePR p op eqSymbol 2=eqBit (.proj 0) (.proj 1) := rfl
  rw [e] at h
  exact h.trans (eqBitGraphRead (.proj 0) (.proj 1) (vec2 (ntermAt ts a) (ntermAt ts b)) _ _ (eqRefl _) (eqRefl _))

theorem conflictGuardRefutation {T : L2Form→Prop} {Γ : List L2Form} (p : PR 2) (op : PR 3)
    {n : Nat} (ts : Fin n→PATerm) (i : Nat) (a b : NTerm)
    (hP : Deriv T Γ (.neg (litFormula p op ts (.row i a true))))
    (hQ : Deriv T Γ (.neg (litFormula p op ts (.row i b false)))) :
    Deriv T Γ (.neg (litFormula p op ts (.arith eqSymbol [a,b] true))) := by
  have hp : Deriv T Γ (.neg (.mem (ntermAt ts a) i)) :=
    (rowReadbackEquiv (T:=T) p op ts i a).neg.mp hP
  have q : Deriv T Γ (.mem (ntermAt ts b) i) :=
    (rowReadbackEquiv (T:=T) p op ts i b).mp ((FormEquiv.doubleNeg _).mp hQ)
  have ne : Deriv T Γ (.neg (.eq (ntermAt ts a) (ntermAt ts b))) := by
    apply fromFalse
    let Δ:=Γ++[.neg (.neg (.eq (ntermAt ts a) (ntermAt ts b)))]
    have ext : ∀ f∈Γ,f∈Δ:=fun _ hf=>List.mem_append_left _ hf
    have eq : Deriv T Δ (.eq (ntermAt ts a) (ntermAt ts b)):=
      (FormEquiv.doubleNeg _).mp (hyp (by simp [Δ]))
    exact literalBot (Relation.memEq i (eqSymm eq) (weaken q ext)) (weaken hp ext)
  exact (eqSymbolRead p op ts a b).neg.mpr ne

/-- Every finite mixed rank-zero clause follows from its pure arithmetic
guard clause: a complementary row pair under numerical equality is
literal object equality transport. No semantic model premise remains
for row literals. -/
theorem atomicGuardsTransfer {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (Δ : Sequent) (d : LiteralSequent T p op (atomicGuards Δ)) : LiteralSequent T p op Δ := by
  intro n ts Γ h
  apply d ts Γ
  intro A ha
  rcases List.mem_append.mp ha with ha|ha
  · exact h A (List.mem_filter.mp ha).1
  · obtain ⟨P,hP,hh⟩:=List.mem_flatMap.mp ha
    obtain ⟨Q,hQ,hG⟩:=List.mem_filterMap.mp hh
    obtain ⟨i,a,b,rfl,rfl,rfl⟩:=conflictGuardRead hG
    exact conflictGuardRefutation p op ts i a b (h _ hP) (h _ hQ)

theorem atomicGuardsPRA {T : L2Form→Prop} (p : PR 2) (op : PR 3)
    (Δ : Sequent) (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] (praClause p op (atomicGuards Δ))) :
    LiteralSequent T p op Δ :=
  atomicGuardsTransfer p op Δ (arithmeticRosterLiteral p op _ (atomicGuardArith Δ) d)

#print axioms atomicGuardsPRA
end ParameterFreeReaders.Buchholz.ID.Candidates
