import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RowStructuralArithmetic

namespace ParameterFreeReaders.ObjectID
open RowRealizability

namespace ScopedProof

def applyDischarged {Δ p n : _} (Γ : List Formula)
    (hd : ScopedProof Δ (dischargeFormula Γ p) n)
    (hs : ∀ q∈Γ, ScopedProof Δ q n) : ScopedProof Δ p n :=
  match Γ with
  | [] => hd
  | a::as =>
    impE (applyDischarged as hd (fun q hq => hs q (List.mem_cons_of_mem a hq)))
      (hs a (by simp))

/-- Universal closure of a finite source proof from the corresponding
universally closed axiom roster. The proof is actual finite
parameterization; no semantic transport of captured environments. -/
def closeOne {Γ p} (d : ScopedProof Γ p 0) :
    ScopedProof (Γ.map Formula.all) (.all p) 0 := by
  apply ScopedProof.allI
  let Δ := (Γ.map Formula.all).map Formula.shift
  change ScopedProof Δ p 1
  have h : ScopedProof Δ (dischargeFormula Γ p) 1 := .weaken (by simp) (d.discharge.mono (by decide))
  apply applyDischarged Γ h
  intro q hq
  have hq1 : Formula.all q ∈ Γ.map Formula.all := List.mem_map.mpr ⟨q,hq,rfl⟩
  exact openShifted (.hypMem hq1)

def closeClosedFormula (p : Formula) (h : p.shift=p) :
    ScopedProof [p] (.all p) 0 := by
  apply ScopedProof.allI
  have hb : ScopedProof ([p].map Formula.shift) p.shift 1 := .hyp 0 rfl
  rw [h] at hb
  exact hb

end ScopedProof

namespace RowProgram

def closeClosedFormula {grade p} (h : p.shift=p) (P : RowProgram grade p) :
    RowProgram grade (.all p) :=
  RowRoster.compile (ScopedProof.closeClosedFormula p h) (RowRoster.cons P (RowRoster.nil grade))

def closedOrdinaryInduction (grade : Nat) (Q : Formula) :
    RowProgram grade (.all (inductionStatement 0 Q)) where
  trace := ProofTrace.inductionClose grade 1 Q
  level := .lam (natAtLevel grade) ((ordinaryInduction grade Q).level.closedInContext _)
  real Mdl R ν := by
    apply evalNumLam
    intro t
    exact inductionStatementReal Mdl.op R _ 0 Q (numExtend t ν) Mdl.signature.succCode
      trueAtomTerm Mdl.signature.succCorrect (fun i E => Mdl.signature.expandedSuccReal Mdl.external R grade i E) [.num t]

end RowProgram

def strongNatUniversalProgram (m : Nat) (Q : Formula) :
    RowProgram m (.all (strongNatStatement Q)) :=
  RowRoster.compile (ScopedProof.closeOne (strongNatScoped Q))
    (RowRoster.cons (RowProgram.closeClosedFormula (by rfl) (RowProgram.arithmetic m (natZeroAxiom m) (by prefix_bounded)))
      (RowRoster.cons (RowProgram.closeClosedFormula (by rfl) (RowProgram.arithmetic m (natSuccSplitAxiom m) (by prefix_bounded)))
        (RowRoster.cons (RowProgram.dne m 2 Q)
          (RowRoster.cons (RowProgram.dne m 4 (unaryAt Q 3 0))
            (RowRoster.cons (show RowProgram m (.all (strongNatEq Q)) from
              ⟨ProofTrace.eqTransport m 4 Q 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩),closedEqTransportLevel m 4 Q 3 0 2 2 0,
                fun Mdl R ν => closedEqTransportReal m 4 Q 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩) Mdl R ν⟩)
              (RowRoster.cons (RowProgram.closedOrdinaryInduction m (belowNat Q)) (RowRoster.nil m)))))))

#print axioms ScopedProof.closeOne
#print axioms strongNatUniversalProgram

end ParameterFreeReaders.ObjectID
