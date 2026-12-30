import StockLegacyInitGate
import SourceProofTransport.Indexed.StockIndexedSourcePRCut
import StockNextRows

/-! Arbitrary-model inversion of the actual recursive Cut inference
combiner. Exact ordered sequent fields are required from earlier checked
premises, not inferred from an accepted head or same printed endpoints. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCutInference
open Bridge Code
open StockWordFields (field_model push_model nth)
open StockLegacyInitGate (equalEval)
open StockIndexedSourcePRCut (localPR firstVec restVec)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def seqM (G D : M) := consN G (consN D Z)
def row (bit A L R : M) : M := eval localPR (push bit (push A (push L (push R Fin.elim0))))

theorem model (bit A L R : M) :
    row bit A L R =
      let G := StockWordFields.nth L 0
      let D := StockWordFields.nth L 1
      let H := StockWordFields.nth R 0
      let E := StockWordFields.nth R 1
      if bit = O then cond L Z (cond R Z (cond D Z (cond H Z
        (if head D = A then if head H = A then if G = tail H then if tail D = E
          then seqM (tail H) (tail D) else Z else Z else Z else Z)))) else Z := by
  let v := push bit (push A (push L (push R Fin.elim0)))
  have e0 : v 0 = bit := rfl
  have e1 : v 1 = A := rfl
  have e2 : v 2 = L := rfl
  have e3 : v 3 = R := rfl
  change eval localPR v = _
  unfold localPR firstVec restVec
  simp only [equalEval,chooseE,incE,oneE,field_model,push_model,Equations.zero,Equations.proj,e0,e1,e2,e3]
  rfl

theorem fields (G D : M) : StockWordFields.nth (seqM G D) 0 = G ∧ StockWordFields.nth (seqM G D) 1 = D := by
  simp [seqM,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons]

theorem exact_success (A G D : M) :
    row O A (seqM G (consN A D)) (seqM (consN A G) D) = seqM G D := by
  rw [model,ite_eq_left rfl,
    condNZ (show seqM G (consN A D) ≠ Z from Equations.nz _),
    condNZ (show seqM (consN A G) D ≠ Z from Equations.nz _),
    (fields _ _).1,(fields _ _).2,(fields _ _).1,(fields _ _).2,
    condNZ (show consN A D ≠ Z from Equations.nz _),
    condNZ (show consN A G ≠ Z from Equations.nz _),
    headCons,headCons,tailCons,tailCons]
  simp only [ite_true]

/-- Actual success forces those two *ordered* source premise sequents
and one exact shared tail. A nonzero decoded parent does not license
children with equal-print but swapped context sectors. -/
theorem success_inverts (bit A G D H E : M)
    (live : row bit A (seqM G D) (seqM H E) ≠ Z) :
    bit = O ∧ D = consN A E ∧ H = consN A G ∧ row bit A (seqM G D) (seqM H E) = seqM G E := by
  have q := model bit A (seqM G D) (seqM H E)
  simp only [(fields _ _).1,(fields _ _).2] at q
  rw [condNZ (show seqM G D ≠ Z from Equations.nz _),
    condNZ (show seqM H E ≠ Z from Equations.nz _)] at q
  have bitOK : bit = O := by
    apply Classical.byContradiction
    intro h
    exact live (q.trans (ite_eq_right h))
  rw [ite_eq_left bitOK] at q
  have dNZ : D ≠ Z := by
    intro h
    exact live (q.trans (by rw [h,condZ]))
  have hNZ : H ≠ Z := by
    intro h
    exact live (q.trans (by rw [condNZ dNZ,h,condZ]))
  rw [condNZ dNZ,condNZ hNZ] at q
  have dHead : head D = A := by
    apply Classical.byContradiction
    intro h
    exact live (q.trans (ite_eq_right h))
  rw [ite_eq_left dHead] at q
  have hHead : head H = A := by
    apply Classical.byContradiction
    intro h
    exact live (q.trans (ite_eq_right h))
  rw [ite_eq_left hHead] at q
  have hTail : G = tail H := by
    apply Classical.byContradiction
    intro h
    exact live (q.trans (ite_eq_right h))
  rw [ite_eq_left hTail] at q
  have dTail : tail D = E := by
    apply Classical.byContradiction
    intro h
    exact live (q.trans (ite_eq_right h))
  rw [ite_eq_left dTail,← hTail,dTail] at q
  exact ⟨bitOK, by rw [← dHead,← dTail,StockPairRaw.cons_eta D dNZ],
    by rw [← hHead,hTail,StockPairRaw.cons_eta H hNZ],q⟩

#print axioms exact_success
#print axioms success_inverts
end Aperture.PRA.StockModelCutInference

