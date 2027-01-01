import OrdinalAnalysisAdaptersPAModel436.RosterFormulaCongruence
import PRALogic.ModelAutomation.ParametricRoster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
/-- Synthesize a conjunction proof directly from a fixed numerical
formula/proof row program. Rows are the existing reversed course word. -/
def rosterSynthesize (row:PR 2)(g n a:PR k):PR k:=
  one second (two rosterCompile n (Aperture.Code.pair g (two (rowTable row) n a)))

theorem rosterSynthesizeValid (row target:PR 2)(g g' n a b:M)
    (hg:VForm g)
    (h:∀ i,i<ₚn→VForm (F (at2 row i a)) ∧
      VProof (G (at2 row i a)) (at2 (mkImp (.proj 0) (.proj 1)) g (F (at2 row i a))))
    (ht:∀ i,i<ₚn→F (at2 row i a)=F (at2 target i b)):
    VProof (at3 (rosterSynthesize row (.proj 0) (.proj 1) (.proj 2)) g n a)
      (at2 (mkImp (.proj 0) (.proj 1)) g (rosterFormula g' (at2 (rowTable target) n b) n)) := by
  let rows:=at2 (rowTable row) n a
  let rows':=at2 (rowTable target) n b
  have good:∀ i,i<ₚn→rosterRowOk g rows i:=by
    intro i hi
    unfold rosterRowOk rows
    rw [rowAt _ _ _ _ hi]
    exact h _ (reverseIndex n i hi).1
  have same:rosterFormula g rows n=rosterFormula g' rows' n:=rosterFormulaCongr _ _ _ _ _ (by
    intro i hi
    unfold rows rows'
    rw [rowAt _ _ _ _ hi,rowAt _ _ _ _ hi]
    exact ht _ (reverseIndex n i hi).1)
  have hh:=rosterCompileValid g rows n hg good
  have hp:=hh.2
  change VProof (G (at2 rosterCompile n (pairN g rows))) (at2 (mkImp (.proj 0) (.proj 1)) g (rosterFormula g rows n)) at hp
  rw [same] at hp
  unfold rosterSynthesize at3
  rw [oneE,twoE,Equations.proj,pairE,Equations.proj,twoE,Equations.proj,Equations.proj,gE]
  exact hp
#print axioms rosterSynthesizeValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
