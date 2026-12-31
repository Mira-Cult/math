import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeRecordReductions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A : Ty}

def Package.values (p : Package g Δ Γ P A) : Values g Δ Γ (MFields P A) :=
  .cons p.tag (.cons p.contains (.cons p.index (.cons p.zero (.cons p.succ (.cons p.num
    (.cons p.add (.cons p.fold (.cons p.high (.cons p.vec (.cons p.extract (.cons p.seed .nil)))))))))))

theorem packageProjectBeta (p : Package g Δ Γ P A) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star)
    {b : Ty} (j : Field (MFields P A) b) :
    Red (project (p.pack hp ha) j (mFieldsG hp ha)).term (j.get p.values).term :=
  projectBeta p.values j (mFieldsG hp ha)

/-- Every exported record field reduces to the actual stored term,
including polymorphic fold and higher-domain callback, not merely a
projection symbol supplied by an abstract package assumption. -/
theorem packageUnpackBeta (p : Package g Δ Γ P A) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    let q := Package.unpack (p.pack hp ha) hp ha
    Red q.tag.term p.tag.term ∧ Red q.contains.term p.contains.term ∧ Red q.index.term p.index.term ∧
    Red q.zero.term p.zero.term ∧ Red q.succ.term p.succ.term ∧ Red q.num.term p.num.term ∧
    Red q.add.term p.add.term ∧ Red q.fold.term p.fold.term ∧ Red q.high.term p.high.term ∧
    Red q.vec.term p.vec.term ∧ Red q.extract.term p.extract.term ∧ Red q.seed.term p.seed.term := by
  exact ⟨packageProjectBeta p hp ha (.first _ _),
    packageProjectBeta p hp ha (.next (.first _ _)),
    packageProjectBeta p hp ha (.next (.next (.first _ _))),
    packageProjectBeta p hp ha (.next (.next (.next (.first _ _)))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.first _ _))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.first _ _)))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.first _ _))))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))))),
    packageProjectBeta p hp ha (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))))))⟩

#print axioms packageUnpackBeta
end NativeLongAsk.IterativeCollapseTerms
