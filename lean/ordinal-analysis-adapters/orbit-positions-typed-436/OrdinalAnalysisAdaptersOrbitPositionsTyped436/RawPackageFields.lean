import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseTySub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A : Ty}
theorem package_tag_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).tag.term = rawPackageField P A CN 11 m.term := by
  exact rawProjectTerm m (.first _ _) (mFieldsG hp ha)
theorem package_contains_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).contains.term = rawPackageField P A (.arr CN CN) 10 m.term := by
  exact rawProjectTerm m (.next (.first _ _)) (mFieldsG hp ha)
theorem package_index_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).index.term = rawPackageField P A (.arr CN J) 9 m.term := by
  exact rawProjectTerm m (.next (.next (.first _ _))) (mFieldsG hp ha)
theorem package_zero_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).zero.term = rawPackageField P A A 8 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.first _ _)))) (mFieldsG hp ha)
theorem package_succ_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).succ.term = rawPackageField P A (.arr A A) 7 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.first _ _))))) (mFieldsG hp ha)
theorem package_num_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).num.term = rawPackageField P A (.arr (.arr CN A) A) 6 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.first _ _)))))) (mFieldsG hp ha)
theorem package_add_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).add.term = rawPackageField P A (arrows [A,A] A) 5 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.first _ _))))))) (mFieldsG hp ha)
theorem package_fold_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).fold.term = rawPackageField P A (foldType P A) 4 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))) (mFieldsG hp ha)
theorem package_high_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).high.term = rawPackageField P A (arrows [CN,.arr P A] A) 3 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))) (mFieldsG hp ha)
theorem package_vec_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).vec.term = rawPackageField P A (.arr A P) 2 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))) (mFieldsG hp ha)
theorem package_extract_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).extract.term = rawPackageField P A (arrows [CN,P] A) 1 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))))) (mFieldsG hp ha)
theorem package_seed_raw (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    (Package.unpack m hp ha).seed.term = rawPackageField P A (.arr CN A) 0 m.term := by
  exact rawProjectTerm m (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))))) (mFieldsG hp ha)

end NativeLongAsk.IterativeCollapseTerms
