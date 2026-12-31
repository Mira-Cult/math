import ParameterFreeReadersCoding.BadWitnessTemplateLower
import ParameterFreeReadersCoding.OracleNamedMember
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticName analyticNameClosed analyticNameLower oracleLower unaryRoot)

def analyticNames (N : Nat) (n : Nat) : Formula :=
  if n<N then analyticName (3+n) else truePred

theorem analyticNamesClosed (N : Nat) : ClosedNames (analyticNames N) := by
  intro n k hk
  by_cases h:n<N
  · exact analyticNameClosed _ _ (by simpa [analyticNames,h] using hk)
  · simp [analyticNames,h,truePred,Formula.free,NTerm.free] at hk

theorem analyticNamesLower (N : Nat) (n : Nat) : (analyticNames N n).lower (3+N) := by
  by_cases h:n<N
  · simp only [analyticNames,ite_eq_left h]
    exact analyticNameLower _ _ (by omega)
  · simp [analyticNames,h,truePred,Formula.lower]

/-- The fresh oracle tag is outside every named candidate row.
Earlier aliases are used verbatim as named arithmetic formulas. -/
def aliasTemplate (s : RuntimeSymbols) (N : Nat) (A : NamedTy) : Formula :=
  badWitness s A (analyticNames N) (fun _=>truePred) (.var 0) (.row (3+N) (.var 0) true)

theorem aliasTemplateNum (s : RuntimeSymbols) (N : Nat) (A : NamedTy) (ha : A.general)
    (σ : Nat→NTerm) :
    (aliasTemplate s N A).subst σ=badWitness s A (analyticNames N) (fun _=>truePred) (σ 0) (.row (3+N) (.var 0) true) := by
  unfold aliasTemplate
  rw [badWitnessNumSubst _ _ ha,namesParamEq _ (analyticNamesClosed N)]
  rfl

theorem aliasTemplateUnary (s : RuntimeSymbols) (N : Nat) (A : NamedTy) (ha : A.general) :
    ∀ n∈(aliasTemplate s N A).free,n=0 := by
  intro n hn
  have hfix : (aliasTemplate s N A).subst (fun k=>if k<1 then .var k else .num 0)=aliasTemplate s N A := by
    rw [aliasTemplateNum _ _ _ ha]; rfl
  have h:=ParameterFreeReaders.Buchholz.ID.ND.formulaBoundBySubst _ _ hfix n hn
  omega

theorem aliasTemplateLower (s : RuntimeSymbols) (N n : Nat) (A : NamedTy) (ha : A.general)
    (hs : s.stepRow<3+n) (hn : n<N) (hc : A.namesBelow n) :
    oracleLower (3+n) (3+N) (aliasTemplate s N A) := by
  unfold aliasTemplate
  rw [badWitnessNamesAgree s A ha (analyticNames N) (analyticNames n) _ _ _ n hc
    (fun i hi=>by simp [analyticNames,hi,Nat.lt_trans hi hn])]
  apply oracleLowerBadWitness s _ _ hs _ _ A ha _ _
  · intro k; exact oracleLowerOfLower _ _ _ (analyticNamesLower n k)
  · intro k; trivial
  · exact Or.inl rfl

theorem aliasTemplateRoot (s : RuntimeSymbols) (N : Nat) (A : NamedTy) (ha : A.general)
    (hs : s.stepRow≠3+N) (v : NTerm) (W : Formula) :
    unaryRoot (aliasTemplate s N A) (3+N) W v=badWitness s A (analyticNames N) (fun _=>truePred) v W := by
  unfold unaryRoot
  rw [aliasTemplateNum _ _ _ ha]
  exact badWitnessTemplate s _ hs A ha _ _ (analyticNamesLower N) (fun _=>by trivial) _ _

theorem aliasBadClosed (s : RuntimeSymbols) (N : Nat) (A : NamedTy) (ha : A.general) (hc : A.closedAt 0)
    (ρ : Nat→Formula) (v : NTerm) (W : Formula) :
    badWitness s A (analyticNames N) ρ v W=badWitness s A (analyticNames N) (fun _=>truePred) v W :=
  badWitnessTypeAgree s A ha _ ρ _ v W 0 hc (fun _ hi=>False.elim (Nat.not_lt_zero _ hi))

#print axioms aliasTemplateUnary
#print axioms aliasTemplateLower
#print axioms aliasTemplateRoot
end ParameterFreeReaders.Buchholz.ID.Candidates
