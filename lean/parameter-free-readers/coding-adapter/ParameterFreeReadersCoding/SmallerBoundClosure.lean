import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.GoodProgressProof
import ParameterFreeReadersCoding.WordBoundUse

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def principalPredBound (S M P : Formula) : Formula :=
  .all (.imp (.atom 0 [.lit 2,.var 0,.var 1])
    (.imp (unaryAt S 2 0) (unaryAt (boundInvariant M P) 2 0)))

def domainExtensionBody (S : Formula) : Formula :=
  .imp (unaryAt (wordDomain S) 4 0)
    (.imp (.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0]) (unaryAt S 4 2))

theorem domainExtensionBodyExact (S : Formula) :
    allClose 4 (domainExtensionBody S)=domainExtensionConclusion S := by
  unfold domainExtensionBody
  rw [unaryWordDomain]
  rfl

theorem domainExtensionBodyInst (S : Formula) (k u b v z : Nat) :
    (domainExtensionBody S).rename (shiftedSpecializeMap k [u,b,v,z]) =
      .imp (unaryAt (wordDomain S) k z)
        (.imp (.atom 0 [.lit 7,.var u,.var b,.var v,.var z]) (unaryAt S k b)) := by
  let R := shiftedSpecializeMap k [u,b,v,z]
  have h0 : R 0=z := rfl
  have h2 : R 2=b := rfl
  have hp : ∀ i,R (i+4)=i+k := shiftedSpecializeAbove k [u,b,v,z]
  unfold domainExtensionBody
  change (Formula.imp (unaryAt (wordDomain S) 4 0)
    (.imp (.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0]) (unaryAt S 4 2))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h2 hp]
  rfl

namespace ScopedProof

def extensionMemberAt {Γ S k : _} (u b v z : Nat) (hu : u<k) (hb : b<k) (hv : v<k) (hz : z<k)
    (h : ScopedProof Γ (shiftedFormula k (domainExtensionConclusion S)) k) :
    ScopedProof Γ (.imp (unaryAt (wordDomain S) k z)
      (.imp (.atom 0 [.lit 7,.var u,.var b,.var v,.var z]) (unaryAt S k b))) k := by
  rw [← domainExtensionBodyExact] at h
  have h' := specializeShifted [u,b,v,z] (by
    intro x hx
    simp at hx
    rcases hx with h|h|h|h <;> subst x <;> assumption) h
  rw [domainExtensionBodyInst] at h'
  exact h'

def specializeShiftedMore {Γ p k n} (vs : List Nat) (hs : ∀ v∈vs,v<n)
    (h : ScopedProof Γ (shiftedFormula k (allClose vs.length p)) n) :
    ScopedProof Γ (p.rename (shiftedSpecializeMap k vs)) n := by
  unfold shiftedFormula at h
  rw [allCloseRename] at h
  have h' := allCloseEs vs hs h
  rw [Formula.rename_comp] at h'
  exact h'

end ScopedProof

theorem smallerPredBoundInst (S M P : Formula) :
    (Formula.imp (.atom 0 [.lit 2,.var 0,.var 1])
      (.imp (unaryAt S 2 0) (unaryAt (boundInvariant M P) 2 0))).rename
      (shiftedSpecializeMap 6 [1]) =
      .imp splitLocalSmall (.imp (unaryAt S 7 1) (unaryAt (boundInvariant M P) 7 1)) := by
  let R := shiftedSpecializeMap 6 [1]
  have h0 : R 0=1 := rfl
  have hp : ∀ i,R (i+2)=i+7 := by intro i; rfl
  change (Formula.imp (.atom 0 [.lit 2,.var 0,.var 1])
      (.imp (unaryAt S 2 0) (unaryAt (boundInvariant M P) 2 0))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h0 hp]
  rfl

theorem boundAtInst (M P : Formula) (k b v z : Nat) :
    (((goodAt M P 3 1).imp ((unaryAt M 3 0).imp
      ((Formula.atom 0 [.lit 8,.var 2,.var 1,.var 0]).imp (unaryAt P 3 0)))).rename
      (liftMany 2 (unaryMap k b))).rename (specializeMap [v,z]) =
      .imp (goodAt M P k v) (.imp (unaryAt M k z)
        (.imp (.atom 0 [.lit 8,.var b,.var v,.var z]) (unaryAt P k z))) := by
  rw [Formula.rename_comp]
  let R := specializeMap [v,z] ∘ liftMany 2 (unaryMap k b)
  have h0 : R 0=z := rfl
  have h1 : R 1=v := rfl
  have hp : ∀ i,R (i+3)=i+k := by intro i; rfl
  have hg : (goodAt M P 3 1).rename R=goodAt M P k v := by
    rw [← goodTemplateAt M P 3 1,← goodTemplateAt M P k v]
    exact unaryAtRename _ R h1 hp
  change ((goodAt M P 3 1).imp ((unaryAt M 3 0).imp
      ((Formula.atom 0 [.lit 8,.var 2,.var 1,.var 0]).imp (unaryAt P 3 0)))).rename R=_
  simp only [Formula.rename]
  -- Rewrite the two predicate occurrences and the goodness matrix.
  rw [hg,unaryAtRename _ R h0 hp,unaryAtRename _ R h0 hp]
  rfl

namespace ScopedProof

def boundAt {Γ M P k b : _} (v z : Nat) (hv : v<k) (hz : z<k)
    (h : ScopedProof Γ (unaryAt (boundInvariant M P) k b) k) :
    ScopedProof Γ (.imp (goodAt M P k v) (.imp (unaryAt M k z)
      (.imp (.atom 0 [.lit 8,.var b,.var v,.var z]) (unaryAt P k z)))) k := by
  change ScopedProof Γ (allClose 2 ((boundHeadInner M P).rename (liftMany 2 (unaryMap k b)))) k at h
  have h' := allCloseEs [v,z] (by
    intro x hx; simp at hx; rcases hx with h|h <;> subst x <;> assumption) h
  change ScopedProof Γ (((boundHeadInner M P).rename
    (liftMany 2 (unaryMap k b))).rename (specializeMap [v,z])) k at h'
  unfold boundHeadInner at h'
  rw [boundAtInst] at h'
  exact h'

end ScopedProof

def boundSmallGlobal (S P : Formula) : Formula :=
  let M := wordDomain S
  .all (.imp (principalPredBound S M P) (boundSmallPrepared M P))

namespace ScopedProof

/-- The strictly smaller principal branch of bounded closure invokes
the actual lower principal induction hypothesis. Domain membership
and the suffix bound are computed by the real native graph rules. -/
def boundSmallClosure (S P : Formula) :
    ScopedProof [domainExtensionConclusion S,prefixBoundStatement] (boundSmallGlobal S P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  rw [unaryAtShiftFour,unaryAtShiftFour]
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [domainExtensionConclusion S,prefixBoundStatement]
  let M := wordDomain S
  let H := principalPredBound S M P
  let Γa := H::shiftContext 1 Γ
  let Γ' := unaryAt M 7 4::goodAt M P 7 2::splitLocalGraph::splitLocalSmall::shiftContext 6 Γa
  change ScopedProof Γ' (unaryAt P 7 4) 7
  let lift4 {q} (h : ScopedProof (shiftContext 6 Γa) q 7) : ScopedProof Γ' q 7 :=
    weakenLeft (weakenLeft (weakenLeft (weakenLeft h)))
  have hSmall : ScopedProof Γ' splitLocalSmall 7 := .hyp 3 rfl
  have hGraph : ScopedProof Γ' splitLocalGraph 7 := .hyp 2 rfl
  have hGood : ScopedProof Γ' (goodAt M P 7 2) 7 := .hyp 1 rfl
  have hM : ScopedProof Γ' (unaryAt M 7 4) 7 := .hyp 0 rfl
  have hPred : ScopedProof Γ' (shiftedFormula 6 H) 7 :=
    lift4 (shiftTimes (show ScopedProof Γa H 1 from .hyp 0 rfl) 6)
  have hPred' := specializeShiftedMore [1] (by decide) hPred
  rw [smallerPredBoundInst] at hPred'
  have hD0 : ScopedProof Γa (shiftedFormula 1 (domainExtensionConclusion S)) 1 :=
    weakenLeft (shiftTimes (show ScopedProof Γ (domainExtensionConclusion S) 0 from .hyp 0 rfl) 1)
  have hD : ScopedProof Γ' (shiftedFormula 7 (domainExtensionConclusion S)) 7 := by
    have h := lift4 (shiftTimes hD0 6)
    change ScopedProof Γ' (((domainExtensionConclusion S).rename (fun i => i+1)).rename (fun i => i+6)) 7 at h
    rw [Formula.rename_comp] at h
    exact h
  have hMem := extensionMemberAt 2 1 0 4 (by decide) (by decide) (by decide) (by decide) hD
  have hS := ScopedProof.impE (ScopedProof.impE hMem hM) hGraph
  have hB0 : ScopedProof Γa (shiftedFormula 1 prefixBoundStatement) 1 :=
    weakenLeft (shiftTimes (show ScopedProof Γ prefixBoundStatement 0 from .hyp 1 rfl) 1)
  have hB : ScopedProof Γ' (shiftedFormula 7 prefixBoundStatement) 7 := by
    have h := lift4 (shiftTimes hB0 6)
    change ScopedProof Γ' ((prefixBoundStatement.rename (fun i => i+1)).rename (fun i => i+6)) 7 at h
    rw [Formula.rename_comp] at h
    exact h
  have hB' : ScopedProof Γ' (.imp splitLocalGraph (.atom 0 [.lit 8,.var 1,.var 2,.var 4])) 7 :=
    specializeShifted [2,1,0,4] (by decide) hB
  have hBnd := ScopedProof.impE (ScopedProof.impE hPred' hSmall) hS
  exact .impE (.impE (.impE (boundAt 2 4 (by decide) (by decide) hBnd) hGood) hM)
    (.impE hB' hGraph)

end ScopedProof

def boundSmallSource (S P : Formula) :
    Proof [domainExtensionConclusion S,prefixBoundStatement] (boundSmallGlobal S P) :=
  (ScopedProof.boundSmallClosure S P).proof

def boundSmallProgram (m : Nat) (S P : Formula) : Term :=
  (boundSmallSource S P).linked [domainExtensionProgram m S,(prefixBoundAxiom m).program]

theorem boundSmallProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (boundSmallProgram m S P)
      ((boundSmallGlobal S P).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (boundSmallSource S P).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.boundSmallClosure S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨domainExtensionProgramLevel m S,(prefixBoundAxiom m).programLevelTyped,True.intro⟩

theorem boundSmallProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((boundSmallGlobal S P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (boundSmallProgram m S P) [] := by
  apply (boundSmallSource S P).linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.boundSmallClosure S P).need)
  exact ⟨domainExtensionProgramReal m S Mdl R ν,Mdl.axiomReal (prefixBoundAxiom m) (by prefix_bounded) R ν,True.intro⟩

def principalPredBody (S M P : Formula) : Formula :=
  .imp (.atom 0 [.lit 2,.var 0,.var 1])
    (.imp (unaryAt S 2 0) (unaryAt (boundInvariant M P) 2 0))

theorem predBoundAtInst (S M P : Formula) (k a b : Nat) :
    ((principalPredBody S M P).rename (liftRen (unaryMap k a))).inst b =
      .imp (.atom 0 [.lit 2,.var b,.var a])
        (.imp (unaryAt S k b) (unaryAt (boundInvariant M P) k b)) := by
  unfold Formula.inst
  rw [Formula.rename_comp]
  let R := instRen b ∘ liftRen (unaryMap k a)
  have h0 : R 0=b := rfl
  have hp : ∀ i,R (i+2)=i+k := by intro i; rfl
  unfold principalPredBody
  change (Formula.imp (.atom 0 [.lit 2,.var 0,.var 1])
    (.imp (unaryAt S 2 0) (unaryAt (boundInvariant M P) 2 0))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h0 hp]
  rfl

namespace ScopedProof

def predBoundAt {Γ S M P k a : _} (b : Nat) (hb : b<k)
    (h : ScopedProof Γ (unaryAt (principalPredBound S M P) k a) k) :
    ScopedProof Γ (.imp (.atom 0 [.lit 2,.var b,.var a])
      (.imp (unaryAt S k b) (unaryAt (boundInvariant M P) k b))) k := by
  change ScopedProof Γ (.all ((principalPredBody S M P).rename (liftRen (unaryMap k a)))) k at h
  have h' := allE b hb h
  rw [predBoundAtInst] at h'
  exact h'

end ScopedProof

#print axioms boundSmallProgramLevel
#print axioms boundSmallProgramReal
#print axioms ScopedProof.predBoundAt
#print axioms ScopedProof.boundSmallClosure
#print axioms ScopedProof.extensionMemberAt
#print axioms ScopedProof.boundAt

end ParameterFreeReaders.ObjectID
