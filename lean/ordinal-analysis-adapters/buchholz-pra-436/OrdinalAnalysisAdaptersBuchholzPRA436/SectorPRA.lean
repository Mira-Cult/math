import OrdinalAnalysisAdaptersBuchholzPRA436.WordPRA
import ParameterFreeReadersCoding.RNStructuralArithmetic
import ParameterFreeReadersCoding.FinalCutArithmetic

/-! Literal arithmetic matrices for all fixed cut and finite sector
source axioms, including their actual numerical witness terms. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object
open Buchholz.PRAModel
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem litAddM (a b : Nat) : (lit (a+b) : M)=lit a ⊕ₚ lit b := by
  induction b with
  | zero=>rw [Nat.add_zero]; change _=lit a ⊕ₚ Z; rw [addZ]
  | succ b ih=>rw [Nat.add_succ,lit,lit,addS,ih]

theorem litTriM (a : Nat) : (lit (Aperture.Batch.tri a) : M)=tri (lit a) := by
  induction a with
  | zero=>exact triZ.symm
  | succ a ih=>
    rw [Aperture.Batch.tri,lit,lit,triS,litAddM,ih]

theorem litPairM (a b : Nat) : (lit (Aperture.Batch.encode a b) : M)=pairN (lit a) (lit b) := by
  unfold Aperture.Batch.encode pairN
  rw [litAddM,litTriM,litAddM]

theorem litSingletonCode (i : Nat) (t : Buchholz.Term) :
    (lit (Buchholz.code (Buchholz.D i t)) : M)=node (lit i) (lit (Buchholz.code t)) Z := by
  change lit (Aperture.Batch.encode i (Aperture.Batch.encode (Buchholz.code t) 0)+1)=_
  rw [lit,litPairM,litPairM]
  rfl

theorem litCutCode (m k : Nat) :
    (lit (Buchholz.code (Buchholz.B m (k+1))) : M)=
      at1 Buchholz.singletonPR (pairN (lit m) (lit (Buchholz.code (Buchholz.B m k)))) := by
  change lit (Buchholz.code (Buchholz.D m (Buchholz.B m k)))=_
  rw [litSingletonCode,singletonM]

theorem boundedLit (n : Nat) (x : M) (h : x<ₚ lit n) : ∃ i : Nat,i<n ∧ x=lit i := by
  induction n with
  | zero=>exact False.elim (noSuccZ _ h)
  | succ n ih=>
    change x<ₚ S (lit n) at h
    rcases ltOrEq (lePred h) with l|e
    · obtain ⟨i,hi,he⟩ := ih l
      exact ⟨i,Nat.lt_trans hi (Nat.lt_succ_self _),he⟩
    · exact ⟨n,Nat.lt_succ_self _,e⟩

theorem cutMemberIndex (i : Nat) (b : M) (t p : M)
    (h : at1 Buchholz.legalPR t=Aperture.PRA.O)
    (k : at2 Buchholz.comparePR t (at1 Buchholz.singletonPR (pairN (lit i) b))=Aperture.PRA.O)
    (g : at2 Buchholz.principalMemberPR p t=Aperture.PRA.O) :
    Packed.F p<ₚ lit i ∨ (Packed.F p=lit i ∧ at2 Buchholz.comparePR (Packed.G p) b=Aperture.PRA.O) := by
  have h' := memberBelowSingle _ _ _ h k g
  have he : pairN (Packed.F p) (Packed.G p)=p := decodePair _
  rw [← he] at h'
  exact (principalLex _ _ _ _).mp h'

theorem cutMemberLegal (i : Nat) (b t a : M)
    (h : at1 Buchholz.legalPR t=Aperture.PRA.O)
    (k : at2 Buchholz.comparePR t (at1 Buchholz.singletonPR (pairN (lit i) b))=Aperture.PRA.O)
    (g : at2 Buchholz.principalMemberPR (pairN (lit i) a) t=Aperture.PRA.O) :
    at1 Buchholz.legalPR a=Aperture.PRA.O ∧ at2 Buchholz.OPR (lit i) a=Aperture.PRA.O ∧ at2 Buchholz.comparePR a b=Aperture.PRA.O := by
  have hl := memberLegal _ _ _ h g
  have h' := memberBelowSingle _ _ _ h k g
  have hc := (principalLex _ _ _ _).mp h'
  exact ⟨hl.1,hl.2,(hc.resolve_left (notLT _)).2⟩

def principalBodyEnv : Nat→Tm := matrixEnv [.one second (.var 1)]

theorem cutTagDerives (m k : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm principalBodyEnv (cutTagMatrix m k)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (legalFm (.var 2)) (.imp
    (compareFm (.var 2) (litTm (Buchholz.code (Buchholz.D 0 (Buchholz.B m k)))))
      (.imp (tagFm 11 [.var 1,.var 2]) (tagFm 12 [.zero,.one second (.var 1),.var 1])))).holds ν
  simp only [Fm.holds,legalFmHolds,compareFm,tagFmHolds,packTmCons,packTmNil,
    Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.valOne,litTmVal,varTmVal,tag11Model,pairTagModel]
  intro h hl hm
  rw [litSingletonCode,←singletonM] at hl
  have hi := cutMemberIndex 0 _ _ _ h hl hm
  have he := (hi.resolve_left (noSuccZ _)).1
  change Packed.F (ν 1)=Z at he
  change pairN Z (Packed.G (ν 1))=ν 1
  rw [←he,decodePair]

theorem cutLegalDerives (m k : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (cutLegalMatrix m k)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (legalFm (.var 2)) (.imp
    (compareFm (.var 2) (litTm (Buchholz.code (Buchholz.D 0 (Buchholz.B m k)))))
      (.imp (tagFm 11 [.var 1,.var 2]) (.imp (tagFm 12 [.zero,.var 0,.var 1])
        ((legalFm (.var 0)).conj ((ofm 0 (.var 0)).conj (compareFm (.var 0) (litTm (Buchholz.code (Buchholz.B m k)))))))))).holds ν
  simp only [Fm.holds,Fm.holdsConj,legalFmHolds,ofmHolds,compareFm,tagFmHolds,packTmCons,packTmNil,
    Tm.valTwo,Tm.valSucc,Tm.valZero,litTmVal,varTmVal,tag11Model,pairTagModel]
  intro h hl hm hp
  rw [←hp] at hm
  rw [litSingletonCode,←singletonM] at hl
  exact cutMemberLegal 0 _ _ _ h hl hm

theorem highLegalDerives (m k : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (highLegalMatrix m k)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (legalFm (.var 2)) (.imp
    (compareFm (.var 2) (litTm (Buchholz.code (Buchholz.B m (k+1)))))
      (.imp (tagFm 11 [.var 1,.var 2]) (.imp (tagFm 12 [litTm m,.var 0,.var 1])
        ((legalFm (.var 0)).conj ((ofm m (.var 0)).conj (compareFm (.var 0) (litTm (Buchholz.code (Buchholz.B m k)))))))))).holds ν
  simp only [Fm.holds,Fm.holdsConj,legalFmHolds,ofmHolds,compareFm,tagFmHolds,packTmCons,packTmNil,
    Tm.valTwo,Tm.valSucc,Tm.valZero,litTmVal,varTmVal,tag11Model,pairTagModel]
  intro h hl hm hp
  rw [←hp] at hm
  rw [litCutCode] at hl
  exact cutMemberLegal m _ _ _ h hl hm

theorem lowFDerives (i : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (lowFMatrix i)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (tagFm 11 [.var 1,.var 2]) (.imp (tagFm 12 [litTm i,.var 0,.var 1])
    (ffm i (.var 2) (.var 0)))).holds ν
  simp only [Fm.holds,ffmHolds,tagFmHolds,packTmCons,packTmNil,litTmVal,varTmVal,tag11Model,pairTagModel]
  intro h hp
  rw [←hp] at h
  exact memberFirst _ _ _ _ _ (.inl ⟨rfl,rfl⟩) h

theorem highFDerives (j m : Nat) (hj : j<m) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (highFMatrix j m)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (tagFm 11 [.var 2,.var 3]) (.imp (tagFm 12 [litTm m,.var 1,.var 2])
    (.imp (ffm j (.var 1) (.var 0)) (ffm j (.var 3) (.var 0))))).holds ν
  simp only [Fm.holds,ffmHolds,tagFmHolds,packTmCons,packTmNil,litTmVal,varTmVal,tag11Model,pairTagModel]
  intro h hp hf
  rw [←hp] at h
  exact memberFirst _ _ _ _ _ (.inr ⟨litLt j m hj,hf⟩) h


private theorem coverHolds (ν : Nat→M) (env : Nat→Tm) (a p : Argument) (n i : Nat)
    (hi : i<n) (hp : pairN (lit i) ((argTm env a).val ν)=(argTm env p).val ν) :
    (matrixFm env (pairCover a p n)).holds ν := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [pairCover]
    change (Fm.imp (matrixFm env (pairCover a p n)).neg
      (tagFm 12 [litTm n,argTm env a,argTm env p])).holds ν
    simp only [Fm.holds,Fm.holdsNeg,tagFmHolds,packTmCons,packTmNil,litTmVal,pairTagModel]
    intro hn
    by_cases hin : i<n
    · exact False.elim (hn (ih hin))
    · have he : i=n := by omega
      subst i
      exact hp

theorem rnTagCoverDerives (m k : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm principalBodyEnv (rnTagCoverMatrix m k)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (legalFm (.var 2)) (.imp
    (compareFm (.var 2) (litTm (Buchholz.code (Buchholz.B m (k+1)))))
      (.imp (tagFm 11 [.var 1,.var 2])
        (matrixFm principalBodyEnv (pairCover (.var 0) (.var 1) (m+1)))))).holds ν
  simp only [Fm.holds,legalFmHolds,compareFm,tagFmHolds,packTmCons,packTmNil,
    Tm.valTwo,Tm.valSucc,Tm.valZero,litTmVal,varTmVal,tag11Model]
  intro h hl hm
  rw [litCutCode] at hl
  have hi := cutMemberIndex m _ _ _ h hl hm
  have hlt : Packed.F (ν 1)<ₚ lit (m+1) := by
    change Packed.F (ν 1)<ₚ S (lit m)
    rcases hi with l|⟨e,_⟩
    · exact leTrans l (leStep _)
    · rw [e]; exact leR _
  obtain ⟨i,hi,e⟩ := boundedLit _ _ hlt
  apply coverHolds ν principalBodyEnv (.var 0) (.var 1) (m+1) i hi
  change pairN (lit i) ((Tm.one second (.var 1)).val ν)=(Tm.var 1).val ν
  rw [Tm.valOne,varTmVal,←e]
  exact decodePair _

def stripAll : Formula→Formula
  | .all p=>stripAll p
  | p=>p

theorem ltTransSourceDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll ltTransStatement)) :=
  compareTransDerives (.var 0) (.var 1) (.var 2)

theorem ltBoundTransDerives (b : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll (ltBoundTransStatement b))) :=
  compareTransDerives (.var 0) (.var 1) (litTm b)

theorem fLegalSourceDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (fLegalBody j)) :=
  fLegalDerives j

theorem fNestedSourceDerives (l j : Nat) (h : l<j) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (fNestedBody l j)) :=
  fNestedDerives l j h

theorem fCodeSourceDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (fCodeBody j)) :=
  fCodeDerives j

theorem fBelowSourceDerives (i j : Nat) (h : i≤j) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (fBelowBody i j)) :=
  fBelowDerives i j h

theorem oMonoSourceDerives (i j : Nat) (h : i≤j) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll (oMonoStatement i j))) :=
  oMonoDerives i j h

theorem fGZeroSourceDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll (fGZeroStatement j))) :=
  fGZeroDerives j

theorem gZeroNestedSourceDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll gZeroNestedStatement)) :=
  gZeroNestedDerives

theorem gZeroBelowSourceDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll gZeroBelowStatement)) :=
  gZeroBelowDerives

theorem pairCrossSourceDerives (i j : Nat) (h : i<j) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (pairCrossBody i j)) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 12 [litTm i,.var 3,.var 1])
    (.imp (tagFm 12 [litTm j,.var 2,.var 0]) (tagFm 2 [.var 0,.var 1]).neg)).holds ν
  simp only [Fm.holds,Fm.holdsNeg,tagFmHolds,packTmCons,packTmNil,litTmVal,varTmVal]
  exact pairCrossModel i j h _ _ _ _

theorem pairOrderSourceDerives (i : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (pairOrderBody i)) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 12 [litTm i,.var 3,.var 1])
    (.imp (tagFm 12 [litTm i,.var 2,.var 0])
      (.imp (tagFm 2 [.var 0,.var 1]) (compareFm (.var 2) (.var 3))))).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,litTmVal,varTmVal,principalLTTagModel,pairTagModel,
    compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero]
  intro hp hq hlt
  rw [←hp,←hq] at hlt
  exact principalSameOrder _ _ _ hlt

theorem noPredecessorDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (stripAll noPredecessorStatement)) := by
  apply complete
  intro M o m _ ν _
  change (compareFm (.var 0) .zero).neg.holds ν
  simp only [Fm.holdsNeg,compareFm,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,varTmVal]
  intro h
  rcases splitNode (ν 0) with e|⟨i,a,t,e⟩
  · rw [e,cmpZeroZero] at h; exact Equations.nz _ h.symm
  · rw [e,cmpNodeZero] at h; exact Equations.nz _ h.symm

theorem zeroEqualityNoPredDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var zeroEqualityNoPredMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (.eq (.var 1) .zero) (compareFm (.var 0) (.var 1)).neg).holds ν
  simp only [Fm.holds,Fm.holdsNeg,compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero,varTmVal]
  intro e h
  rw [e] at h
  rcases splitNode (ν 0) with e|⟨i,a,t,e⟩
  · rw [e,cmpZeroZero] at h; exact Equations.nz _ h.symm
  · rw [e,cmpNodeZero] at h; exact Equations.nz _ h.symm

theorem gBelowBoundDerives (m k : Nat) :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var (gBelowBoundBody m k)) := by
  apply complete
  intro M o m' _ ν _
  change (Fm.imp (ofm 0 (.var 1)) (.imp (compareFm (.var 1) (litTm (Buchholz.code (Buchholz.B m k))))
    (.imp (gfm 0 (.var 1) (.var 0)) (compareFm (.var 0) (litTm (Buchholz.code (Buchholz.B m k))))))).holds ν
  simp only [Fm.holds,ofmHolds,compareFm,gfmHolds,Tm.valTwo,Tm.valSucc,Tm.valZero,litTmVal,varTmVal]
  intro h k h'
  exact cmpTransitive _ _ _ ((OPRModel _ _).mp h _ (fun e=>Equations.nz _ (h'.symm.trans e))) k

#print axioms rnTagCoverDerives
#print axioms pairCrossSourceDerives
#print axioms pairOrderSourceDerives
#print axioms gBelowBoundDerives
#print axioms cutTagDerives
#print axioms cutLegalDerives
#print axioms highLegalDerives
#print axioms lowFDerives
#print axioms highFDerives
end ParameterFreeReaders.ObjectID.PRAModel
