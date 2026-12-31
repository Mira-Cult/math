import ParameterFreeReadersCoding.GroupedSourceTransfer
import ParameterFreeReadersCoding.VirtualTypedSource
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticGood oracleTableRel oracleTableRelScope oracleGoodScope
  compressedBank historyPhi historyPhiUnary historyPhiAlias reachOKLower relationOperator compressedAliasOperator
  compressedHistoryOperator accessibilityOperatorAt)

theorem refsBelow (A : NamedTy) (n : Nat) (h : A.namesBelow n) :
    ∀ j∈A.references,j<n := by
  induction A with
  | nat | var=>simp [NamedTy.references]
  | named k=>simpa [NamedTy.references,NamedTy.namesBelow] using h
  | arr A C ih jh=>
    intro j hj
    exact (List.mem_append.mp hj).elim (ih h.1 j) (jh h.2 j)
  | all A ih=>exact ih h

theorem rowSupportMap (P Q : Nat→Prop) (F : Formula) (φ : Nat→Formula)
    (h : rowSupport P F) (hφ : ∀ j,P j→rowSupport Q (φ j)) :
    rowSupport Q (F.mapRows φ) := by
  induction F with
  | arith=>trivial
  | row i t b=>cases b <;> simp only [Formula.mapRows,rowSupportNeg,Formula.at,rowSupportSubst] <;> exact hφ i h
  | conj A C ih jh | disj A C ih jh=>exact ⟨ih h.1,jh h.2⟩
  | all A ih | ex A ih=>exact ih h

def analyticRawEdge (D : List NamedTy) (j : Nat) : Formula :=
  oracleTableRel (analyticGood ltSymbol eqSymbol (3+D.length)
    (aliasTemplate (codedRuntimeSymbols 2) D.length (D[j]?.getD .nat)))

def compressedAnalyticEdge (p : PR 3) (t : ParameterFreeReaders.Term)
    (D : List NamedTy) (i : Nat) : Formula :=
  (analyticRawEdge D (i-1)).mapRows (historyPhi p t eqSymbol)

theorem analyticRawEdgeScope (D : List NamedTy) (j : Nat) :
    ∀ n∈(analyticRawEdge D j).free,n<2 :=
  oracleTableRelScope _ (oracleGoodScope _ _ _)

theorem compressedAnalyticEdgeScope (p : PR 3) (t : ParameterFreeReaders.Term)
    (D : List NamedTy) (i : Nat) :
    ∀ n∈(compressedAnalyticEdge p t D i).free,n<2 := by
  intro n hn
  exact analyticRawEdgeScope D (i-1) n (Formula.mapRowsFree _ (historyPhiUnary _ _ _) _ hn)

theorem compressedAnalyticOperator {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) (i : Nat) (hi : 0<i) (hL : i<1+D.length) :
    (virtualCompressedBank bank p t).operator i=relationOperator i (compressedAnalyticEdge p t D i) := by
  have hj:i-1<D.length:=by omega
  let A:=D[i-1]
  have he:D[i-1]?=some A:=List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
  have hOld : (virtualAnalyticBank bank p t).operator (3+(i-1))=analyticAliasOperator D.length (i-1) A := by
    rw [virtualAnalyticOperator bank p t _ (by omega)]
    exact analyticBankNew bank (i-1) A he
  have hC:=compressedAliasOperator (virtualAnalyticBank bank p t) p t eqSymbol (3+(i-1)) (by omega)
  have e:3+(i-1)-2=i:=by omega
  rw [hOld,e] at hC
  change (compressedBank (virtualAnalyticBank bank p t) p t eqSymbol).operator i=_
  rw [←hC]
  unfold analyticAliasOperator relationOperator compressedAnalyticEdge analyticRawEdge
  simp only [Formula.mapRows,Formula.mapRowsNeg,historyPhiAlias _ _ _ _ (by omega : 3≤3+(i-1)),e,
    Formula.at,Formula.subst,NTerm.subst,argSub,he,Option.getD_some]

theorem compressedAnalyticSupport {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) (i : Nat) (hi : 0<i) (hL : i<1+D.length)
    (P : Nat→Prop) (h0 : P 0)
    (hRefs : ∀ j∈(D[i-1]'(by omega)).references,P (j+1)) :
    rowSupport P (compressedAnalyticEdge p t D i) := by
  have hj:i-1<D.length:=by omega
  let A:=D[i-1]
  have he:D[i-1]?=some A:=List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩
  have hc:=acyclicLookup bank he
  have hRaw : rowSupport (fun r=>r=2 ∨ ∃ j∈A.references,r=3+j) (analyticRawEdge D (i-1)) := by
    unfold analyticRawEdge
    rw [he]; simp only [Option.getD_some]
    exact analyticEdgeSupport D.length A hc.1 _ (Or.inl rfl)
      (fun j hj _=>Or.inr ⟨j,hj,rfl⟩)
  apply rowSupportMap _ _ _ _ hRaw
  intro r hr
  rcases hr with rfl|⟨j,hj,rfl⟩
  · apply rowSupportWeaken (fun j=>j<1) _ _ (lowerRowSupport _ _ (reachOKLower p t 1 (by decide)))
    intro j hj
    have e:j=0:=by omega
    rwa [e]
  · rw [historyPhiAlias p t eqSymbol _ (by omega)]
    change P (3+j-2)
    rw [show 3+j-2=j+1 by omega]
    exact hRefs j hj

theorem compressedAnalyticLower {D : List NamedTy} (bank : Acyclic D)
    (p : PR 3) (t : ParameterFreeReaders.Term) (i : Nat) (hi : 0<i) (hL : i<1+D.length) :
    (compressedAnalyticEdge p t D i).lower i := by
  apply rowSupportLower (fun k=>k<i) _ _
  · apply compressedAnalyticSupport bank p t i hi hL _ hi
    intro j hj
    have he:D[i-1]?=some D[i-1]:=List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have hb:=acyclicLookup bank he
    have hlt:=refsBelow _ _ hb.2.2 j hj
    omega
  · exact fun _ h=>h

def groupAliasLevel {t a} (c : NamedCompilation t a) (i : Nat) : Nat :=
  aliasLevel c.aliases (i-1)

def AliasDepthSchedule (D : List NamedTy) (lev : Nat→Nat) (h : Nat) : Prop :=
  ∀ j A,D[j]?=some A → 0<lev j ∧ lev j≤h ∧ ∀ k∈A.references,lev k<lev j

def groupDepthLevel (lev : Nat→Nat) (i : Nat) : Nat := lev (i-1)

noncomputable def depthGroupPlan {D : List NamedTy} (bank : Acyclic D) (p : PR 3)
    (t : ParameterFreeReaders.Term) (m : Nat) (lev : Nat→Nat)
    (hm : AliasDepthSchedule D lev m) : GroupPlan (virtualCompressedBank bank p t) m where
  edge:=compressedAnalyticEdge p t D
  level:=groupDepthLevel lev
  base:=compressedHistoryOperator _ _ _ _
  nonempty:=by rw [virtualCompressedLength];omega
  bounds:=by
    intro i hi hL
    rw [virtualCompressedLength] at hL
    have he:D[i-1]?=some D[i-1]:=List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have hd:=hm (i-1) _ he
    exact ⟨hd.1,hd.2.1⟩
  edgeExact:=by
    intro i hi hL
    rw [virtualCompressedLength] at hL
    exact compressedAnalyticOperator bank p t i hi hL
  edgeScope:=fun i _ _=>compressedAnalyticEdgeScope p t D i
  edgeLower:=by
    intro i hi hL
    rw [virtualCompressedLength] at hL
    exact compressedAnalyticLower bank p t i hi hL
  mappedLower:=by
    intro i hi hL
    rw [virtualCompressedLength] at hL
    have he:D[i-1]?=some D[i-1]:=List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
    have hd:=hm (i-1) _ he
    have hSup := compressedAnalyticSupport bank p t i hi hL
      (fun k=>k=0 ∨ ∃ j∈(D[i-1]'(by omega)).references,k=j+1)
      (Or.inl rfl) (fun j hj=>Or.inr ⟨j,hj,rfl⟩)
    apply rowSupportLower (fun k=>k<groupDepthLevel lev i) _ _
    · apply rowSupportMap _ _ _ _ hSup
      intro k hk
      rcases hk with rfl|⟨j,hj,rfl⟩
      · exact hd.1
      · simp only [groupedPhi,taggedMember,rowSupport,tagGraph,PRSource.graphAtom,Formula.neg,true_and]
        change max 1 (groupDepthLevel lev (j+1))<groupDepthLevel lev i
        have hlt:=hd.2.2 j hj
        have hJ:=refsBelow _ _ (acyclicLookup bank he).2.2 j hj
        have heJ:D[j]?=some D[j]:=List.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩
        have hdJ:=hm j _ heJ
        simp only [groupDepthLevel,Nat.add_sub_cancel] at *
        omega
    · exact fun _ h=>h

noncomputable def namedGroupPlan {t a} (c : NamedCompilation t a) (p : PR 3)
    (m : Nat) (hm : ∀ A∈c.roster,A.level≤m) : GroupPlan (virtualCompressedBank c.acyclic p t) m :=
  depthGroupPlan c.acyclic p t m (aliasLevel c.aliases)
    (fun i U hi=>c.dependencyLevel m hm i U hi)

#print axioms depthGroupPlan
#print axioms namedGroupPlan
end ParameterFreeReaders.Buchholz.ID.Candidates
