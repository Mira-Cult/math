import OrdinalAnalysisAdaptersBuchholzPRA436.SplitModel
import OrdinalAnalysisAdaptersBuchholzPRA436.GeneratorPRA
import ParameterFreeReadersCoding.RNAllRows
import ParameterFreeReadersCoding.FinalCutProgram

/-! Literal source QF matrix translation and exact Skolem arithmetic
for the finite-ID proof trace. Universal/existential closure is separate. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object
open Buchholz.PRAModel
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
omit [Ops M] [Aperture.PRA.Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl

theorem packedTernaryGraphModel (f : PR 3) (a b c d : M) :
    at2 (packedTernaryGraphPR f) (consN a (consN b (consN c (consN d Z)))) Z=Aperture.PRA.O ↔
      at3 f a b c=d := by
  unfold at2 packedTernaryGraphPR
  rw [eqIfE']
  simp only [threeE,headE,tailE,Equations.proj,push0,headCons,tailCons,incE,Equations.zero]
  change (if at3 f a b c=d then Aperture.PRA.O else Z)=Aperture.PRA.O ↔ _
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false (fun z=>Equations.nz _ z.symm) h

theorem tag2Pred (f : PR 2) (tag : Nat) (hn : tag≠0)
    (h : prefixRoster[tag]?.getD .zero=packedBinaryPredPR f)
    (a b : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit tag) (consN a (consN b Z))=Aperture.PRA.O ↔
      at2 f a b=Aperture.PRA.O := by
  rw [extendedLiteral _ _ hn,h,packedBinaryPredModel]

theorem tag2Graph (f : PR 2) (tag : Nat) (hn : tag≠0)
    (h : prefixRoster[tag]?.getD .zero=packedBinaryGraphPR f)
    (a b c : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit tag) (consN a (consN b (consN c Z)))=Aperture.PRA.O ↔
      at2 f a b=c := by
  rw [extendedLiteral _ _ hn,h,packedBinaryGraphModel]

theorem tag3Graph (f : PR 3) (tag : Nat) (hn : tag≠0)
    (h : prefixRoster[tag]?.getD .zero=packedTernaryGraphPR f)
    (a b c d : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit tag) (consN a (consN b (consN c (consN d Z))))=Aperture.PRA.O ↔
      at3 f a b c=d := by
  rw [extendedLiteral _ _ hn,h,packedTernaryGraphModel]

theorem tag6Model (a b c : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 6) (consN a (consN b (consN c Z)))=Aperture.PRA.O ↔
      at2 Buchholz.appendOnePR a b=c := tag2Graph _ 6 (by decide) rfl _ _ _

theorem tag7Model (a b c d : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 7) (consN a (consN b (consN c (consN d Z))))=Aperture.PRA.O ↔
      at3 Buchholz.prefixExtensionPR a b c=d := tag3Graph _ 7 (by decide) rfl _ _ _ _

theorem tag8Model (a b c : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 8) (consN a (consN b (consN c Z)))=Aperture.PRA.O ↔
      at3 Buchholz.extLEPR a b c=Aperture.PRA.O := by
  rw [extendedLiteral 8 _ (by decide)]
  change at2 (packedTernaryPredPR Buchholz.extLEPR) _ Z=Aperture.PRA.O ↔ _
  unfold at2 packedTernaryPredPR
  simp only [threeE,headE,tailE,Equations.proj,push0,headCons,tailCons]

theorem tag9Model (a b c d : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 9) (consN a (consN b (consN c (consN d Z))))=Aperture.PRA.O ↔
      at3 Buchholz.repeatPrefixPR a b c=d := tag3Graph _ 9 (by decide) rfl _ _ _ _

theorem tag10Model (a b : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 10) (consN a (consN b Z))=Aperture.PRA.O ↔
      at2 Buchholz.prefixPR a b=Aperture.PRA.O := tag2Pred _ 10 (by decide) rfl _ _

theorem tag11Model (a b : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 11) (consN a (consN b Z))=Aperture.PRA.O ↔
      at2 Buchholz.principalMemberPR a b=Aperture.PRA.O := tag2Pred _ 11 (by decide) rfl _ _

def argTm (e : Nat→Tm) : Argument→Tm
  | .var i=>e i
  | .lit n=>litTm n

/-- Quantifier-free source atom translation; only the actual numerical
vocabulary is accepted. The remaining cases are false and are not used
by the arithmetic trace. -/
def matrixAtom (e : Nat→Tm) : Nat→List Argument→Fm
  | 0,[t]=>legalFm (argTm e t)
  | 0,[a,b]=>.eq (.succ (argTm e a)) (argTm e b)
  | 0,.lit 0::[a,b]=>.eq (argTm e a) (argTm e b)
  | 0,.lit tag::xs=>tagFm tag (xs.map (argTm e))
  | 1,[i,t]=>.eq (.two Buchholz.OPR (argTm e i) (argTm e t)) (.succ .zero)
  | 2,[i,t,u]=>.eq (.three Buchholz.firstGeneratorPR (argTm e t) (argTm e i) (argTm e u)) (.succ .zero)
  | 3,[t,u]=>compareFm (argTm e t) (argTm e u)
  | _,_=>.bot

def matrixFm (e : Nat→Tm) : Formula→Fm
  | .atom j xs=>matrixAtom e j xs
  | .bot=>.bot
  | .imp p q=>.imp (matrixFm e p) (matrixFm e q)
  | .all _=>.bot

-- The formulas below are the actual source matrices; witness registers
-- are substituted by the exact numerical producers before reification.
def matrixEnv (xs : List Tm) (i : Nat) : Tm := xs[i]?.getD (.var i)

omit [Aperture.PRA.Model M] in
theorem tagFmHolds (ν : Nat→M) (tag : Nat) (xs : List Tm) :
    (tagFm tag xs).holds ν ↔ at2 (extendedCheckPR prefixOtherPR) (lit tag) ((packTm xs).val ν)=Aperture.PRA.O := by
  simp only [tagFm,Fm.holds,tagTmVal,Tm.valSucc,Tm.valZero]
  rfl

theorem prefixBoundDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var prefixBoundMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 7 [.var 3,.var 2,.var 1,.var 0])
    (tagFm 8 [.var 2,.var 3,.var 0])).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,varTmVal,tag7Model,tag8Model]
  exact extLEOfGraphM _ _ _ _

theorem domainPrefixLegalDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var domainPrefixLegalMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 10 [.var 1,.var 0]) (.imp (legalFm (.var 0)) (legalFm (.var 1)))).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,varTmVal,tag10Model,legalFmHolds]
  exact prefixLegalM _ _

theorem domainPrefixMemberDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var domainPrefixMemberMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 10 [.var 2,.var 1]) (.imp (tagFm 11 [.var 0,.var 2]) (tagFm 11 [.var 0,.var 1]))).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,varTmVal,tag10Model,tag11Model]
  exact prefixMemberM _ _ _

theorem domainExtensionMemberDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var domainExtensionMemberMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 7 [.var 3,.var 2,.var 1,.var 0]) (tagFm 11 [.var 2,.var 0])).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,varTmVal,tag7Model,tag11Model]
  exact prefixExtensionMemberM _ _ _ _

theorem appendPrefixDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var appendPrefixMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 6 [.var 2,.var 1,.var 0]) (tagFm 10 [.var 2,.var 0])).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,varTmVal,tag6Model,tag10Model]
  intro h; rw [appendOneValue] at h
  rw [←h]; exact prefixAppend _ _

theorem repeatBaseDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm Tm.var repeatBaseMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 9 [.var 2,.var 1,.zero,.var 0]) (.eq (.var 0) (.var 2))).holds ν
  simp only [Fm.holds,tagFmHolds,packTmCons,packTmNil,Tm.valZero,varTmVal,tag9Model]
  intro h
  rw [repeatPrefixZeroM] at h; exact h.symm

def repeatStepEnv : Nat→Tm := matrixEnv [.three Buchholz.repeatPrefixPR (.var 5) (.var 4) (.var 3)]

theorem repeatStepDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm repeatStepEnv repeatStepMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (.eq (.succ (.var 3)) (.var 2))
    (.imp (tagFm 9 [.var 5,.var 4,.var 2,.var 1])
      ((tagFm 9 [.var 5,.var 4,.var 3,.three Buchholz.repeatPrefixPR (.var 5) (.var 4) (.var 3)]).conj
      (tagFm 6 [.three Buchholz.repeatPrefixPR (.var 5) (.var 4) (.var 3),.var 4,.var 1])))).holds ν
  simp only [Fm.holds,Fm.holdsConj,tagFmHolds,packTmCons,packTmNil,Tm.valSucc,Tm.valThree,varTmVal,tag9Model,tag6Model]
  intro hs hw
  exact ⟨True.intro,(repeatPrefixStepM _ _ _).trans (hs.symm ▸ hw)⟩

def headEnv : Nat→Tm := matrixEnv [.one Buchholz.principalHeadPR (.var 1)]

theorem headDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm headEnv headMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (Fm.eq (.var 1) .zero).neg
    ((tagFm 11 [.one Buchholz.principalHeadPR (.var 1),.var 1]).conj
      (tagFm 8 [.one Buchholz.principalHeadPR (.var 1),.zero,.var 1]))).holds ν
  simp only [Fm.holds,Fm.holdsNeg,Fm.holdsConj,tagFmHolds,packTmCons,packTmNil,Tm.valZero,Tm.valOne,varTmVal,tag11Model,tag8Model]
  exact firstHeadWitnessM _

def prefixExistenceEnv : Nat→Tm := matrixEnv [
    .two Buchholz.decomposeTailPR (.var 5) (.var 2),
    .two Buchholz.decomposeHeadPR (.var 5) (.var 2)]

theorem prefixExistenceDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm prefixExistenceEnv prefixMatrix) := by
  apply complete
  intro M o m _ ν _
  change (Fm.imp (tagFm 6 [.var 5,.var 4,.var 3])
    (.imp (compareFm (.var 2) (.var 3)) (.imp (compareFm (.var 2) (.var 5)).neg
      (.imp (Fm.eq (.var 2) (.var 5)).neg
        ((tagFm 2 [.two Buchholz.decomposeHeadPR (.var 5) (.var 2),.var 4]).conj
          (tagFm 7 [.var 5,.two Buchholz.decomposeHeadPR (.var 5) (.var 2),
            .two Buchholz.decomposeTailPR (.var 5) (.var 2),.var 2])))))).holds ν
  simp only [Fm.holds,Fm.holdsNeg,Fm.holdsConj,compareFm,tagFmHolds,packTmCons,packTmNil,
    Tm.valSucc,Tm.valZero,Tm.valTwo,varTmVal,tag6Model,tag7Model,principalLTTagModel]
  intro ha h k e
  rw [←ha] at h
  exact decomposePrefixM _ _ _ h k e

def splitEnv : Nat→Tm := matrixEnv [
    .three Buchholz.splitTailPR (.var 6) (.var 5) (.var 4),
    .three Buchholz.splitHeadPR (.var 6) (.var 5) (.var 4),
    .three Buchholz.splitPrefixPR (.var 6) (.var 5) (.var 4),
    .three Buchholz.splitCountPR (.var 6) (.var 5) (.var 4)]

theorem splitDerives :
    Aperture.PRA.Object.Derives plain [] (matrixFm splitEnv splitBoundMatrix) := by
  apply complete
  intro M o m _ ν _
  let t := Tm.three Buchholz.splitTailPR (.var 6) (.var 5) (.var 4)
  let b := Tm.three Buchholz.splitHeadPR (.var 6) (.var 5) (.var 4)
  let v := Tm.three Buchholz.splitPrefixPR (.var 6) (.var 5) (.var 4)
  let n := Tm.three Buchholz.splitCountPR (.var 6) (.var 5) (.var 4)
  change (Fm.imp (tagFm 8 [.var 5,.var 6,.var 4]) (.imp (legalFm (.var 4))
    ((tagFm 9 [.var 6,.var 5,n,v]).conj
      ((tagFm 10 [v,.var 4]).conj (.imp (Fm.eq (.var 4) v).neg ((tagFm 2 [b,.var 5]).conj (tagFm 7 [v,b,t,.var 4]))))))).holds ν
  simp only [Fm.holds,Fm.holdsNeg,Fm.holdsConj,legalFmHolds,tagFmHolds,packTmCons,packTmNil,
    Tm.valThree,varTmVal,tag8Model,tag9Model,tag10Model,tag7Model,principalLTTagModel,t,b,v,n]
  intro h hl
  have hs := splitBoundWitnessM _ _ _ hl h
  dsimp only at hs
  refine ⟨hs.1,hs.2.1,?_⟩
  intro e
  exact hs.2.2.resolve_left e

#print axioms prefixBoundDerives
#print axioms domainPrefixLegalDerives
#print axioms domainPrefixMemberDerives
#print axioms domainExtensionMemberDerives
#print axioms appendPrefixDerives
#print axioms repeatBaseDerives
#print axioms repeatStepDerives
#print axioms headDerives
#print axioms prefixExistenceDerives
#print axioms splitDerives
end ParameterFreeReaders.ObjectID.PRAModel
