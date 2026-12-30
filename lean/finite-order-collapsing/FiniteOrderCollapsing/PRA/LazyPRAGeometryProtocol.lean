import FiniteOrderCollapsing.PRA.LazyPRAGeometryDescent
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def initialM (a : M) := at1 initialShadowPR a
def replyPrefixM (a rs : M) := at2 replyPrefixPR a rs

theorem initialModelE (a : M) : initialM a=S (evalStateM a (nodeM 4 []) (prefixSlotM Z (lit 1) zeroReceiptM) Z (nodeM 0 [])) := by
  unfold initialM at1 initialShadowPR envNilPR prefixSlotM
  simp only [incE,mkPRE,List.map_cons,List.map_nil,Equations.proj,Equations.zero,push,Fin.cases_zero,
    packE,numPRE,zeroReceiptE,appendNilM]
  rfl

theorem initialGeo (a : M) : goodShadowM (P (initialM a)) := by
  rw [initialModelE,predS]
  apply goodEval _ _ _ _ _ (geoKBuild .done) _ shapeEnvNil shapeKDone
  rw [boundaryDone]
  exact geoBelowSlots _ _ _ _ _ (litLtM 0 1 (by decide))

theorem repliesStepE (s : M) :
  at1 repliesStepPR s=if F s=Z then s else pairN (tail (F s)) (if G s=Z then Z else shadowStepM (head (F s)) (P (G s))) := by
  unfold at1 repliesStepPR
  simp only [chooseE,condIf,oneE,fE,gE,twoE,Equations.proj,Equations.zero,push,Fin.cases_zero,headE,tailE,pairE,predE]
  rfl

def goodOptM (s : M) := s=Z ∨ goodShadowM (P s)

theorem goodReplies (s : M) (h : goodOptM (G s)) : goodOptM (G (at1 repliesStepPR s)) := by
  rw [repliesStepE]
  split
  · exact h
  · rw [sndPair]
    split
    · exact Or.inl rfl
    · rename_i hn
      have hg := h.resolve_left hn
      rcases geoShapeStep (head (F s)) (P (G s)) hg with hz|hh
      · exact Or.inl hz
      · exact Or.inr hh.1

theorem replyPrefixE (a rs : M) : replyPrefixM a rs=G (run repliesStepPR rs (pairN rs (initialM a))) := by
  unfold replyPrefixM at2 replyPrefixPR
  simp only [oneE,twoE,gE,pairE,Equations.proj,push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,iterE]
  rfl

theorem replyPrefixGood (a rs : M) : goodOptM (replyPrefixM a rs) := by
  rw [replyPrefixE]
  refine Model.induction (fun i => goodOptM (G (run repliesStepPR i (pairN rs (initialM a)))))
    (by unfold goodOptM goodShadowM geoShadowM shapeShadowM initialM;pra_matrix) ?_ ?_ rs
  · rw [runZ,sndPair];exact Or.inr (initialGeo a)
  · intro i ih;rw [runS];exact goodReplies _ ih

theorem monitorModelE (a rs n : M) :
    at3 descentMonitorPR a rs n =
    let cur := replyPrefixM a rs
    let nxt := shadowStepM n (P cur)
    if cur=Z then O else if nxt=Z then O
    else LazyPRCompare.belowM (markerTagsM (P nxt)) (markerTagsM (P cur)) := by
  unfold at3 descentMonitorPR
  simp only [chooseE,condIf,oneE,twoE,numPRE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ,predE]
  rfl

theorem monitorModel (a rs n : M) : at3 descentMonitorPR a rs n=O := by
  rw [monitorModelE]
  dsimp only
  split
  · rfl
  · rename_i hn
    have hg := (replyPrefixGood a rs).resolve_left hn
    rcases geoShapeStep n (P (replyPrefixM a rs)) hg with hz|hh
    · simp only [hz,eq_self,ite_true]
    · by_cases ht : shadowStepM n (P (replyPrefixM a rs))=Z
      · simp only [ht,eq_self,ite_true]
      · simp only [ht,ite_false];exact hh.2

open Aperture.PRA.Object

def descentMatrix : Fm := .eq (Tm.three descentMonitorPR (.var 0) (.var 1) (.var 2)) (.succ .zero)

theorem literalDescentDerives : Derives plain [] descentMatrix := by
  apply complete
  intro M _ _ _ ν _
  simp only [descentMatrix,Fm.holds,Tm.valThree,Tm.valSucc,Tm.valZero,Tm.val]
  exact monitorModel (ν 0) (ν 1) (ν 2)

def closedDescentMatrix : Fm := .imp (.eq (Tm.one closedSourcePR (.var 0)) (.succ .zero)) descentMatrix

theorem literalClosedDescentDerives : Derives plain [] closedDescentMatrix := by
  apply complete
  intro M _ _ _ ν _
  simp only [closedDescentMatrix,descentMatrix,Fm.holds,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  intro _
  exact monitorModel (ν 0) (ν 1) (ν 2)

#print axioms initialGeo
#print axioms replyPrefixGood
#print axioms monitorModel
#print axioms literalDescentDerives
#print axioms literalClosedDescentDerives
end
end FiniteTrace.LazyNumeric

