import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinReadoutChange

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def towerMarkerProgram : PR 1:=.recN (inc (pair .zero .zero)) (inc (pair (.proj 0) .zero))

def towerMarkerM (j:M):=at1 towerMarkerProgram j

theorem towerMarkerZero : towerMarkerM (Z:M)=consN Z Z:=by
  unfold towerMarkerM at1 towerMarkerProgram
  rw [Equations.recZ,incE,pairE,Equations.zero];rfl

theorem towerMarkerSucc (j:M):towerMarkerM (S j)=consN (towerMarkerM j) Z:=by
  unfold towerMarkerM at1 towerMarkerProgram
  rw [Equations.recS,incE,pairE,Equations.proj,Equations.zero];rfl

theorem towerMarkerValid (j:M):validM (towerMarkerM j)=O:=by
  refine Model.induction (fun j=>validM (towerMarkerM j)=O)
    (by unfold towerMarkerM validM;pra_matrix) ?_ ?_ j
  · rw [towerMarkerZero,validCons,validZero]
    simp only [show (O:M)≠Z from Equations.nz _,ite_false,ite_true]
  · intro i ih
    rw [towerMarkerSucc,validCons,ih,validZero]
    simp only [show (O:M)≠Z from Equations.nz _,ite_false,ite_true]

theorem towerMarkerNZ(j:M):towerMarkerM j≠Z:=by
  by_cases z:j=Z
  · rw [z,towerMarkerZero,consN];exact Equations.nz _
  · rw [←pos z,towerMarkerSucc,consN];exact Equations.nz _

theorem towerMarkerIncreasing (j:M):lessM (towerMarkerM j) (towerMarkerM (S j))=O:=by
  refine Model.induction (fun i=>lessM (towerMarkerM i) (towerMarkerM (S i))=O)
    (by unfold towerMarkerM lessM;pra_matrix) ?_ ?_ j
  · rw [towerMarkerSucc,towerMarkerZero]
    exact lessOfHeads _ _ _ _ (lessZeroLeft _ (Equations.nz _))
  · intro i ih;rw [towerMarkerSucc i,towerMarkerSucc (S i)]
    exact lessOfHeads _ _ _ _ ih

theorem readoutZero (b:M):readoutM b Z=Z:=by rw [readoutEqModel,foldDigitZero]

theorem repeatOne (e r:M):repeatM O e r=consN e r:=by
  change repeatM (S Z) e r=_
  rw [repeatSucc,repeatZero]

theorem readoutPower (b e:M)(large:O<ₚb):
    readoutM b (powerM e b)=consN (readoutM b e) Z:=by
  have bn:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  have pn:powerM e b≠Z:=powerPositive _ _ bn
  have app:=readoutAppendDigit b e O Z large large (by rw [←pos pn];exact leSucc (leZ _))
  rw [addZero,mulMOneLeft,readoutZero,repeatOne] at app
  exact app

theorem readoutTower (b j:M)(large:O<ₚb):readoutM b (towerM j b)=towerMarkerM j:=by
  refine Model.induction (fun i=>readoutM b (towerM i b)=towerMarkerM i)
    (by unfold readoutM towerM towerMarkerM;pra_matrix) ?_ ?_ j
  · rw [towerZero,towerMarkerZero,←powerZero b,readoutPower _ _ large,readoutZero]
  · intro i ih
    rw [towerSucc,readoutPower _ _ large,ih,towerMarkerSucc]

theorem markerInitial (n:M):markerM n Z=towerMarkerM (S n):=by
  rw [markerEq,addZ,runZero,readoutTower _ _ (leSucc (leSucc (leZ n)))]

theorem runZeroAbsorbs (n i:M)(h:runM n i=Z):runM n (S i)=Z:=by
  rw [runSucc,h,changeZero,predZ]

theorem markerCut (n i:M):lessM (markerM n i) (towerMarkerM (S (S n)))=O:=by
  refine Model.induction (fun j=>lessM (markerM n j) (towerMarkerM (S (S n)))=O)
    (by unfold markerM towerMarkerM lessM;pra_matrix) ?_ ?_ i
  · rw [markerInitial];exact towerMarkerIncreasing _
  · intro j ih
    by_cases z:runM n j=Z
    · rw [markerEq,runZeroAbsorbs _ _ z,readoutZero]
      exact lessZeroLeft _ (towerMarkerNZ _)
    · exact lessTrans _ _ _ (runMarkerDescent n j z) ih

/-- Cutting below the next tower is equivalent to cutting the head below
the previous tower. The comparator is unchanged, and the lower zero
case is separate. -/
theorem towerCutCons (j e r:M):
    lessM (consN e r) (towerMarkerM (S j))=O ↔ lessM e (towerMarkerM j)=O:=by
  rw [towerMarkerSucc,lessCons]
  by_cases eq:e=towerMarkerM j
  · rw [ite_eq_left eq,lessZeroRight,eq,lessIrreflexive]
  · rw [ite_eq_right eq]

#print axioms readoutTower
#print axioms markerCut
#print axioms towerCutCons
end OrdinalProperties.Goodstein.Model
