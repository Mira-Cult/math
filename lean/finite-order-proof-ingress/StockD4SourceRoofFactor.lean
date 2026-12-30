import StockD4GuardWidth
import StockModelCutInference

/-! Exact actual guarded target roofs for packed original source sequent
sectors. No use of Std Nat or typed source reification. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4SourceRoofFactor
open Bridge Code StockSponsor.PRA
open StockSponsor.Static (binary Rep Scope)
open StockSponsor.Static.Occurrence (inputWord target inferAt)
open StockD4OldRootSigned (FmPR pMap nMap rootG aPR sPR roof_bytes s_eval c_eval)
open StockModelEmptyGuardRoster (one_m two_m src_m binary_m first_m second_m)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRArithmetic (field)
open StockSponsor.Graph.Numeric (cat)
open StockRawAppend (app app_cons)
open StockModelOrderedCat (cat_is_app app_assoc size size_cons len_app len_map)
open StockModelCutInference (seqM fields)
open StockWordFields (nth)
variable {M : Type} [Ops M] [Model M]

def posList (X w : M) : M := at2 (mapVec (binary pMap)) X w
def negList (X w : M) : M := at2 (mapVec (binary nMap)) X w

theorem pos_eval (x p c b : M) :
    at2 (binary pMap) x (pairN p (pairN c b)) = sPosM (at1 FmPR (pairN x b)) := by
  rw [binary_m]
  change at1 (pNode1 17 (one FmPR
    (pair (one first (.proj 0)) (one inputWord.second.second.out.pr (one second (.proj 0))))))
    (pairN x (pairN p (pairN c b))) = _
  let v := push (pairN x (pairN p (pairN c b))) Fin.elim0
  have v0 : v 0 = pairN x (pairN p (pairN c b)) := rfl
  change eval _ v = _
  rw [pNode1E,oneE,pairE,oneE,Equations.proj,v0,fE,fstPair,oneE,oneE,Equations.proj,v0,gE,sndPair]
  change sPosM (at1 FmPR (pairN x (at1 inputWord.second.second.out.pr (pairN p (pairN c b))))) = _
  rw [s_eval]

theorem neg_eval (x p c b : M) :
    at2 (binary nMap) x (pairN p (pairN c b)) = sNegM (at1 FmPR (pairN x b)) := by
  rw [binary_m]
  change at1 (pNode1 18 (one FmPR
    (pair (one first (.proj 0)) (one inputWord.second.second.out.pr (one second (.proj 0))))))
    (pairN x (pairN p (pairN c b))) = _
  let v := push (pairN x (pairN p (pairN c b))) Fin.elim0
  have v0 : v 0 = pairN x (pairN p (pairN c b)) := rfl
  change eval _ v = _
  rw [pNode1E,oneE,pairE,oneE,Equations.proj,v0,fE,fstPair,oneE,oneE,Equations.proj,v0,gE,sndPair]
  change sNegM (at1 FmPR (pairN x (at1 inputWord.second.second.out.pr (pairN p (pairN c b))))) = _
  rw [s_eval]

theorem pos_list (X p q c d b : M) : posList X (pairN p (pairN c b)) =
    posList X (pairN q (pairN d b)) := by
  unfold posList
  apply StockD4GuardWidth.map_congr
  intro i
  rw [pos_eval,pos_eval]

theorem neg_list (X p q c d b : M) : negList X (pairN p (pairN c b)) =
    negList X (pairN q (pairN d b)) := by
  unfold negList
  apply StockD4GuardWidth.map_congr
  intro i
  rw [neg_eval,neg_eval]

theorem pos_cons (a X p c b : M) :
    posList (consN a X) (pairN p (pairN c b)) =
      consN (sPosM (at1 FmPR (pairN a b))) (posList X (pairN p (pairN c b))) := by
  unfold posList
  rw [StockModelPackedMap.cons,pos_eval]

theorem neg_cons (a X p c b : M) :
    negList (consN a X) (pairN p (pairN c b)) =
      consN (sNegM (at1 FmPR (pairN a b))) (negList X (pairN p (pairN c b))) := by
  unfold negList
  rw [StockModelPackedMap.cons,neg_eval]

theorem parts (w X Y : M) (h : at1 inferAt.out.pr w = seqM X Y) :
    at1 target.out.pr w = app (app (at1 rootG w) (posList X w)) (negList Y w) := by
  have h0 : at1 aPR w = X := by
    let v := push w Fin.elim0
    change eval (field inferAt.out.pr 0) v = _
    rw [StockWordFields.field_model]
    change nth (at1 inferAt.out.pr w) 0 = _
    rw [h,(fields _ _).1]
  have h1 : at1 sPR w = Y := by
    let v := push w Fin.elim0
    change eval (field inferAt.out.pr 1) v = _
    rw [StockWordFields.field_model]
    change nth (at1 inferAt.out.pr w) 1 = _
    rw [h,(fields _ _).2]
  rw [roof_bytes,h0,h1,cat_is_app,cat_is_app]
  rfl

theorem sizes (X Y w : M) :
    size (posList X w) = size X ∧ size (negList Y w) = size Y :=
  ⟨len_map _ _ _,len_map _ _ _⟩

#print axioms parts
#print axioms pos_list
#print axioms neg_cons
end Aperture.PRA.StockD4SourceRoofFactor
