import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeTreeOps
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentials
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericTerms
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed (cn cnIter cnSucc)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {Ps As Pt At : Ty}

/-- Add a prefix of proper term binders without changing the actual term
type, for use in the lexical package templates. -/
def weakenPrefix {A : Ty} (t : Tm g Δ Γ A) (l : List Ty) : Tm g Δ (l++Γ) A :=
  match l with
  | []=>t
  | a::l=>(weakenPrefix t l).weak a

/-- Actual lexical high handler for transport from source to target.
It takes the already established reverse maps at lower domain tags. -/
def localHigh (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star)
    (back : Tm g Δ Γ (arrows [CN,At] As)) :
    Tm g Δ Γ (arrows [CN,.arr Ps At] At) := by
  let H := Ty.arr Ps At
  have hH : Graded g Δ H .star := .arr hpS haT
  let C := H::CN::Γ
  let b : Tm g Δ C CN := Tm.var 1 rfl (cnGraded _ _)
  let t := Package.unpack (weakenPrefix mT [H,CN]) hpT haT
  let handler : Tm g Δ C (.arr Pt At) := by
    let S := Pt::C
    let src := Package.unpack (weakenPrefix mS [Pt,H,CN]) hpS haS
    let tgt := Package.unpack (weakenPrefix mT [Pt,H,CN]) hpT haT
    let j : Tm g Δ S CN := Tm.var 2 rfl (cnGraded _ _)
    let f : Tm g Δ S H := Tm.var 1 rfl hH
    let x : Tm g Δ S Pt := Tm.var 0 rfl hpT
    let valueT : Tm g Δ S At := (tgt.extract.app j).app x
    let aS : Tm g Δ S As := ((weakenPrefix back [Pt,H,CN]).app j).app valueT
    exact Tm.lam hpT (f.app (src.vec.app aS))
  exact Tm.lam (cnGraded _ _) (Tm.lam hH ((t.high.app b).app handler))

/-- The local forward transport at one decorated tag is a source fold
with the target operations. Only lower-domain reverse maps occur in
its higher handler, exactly as in the paper's (4.8). -/
def localMap (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star)
    (back : Tm g Δ Γ (arrows [CN,At] As)) : Tm g Δ Γ (.arr As At) := by
  let src := Package.unpack (mS.weak As) hpS haS
  let tgt := Package.unpack (mT.weak As) hpT haT
  let h := localHigh mS mT hpS haS hpT haT back
  exact Tm.lam haS (packageFold src haT tgt.zero tgt.succ tgt.num (h.weak As) (Tm.var 0 rfl haS))

def Maps (As At : Ty) : Ty := record [.arr As At,.arr At As]

theorem mapFieldsG (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) :
    ∀ a ∈ [.arr As At,.arr At As], Graded g Δ a .star := by
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .arr haS haT
  · exact .arr haT haS

theorem mapsG (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) :
    Graded g Δ (Maps As At) .star := recordG (mapFieldsG haS haT)

def mkMaps (f : Tm g Δ Γ (.arr As At)) (r : Tm g Δ Γ (.arr At As))
    (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) : Tm g Δ Γ (Maps As At) :=
  mkRecord (.cons f (.cons r .nil)) (mapFieldsG haS haT)

def getForward (p : Tm g Δ Γ (Maps As At)) (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) :
    Tm g Δ Γ (.arr As At) := project p (.first _ _) (mapFieldsG haS haT)
def getReverse (p : Tm g Δ Γ (Maps As At)) (haS : Graded g Δ As .star) (haT : Graded g Δ At .star) :
    Tm g Δ Γ (.arr At As) := project p (.next (.first _ _)) (mapFieldsG haS haT)

/-- Build both local directions from an already folded lower-tag table. -/
def localMaps (mS : Tm g Δ Γ (M Ps As)) (mT : Tm g Δ Γ (M Pt At))
    (hpS : Graded g Δ Ps .star) (haS : Graded g Δ As .star)
    (hpT : Graded g Δ Pt .star) (haT : Graded g Δ At .star)
    (low : Tm g Δ Γ (.arr CN (Maps As At))) :
    Tm g Δ Γ (Maps As At) := by
  let r := Tm.lam (cnGraded _ _) (getReverse ((low.weak CN).app (Tm.var 0 rfl (cnGraded _ _))) haS haT)
  let f := Tm.lam (cnGraded _ _) (getForward ((low.weak CN).app (Tm.var 0 rfl (cnGraded _ _))) haS haT)
  exact mkMaps (localMap mS mT hpS haS hpT haT r) (localMap mT mS hpT haT hpS haS f) haS haT

#print axioms localHigh
#print axioms localMap
#print axioms localMaps
end NativeLongAsk.IterativeCollapseTerms
