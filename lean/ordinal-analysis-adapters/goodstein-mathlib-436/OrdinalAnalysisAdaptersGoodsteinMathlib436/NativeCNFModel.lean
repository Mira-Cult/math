import PAAnalysis.OrdinalCoding
import PRALogic.ModelAutomation.PackedCourse

/-! Defining equations for the actual PAAnalysis numerical CNF
comparison in arbitrary PRA models. There is no recursion on an
externally decoded standard ordinal. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open FiniteTrace.PRCourse
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def lessM (a b:M) :=at2 rawLess a b
def validM (a:M) :=at1 validCode a

theorem pairStrictBoth (a b x y:M) (ha:a<ₚx) (hb:b<ₚy) : pairN a b<ₚpairN x y := by
  have al : a≤ₚx:=leTrans (leStep _) ha
  have bl : b≤ₚy:=leTrans (leStep _) hb
  have sum : a⊕ₚb≤ₚx⊕ₚy :=leTrans (leAddRight al b) (leAddLeft x bl)
  unfold pairN
  change S (tri (a⊕ₚb)⊕ₚb)≤ₚtri (x⊕ₚy)⊕ₚy
  rw [←addS]
  exact leTrans (leAddRight (triMono sum) (S b)) (leAddLeft _ hb)

theorem lessCourse (a b:M) : lessM a b=courseM compareStep (pairN a b) := by
  unfold lessM at2 rawLess
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

theorem expPairModel (e r f s tab:M) :
    at2 expPair (pairN (consN e r) (consN f s)) tab=pairN e f := by
  unfold expPair expCode leftArg rightArg at2
  simp only [pairE,oneE,predE,Equations.proj]
  change pairN (F (P (F (pairN (consN e r) (consN f s)))))
    (F (P (G (pairN (consN e r) (consN f s)))))=_
  rw [fstPair,sndPair]
  simp only [consN,predS,fstPair]

theorem tailPairModel (e r f s tab:M) :
    at2 tailPair (pairN (consN e r) (consN f s)) tab=pairN r s := by
  unfold tailPair tailCode leftArg rightArg at2
  simp only [pairE,oneE,predE,Equations.proj]
  change pairN (G (P (F (pairN (consN e r) (consN f s)))))
    (G (P (G (pairN (consN e r) (consN f s)))))=_
  rw [fstPair,sndPair]
  simp only [consN,predS,sndPair]

theorem lessZeroRight (a:M) : lessM a Z=Z := by
  rw [lessCourse,courseEqM]
  unfold at2 compareStep rightArg
  rw [chooseE,oneE,Equations.proj]
  change cond (G (pairN a Z)) _ _=Z
  rw [sndPair,condZ,Equations.zero]

theorem lessZeroLeft (b:M) (hb:b≠Z) : lessM Z b=O := by
  rw [lessCourse,courseEqM]
  unfold at2 compareStep rightArg leftArg
  rw [chooseE,oneE,Equations.proj]
  change cond (G (pairN Z b)) _ _=O
  rw [sndPair,condNZ hb,chooseE,oneE,Equations.proj]
  change cond (F (pairN Z b)) _ _=O
  rw [fstPair,condZ,constE]
  rfl

theorem lessCons (e r f s:M) : lessM (consN e r) (consN f s)=
    if e=f then lessM r s else lessM e f := by
  rw [lessCourse,courseEqM]
  let q:=pairN (consN e r) (consN f s)
  let tab:=tableM compareStep q
  have hl:at2 expPair q tab<ₚq:=by
    rw [expPairModel]
    exact pairStrictBoth e f (consN e r) (consN f s)
      (leSucc (fstSmall e r)) (leSucc (fstSmall f s))
  have hr:at2 tailPair q tab<ₚq:=by
    rw [tailPairModel]
    exact pairStrictBoth r s (consN e r) (consN f s)
      (leSucc (sndSmall e r)) (leSucc (sndSmall f s))
  have eq:at2 compareStep q tab =
      if e=f then at2 (prev tailPair) q tab else at2 (prev expPair) q tab := by
    unfold compareStep at2 rightArg leftArg expCode
    rw [chooseE,oneE,Equations.proj]
    change cond (G q) _ _=_
    rw [show G q=consN f s from sndPair _ _]
    rw [show cond (consN f s) _ _=_ from condS (pairN f s) _ _]
    rw [chooseE,oneE,Equations.proj]
    change cond (F q) _ _=_
    rw [show F q=consN e r from fstPair _ _]
    rw [show cond (consN e r) _ _=_ from condS (pairN e r) _ _]
    rw [eqIfE']
    simp only [oneE,predE,Equations.proj]
    change (if F (P (F q))=F (P (G q)) then _ else _) =_
    rw [show F q=consN e r from fstPair _ _,show G q=consN f s from sndPair _ _]
    simp only [consN,predS,fstPair]
  change at2 compareStep q tab=_
  rw [eq,prevCorrectM compareStep tailPair q hr,prevCorrectM compareStep expPair q hl,tailPairModel,expPairModel,←lessCourse,←lessCourse]

theorem validZero : validM (Z:M)=O := by
  unfold validM validCode
  change courseM validStep Z=O
  rw [courseEqM]
  unfold at2 validStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=O
  rw [condZ,constE];rfl

theorem validCons (e r:M) : validM (consN e r)=
    if validM e=Z then Z else if validM r=Z then Z else
      if r=Z then O else if lessM e (F (P r))=Z then O else Z := by
  change courseM validStep (consN e r)=_
  rw [courseEqM]
  let q:=consN e r
  let tab:=tableM validStep q
  have eh:at2 currentExp q tab=e:=by
    unfold currentExp expCode at2
    rw [oneE,oneE,predE,Equations.proj]
    change F (P (consN e r))=e
    rw [consN,predS,fstPair]
  have rh:at2 currentTail q tab=r:=by
    unfold currentTail tailCode at2
    rw [oneE,oneE,predE,Equations.proj]
    change G (P (consN e r))=r
    rw [consN,predS,sndPair]
  have he:at2 currentExp q tab<ₚq:=by rw [eh];exact leSucc (fstSmall e r)
  have hr:at2 currentTail q tab<ₚq:=by rw [rh];exact leSucc (sndSmall e r)
  have ev:at2 (prev currentExp) q tab=validM e:=by
    rw [prevCorrectM validStep currentExp q he,eh];rfl
  have rv:at2 (prev currentTail) q tab=validM r:=by
    rw [prevCorrectM validStep currentTail q hr,rh];rfl
  have cmp:at2 (two rawLess currentExp (expCode currentTail)) q tab=lessM e (F (P r)):=by
    unfold at2
    rw [twoE]
    change at2 rawLess (at2 currentExp q tab) (at2 (expCode currentTail) q tab)=_
    rw [eh]
    have rr:at2 (expCode currentTail) q tab=F (P r):=by
      unfold at2 expCode
      rw [oneE,oneE,predE]
      change F (P (at2 currentTail q tab))=_
      rw [rh]
    rw [rr];rfl
  change at2 validStep q tab=_
  unfold validStep at2
  rw [chooseE,Equations.proj]
  change cond q _ _=_
  have qnz:q≠Z:=Equations.nz _
  rw [condNZ qnz]
  rw [chooseE,Equations.zero]
  change cond (at2 (prev currentExp) q tab) Z _=_
  rw [ev]
  by_cases ve:validM e=Z
  · rw [ve,condZ];simp
  · rw [condNZ ve,ite_eq_right ve]
    rw [chooseE,Equations.zero]
    change cond (at2 (prev currentTail) q tab) Z _=_
    rw [rv]
    by_cases vr:validM r=Z
    · rw [vr,condZ];simp
    · rw [condNZ vr,ite_eq_right vr]
      rw [chooseE,constE]
      change cond (at2 currentTail q tab) O _=_
      rw [rh]
      by_cases rz:r=Z
      · rw [rz,condZ];simp
      · rw [condNZ rz,ite_eq_right rz]
        rw [chooseE,constE,Equations.zero]
        change cond (at2 (two rawLess currentExp (expCode currentTail)) q tab) O Z=_
        rw [cmp]
        by_cases c:lessM e (F (P r))=Z
        · rw [c,condZ];simp
        · rw [condNZ c,ite_eq_right c]

#print axioms lessCons
#print axioms validCons
end BeeperPA.Ordinal.Coding.Model
