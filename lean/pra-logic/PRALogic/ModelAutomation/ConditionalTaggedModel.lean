import PRALogic.ModelAutomation.ConditionalOrder

/-! Literal parity/quotient coding for the two tagged blocks of the
conditional-order construction. The proof works at arbitrary PRA
model numbers, so an accepted proof yields descending even codes
inside every right-hand cut. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.ConditionalOrder
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed

def parityProgram : PR 1 := .recN .zero (chooseZero (.proj 0) (constant 1) .zero)
def halfProgram : PR 1 := .recN .zero (chooseZero (one parityProgram (.proj 1)) (.proj 0) (inc (.proj 0)))
def doubleProgram : PR 1 := add (.proj 0) (.proj 0)
def doubledSum : PR 2 := one doubleProgram plus

def tagDomain (dom : PR 1) : PR 1 :=
  chooseZero parityProgram (constant 1) (one dom halfProgram)
def tagLess (l r : PR 2) : PR 2 :=
  chooseZero (one parityProgram (.proj 0))
    (chooseZero (one parityProgram (.proj 1))
      (two l (one halfProgram (.proj 0)) (one halfProgram (.proj 1))) (constant 1))
    (chooseZero (one parityProgram (.proj 1)) .zero
      (two r (one halfProgram (.proj 0)) (one halfProgram (.proj 1))))

def tagRightCut (dom : PR 1) (l r : PR 2) : PR 2 :=
  eqIf (one (tagDomain dom) (.proj 0)) (constant 1)
    (two (tagLess l r) (.proj 0) (inc (one doubleProgram (.proj 1)))) .zero

section Model
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem parityZero : at1 parityProgram (Z:M)=Z := by
  unfold at1 parityProgram
  rw [Equations.recZ,Equations.zero]

theorem paritySucc (n : M) : at1 parityProgram (S n) =
    cond (at1 parityProgram n) O Z := by
  unfold at1 parityProgram
  rw [Equations.recS,chooseE,Equations.proj,constE,Equations.zero]
  rfl

theorem halfZero : at1 halfProgram (Z:M)=Z := by
  unfold at1 halfProgram; rw [Equations.recZ,Equations.zero]

theorem halfSucc (n:M) : at1 halfProgram (S n) =
    cond (at1 parityProgram n) (at1 halfProgram n) (S (at1 halfProgram n)) := by
  unfold at1 halfProgram
  rw [Equations.recS,chooseE,oneE,Equations.proj,Equations.proj,incE,Equations.proj]
  rfl

theorem doubleM (n:M) : at1 doubleProgram n = n⊕ₚn := by
  unfold at1 doubleProgram
  rw [addE,Equations.proj]
  rfl

theorem parityDouble (n : M) : at1 parityProgram (n⊕ₚn)=Z := by
  refine Model.induction (fun n=> at1 parityProgram (n⊕ₚn)=Z) (by pra_matrix) ?_ ?_ n
  · rw [addZ,parityZero]
  · intro n ih
    rw [addS,addSucc,paritySucc,paritySucc,ih,condZ]
    change cond (S Z) _ _ = _
    rw [condNZ (Equations.nz Z)]

theorem parityDoubleSucc (n : M) : at1 parityProgram (S (n⊕ₚn))=O := by
  rw [paritySucc,parityDouble,condZ]

theorem halfDouble (n:M) : at1 halfProgram (n⊕ₚn)=n := by
  refine Model.induction (fun n=>at1 halfProgram (n⊕ₚn)=n) (by pra_matrix) ?_ ?_ n
  · rw [addZ,halfZero]
  · intro n ih
    rw [addS,addSucc,halfSucc,parityDoubleSucc]
    change cond (S Z) _ _ = _
    rw [condNZ (Equations.nz Z),halfSucc,parityDouble,condZ,ih]

theorem halfDoubleSucc (n:M) : at1 halfProgram (S (n⊕ₚn))=n := by
  rw [halfSucc,parityDouble,condZ,halfDouble]

theorem tagDomainEven (dom:PR 1)(n:M) : at1 (tagDomain dom) (n⊕ₚn)=O:=by
  unfold at1 tagDomain
  rw [chooseE,constE]
  change cond (at1 parityProgram (n⊕ₚn)) O _ = O
  rw [parityDouble,condZ]

theorem tagEvenEven (l r:PR 2)(x y:M) :
    at2 (tagLess l r) (x⊕ₚx) (y⊕ₚy)=at2 l x y:=by
  unfold at2 tagLess
  rw [chooseE,oneE,Equations.proj]
  change cond (at1 parityProgram (x⊕ₚx)) _ _ = _
  rw [parityDouble,condZ,chooseE,oneE,Equations.proj]
  change cond (at1 parityProgram (y⊕ₚy)) _ _ = _
  rw [parityDouble,condZ,twoE,oneE,oneE,Equations.proj,Equations.proj]
  change at2 l (at1 halfProgram (x⊕ₚx)) (at1 halfProgram (y⊕ₚy)) = _
  rw [halfDouble,halfDouble]
  rfl

theorem tagEvenOdd (l r:PR 2)(x y:M) :
    at2 (tagLess l r) (x⊕ₚx) (S (y⊕ₚy))=O:=by
  unfold at2 tagLess
  rw [chooseE,oneE,Equations.proj]
  change cond (at1 parityProgram (x⊕ₚx)) _ _ = _
  rw [parityDouble,condZ,chooseE,oneE,Equations.proj]
  change cond (at1 parityProgram (S (y⊕ₚy))) _ _ = _
  rw [parityDoubleSucc]
  change cond (S Z) _ _ = _
  rw [condNZ (Equations.nz Z),constE]
  rfl

theorem tagRightCutEven (dom:PR 1)(l r:PR 2)(x a:M) :
    at2 (tagRightCut dom l r) (x⊕ₚx) a=O:=by
  unfold at2 tagRightCut
  rw [eqIfE',oneE,Equations.proj,constE]
  change (if at1 (tagDomain dom) (x⊕ₚx)=O then _ else _) = O
  rw [tagDomainEven,ite_eq_left rfl,twoE,Equations.proj,incE,oneE,Equations.proj]
  change at2 (tagLess l r) (x⊕ₚx) (S (at1 doubleProgram a)) = O
  rw [doubleM]
  exact tagEvenOdd _ _ _ _

theorem parityHalfDecomposition (n:M) :
    (at1 parityProgram n=Z ∧ n=at1 halfProgram n⊕ₚat1 halfProgram n) ∨
    (at1 parityProgram n=O ∧ n=S (at1 halfProgram n⊕ₚat1 halfProgram n)) := by
  refine Model.induction (fun n=> (at1 parityProgram n=Z ∧ n=at1 halfProgram n⊕ₚat1 halfProgram n) ∨
    (at1 parityProgram n=O ∧ n=S (at1 halfProgram n⊕ₚat1 halfProgram n))) (by pra_matrix) ?_ ?_ n
  · rw [parityZero,halfZero,addZ]
    exact Or.inl ⟨rfl,rfl⟩
  · intro n ih
    rcases ih with ⟨p,q⟩|⟨p,q⟩
    · simp only [paritySucc,halfSucc,p,condZ]
      exact Or.inr ⟨trivial,congrArg S q⟩
    · have nz : (O:M)≠Z := Equations.nz Z
      simp only [paritySucc,halfSucc,p,condNZ nz,addS,addSucc]
      exact Or.inl ⟨trivial,congrArg S q⟩

def tagLeftCut (dom : PR 1) (l r : PR 2) : PR 2 :=
  eqIf (one (tagDomain dom) (.proj 0)) (constant 1)
    (two (tagLess l r) (.proj 0) (one doubleProgram (.proj 1))) .zero

theorem leftCutLess (dom : PR 1) (l r : PR 2) (x m : M)
    (ok : at2 (tagLeftCut dom l r) x m=O) :
    at2 (tagLess l r) x (m⊕ₚm)=O := by
  unfold at2 tagLeftCut at ok
  rw [eqIfE',oneE,Equations.proj,constE] at ok
  change (if at1 (tagDomain dom) x=O then _ else _) = O at ok
  split at ok
  · rw [twoE,Equations.proj,oneE,Equations.proj,doubleM] at ok
    exact ok
  · rw [Equations.zero] at ok
    exact False.elim (Equations.nz Z ok.symm)

theorem leftCutEven (dom : PR 1) (l r : PR 2) (x m : M)
    (ok : at2 (tagLeftCut dom l r) x m=O) :
    x=at1 halfProgram x⊕ₚat1 halfProgram x ∧ at2 l (at1 halfProgram x) m=O := by
  have yes:=leftCutLess dom l r x m ok
  rcases parityHalfDecomposition x with ⟨p,e⟩|⟨p,e⟩
  · refine ⟨e,?_⟩
    conv at yes => lhs; arg 2; rw [e]
    rw [tagEvenEven] at yes
    exact yes
  · unfold at2 tagLess at yes
    rw [chooseE,oneE,Equations.proj] at yes
    change cond (at1 parityProgram x) _ _=O at yes
    rw [p] at yes
    change cond (S Z) _ _=O at yes
    rw [condNZ (Equations.nz Z),chooseE,oneE,Equations.proj] at yes
    change cond (at1 parityProgram (m⊕ₚm)) _ _=O at yes
    rw [parityDouble,condZ,Equations.zero] at yes
    exact False.elim (Equations.nz Z yes.symm)

theorem doubleStrict (x y : M) (h:x<ₚy):x⊕ₚx<ₚy⊕ₚy:=by
  change S (x⊕ₚx)≤ₚy⊕ₚy
  rw [←addSucc]
  exact leTrans (leAddRight h x) (leAddLeft y (leTrans (leStep _) h))

theorem leftOfEven (l r : PR 2) (x y : M)
    (cmp : at2 (tagLess l r) x (y⊕ₚy)=O) :
    x=at1 halfProgram x⊕ₚat1 halfProgram x ∧ at2 l (at1 halfProgram x) y=O := by
  rcases parityHalfDecomposition x with ⟨p,e⟩|⟨p,e⟩
  · refine ⟨e,?_⟩
    conv at cmp => lhs; arg 2; rw [e]
    rw [tagEvenEven] at cmp
    exact cmp
  · unfold at2 tagLess at cmp
    rw [chooseE,oneE,Equations.proj] at cmp
    change cond (at1 parityProgram x) _ _=O at cmp
    rw [p] at cmp
    change cond (S Z) _ _=O at cmp
    rw [condNZ (Equations.nz Z),chooseE,oneE,Equations.proj] at cmp
    change cond (at1 parityProgram (y⊕ₚy)) _ _=O at cmp
    rw [parityDouble,condZ,Equations.zero] at cmp
    exact False.elim (Equations.nz Z cmp.symm)

theorem finiteLeftCutStrict (p dom : PR 1) (r : PR 2) (x y m : M)
    (no:at1 (seenProgram p) m=Z)
    (dy:at2 (tagLeftCut dom (lessProgram p) r) y m=O)
    (cmp:at2 (tagLess (lessProgram p) r) x y=O):x<ₚy:=by
  obtain ⟨ey,ly⟩:=leftCutEven dom (lessProgram p) r y m dy
  let Y:=at1 halfProgram y
  have ylt : Y<ₚm := (finiteCutExact p _ _ no).mp ly
  have ny := seenFalseDown p Y m (leTrans (leStep _) ylt) no
  have edge:at2 (tagLess (lessProgram p) r) x (Y⊕ₚY)=O := by
    change at2 (tagLess (lessProgram p) r) x (at1 halfProgram y⊕ₚat1 halfProgram y)=O
    conv => lhs; arg 3; rw [←ey]
    exact cmp
  obtain ⟨ex,lt⟩:=leftOfEven (lessProgram p) r x Y edge
  have lt':= (finiteCutExact p _ _ ny).mp lt
  exact ex.symm ▸ ey.symm ▸ doubleStrict (at1 halfProgram x) Y lt'

theorem doubledSumExact (x n : M) : at2 doubledSum x n=(x⊕ₚn)⊕ₚ(x⊕ₚn):=by
  unfold at2 doubledSum
  rw [oneE]
  change at1 doubleProgram (at2 plus x n)=_
  rw [doubleM,show at2 plus x n=x⊕ₚn from by rw [addComm];rfl]

theorem taggedSumDescends (p:PR 1)(r:PR 2)(seed n:M)(hit:at1 p seed=O):
    at2 (tagLess (lessProgram p) r) (at2 doubledSum seed (S n)) (at2 doubledSum seed n)=O:=by
  rw [doubledSumExact,doubledSumExact,tagEvenEven,addS]
  exact tailDescends p seed n hit

end Model

namespace Object
open Aperture.PRA.Object
def taggedGraphDescentMatrix (p : PR 1) (r : PR 2) : Fm :=
  .imp (accepted p (.var 0))
    (.imp (.eq (Tm.two doubledSum (.var 0) (.var 1)) (.var 2))
      (.imp (.eq (Tm.two doubledSum (.var 0) (.succ (.var 1))) (.var 3))
        (.eq (Tm.two (tagLess (lessProgram p) r) (.var 3) (.var 2)) (.succ .zero))))

theorem literalTaggedGraphDescent (p : PR 1) (r : PR 2) :
    Derives plain [] (taggedGraphDescentMatrix p r) := by
  apply complete
  intro M _ _ Γ ν _
  simp only [taggedGraphDescentMatrix,accepted,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h a b
  change at1 p (ν 0)=O at h
  change at2 doubledSum (ν 0) (ν 1)=ν 2 at a
  change at2 doubledSum (ν 0) (S (ν 1))=ν 3 at b
  change at2 (tagLess (lessProgram p) r) (ν 3) (ν 2)=O
  rw [←a,←b]
  exact taggedSumDescends p r _ _ h

def taggedDomainMatrix (p dom : PR 1) (r : PR 2) : Fm :=
  .imp (.eq (Tm.two doubledSum (.var 0) (.var 1)) (.var 2))
    (.eq (Tm.two (tagRightCut dom (lessProgram p) r) (.var 2) (.var 3)) (.succ .zero))

theorem literalTaggedDomain (p dom : PR 1) (r : PR 2) :
    Derives plain [] (taggedDomainMatrix p dom r) := by
  apply complete
  intro M _ _ Γ ν _
  simp only [taggedDomainMatrix,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h
  change at2 doubledSum (ν 0) (ν 1)=ν 2 at h
  change at2 (tagRightCut dom (lessProgram p) r) (ν 2) (ν 3)=O
  rw [←h,doubledSumExact]
  exact tagRightCutEven _ _ _ _ _

def finiteLeftCutMatrix (p dom : PR 1) (r : PR 2) : Fm :=
  .imp (.eq (Tm.one (seenProgram p) (.var 2)) .zero)
    (.imp (.eq (Tm.two (tagLeftCut dom (lessProgram p) r) (.var 1) (.var 2)) (.succ .zero))
        (.imp (.eq (Tm.two (tagLess (lessProgram p) r) (.var 0) (.var 1)) (.succ .zero))
          (.eq (Tm.two naturalLess (.var 0) (.var 1)) (.succ .zero))))

theorem literalFiniteLeftCut (p dom : PR 1) (r : PR 2) :
    Derives plain [] (finiteLeftCutMatrix p dom r) := by
  apply complete
  intro M _ _ Γ ν _
  simp only [finiteLeftCutMatrix,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valZero,Tm.valSucc,Tm.val]
  intro a b c
  exact (naturalLessModel _ _).mpr (finiteLeftCutStrict p dom r _ _ _ a b c)
#print axioms literalFiniteLeftCut
#print axioms literalTaggedGraphDescent
#print axioms literalTaggedDomain
end Object
end Aperture.PRA.Packed.ConditionalOrder
