import PRALogic.ModelAutomation.PackedArithmetic
import ArithmeticCoding.LeastReceipt

/-! A primitive-recursive bounded selector for the original
least-acceptance certificate. A known success bound produces a least
receipt, uniformly in arbitrary models of PRA. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

private theorem condModel (a b c : M) : cond a b c=(if a=Z then b else c) := by
  by_cases h:a=Z
  · rw [h,condZ];simp
  · rw [condNZ h];simp [h]

def selectionStep (p:PR 2) : PR 3 :=
  chooseZero (.proj 0) (eqIf (two p (.proj 1) (.proj 2)) (constant 1) (inc (.proj 1)) .zero) (.proj 0)

def boundedSelection (p:PR 2) : PR 2:=.recN .zero (selectionStep p)
def selectedM (p:PR 2) (n q:M) :=at2 (boundedSelection p) n q
def earlierM (p:PR 2) (n q:M) :=at2 (earlierAccept p) n q

theorem selectedZero (p:PR 2) (q:M) : selectedM p Z q=Z := by
  unfold selectedM at2 boundedSelection
  rw [Equations.recZ,Equations.zero]

theorem earlierZero (p:PR 2) (q:M) : earlierM p Z q=Z := by
  unfold earlierM at2 earlierAccept
  rw [Equations.recZ,Equations.zero]

theorem selectedSucc (p:PR 2) (n q:M) :
    selectedM p (S n) q=if selectedM p n q=Z then
      if at2 p n q=O then S n else Z else selectedM p n q := by
  unfold selectedM at2 boundedSelection
  rw [Equations.recS]
  simp only [selectionStep,chooseE,Equations.proj,condModel,eqIfE',twoE,constE,incE,Equations.zero]
  rfl

theorem earlierSucc (p:PR 2) (n q:M) :
    earlierM p (S n) q=if earlierM p n q=Z then
      if at2 p n q=O then O else Z else O := by
  unfold earlierM at2 earlierAccept
  rw [Equations.recS]
  simp only [chooseE,Equations.proj,condModel,eqIfE',twoE,constE,Equations.zero]
  rfl

theorem leastAcceptModelLocal (p:PR 2) (n q:M) :
    at2 (leastAccept p) n q=O↔at2 p n q=O∧earlierM p n q=Z := by
  unfold leastAccept at2 earlierM
  simp only [eqIfE',constE,chooseE,condModel,Equations.zero]
  change (if eval p (push n (push q Fin.elim0))=O then
    if eval (earlierAccept p) (push n (push q Fin.elim0))=Z then O else Z else Z)=O ↔
    eval p (push n (push q Fin.elim0))=O∧eval (earlierAccept p) (push n (push q Fin.elim0))=Z
  by_cases h:eval p (push n (push q Fin.elim0))=O <;>
    by_cases e:eval (earlierAccept p) (push n (push q Fin.elim0))=Z <;>
    simp [h,e,show (Z:M)≠O from fun h=>Equations.nz Z h.symm]

theorem selectedInvariant (p:PR 2) (q n:M) :
    (selectedM p n q=Z→earlierM p n q=Z) ∧
    (earlierM p n q=Z→selectedM p n q=Z) ∧
    (selectedM p n q≠Z→at2 (leastAccept p) (P (selectedM p n q)) q=O) := by
  refine Model.induction (fun i =>
    (selectedM p i q=Z→earlierM p i q=Z) ∧
    (earlierM p i q=Z→selectedM p i q=Z) ∧
    (selectedM p i q≠Z→at2 (leastAccept p) (P (selectedM p i q)) q=O)) ?_ ?_ ?_ n
  · unfold selectedM earlierM;pra_matrix
  · simp [selectedZero,earlierZero]
  · intro i ih
    rw [selectedSucc,earlierSucc]
    by_cases h:selectedM p i q=Z
    · have he:=ih.1 h
      rw [ite_eq_left h,ite_eq_left he]
      by_cases ok:at2 p i q=O
      · simp only [ok,ite_true,predS]
        exact ⟨fun e=>False.elim (Equations.nz _ e),fun e=>False.elim (Equations.nz Z e),fun _=>(leastAcceptModelLocal p i q).mpr ⟨ok,he⟩⟩
      · simp [ok]
    · have he:earlierM p i q≠Z:=fun e=>h (ih.2.1 e)
      rw [ite_eq_right h,ite_eq_right he]
      exact ⟨fun e=>False.elim (h e),fun e=>False.elim (Equations.nz Z e),ih.2.2⟩

def selectWithin (p:PR 2) : PR 2:=one pred (two (boundedSelection p) (inc (.proj 0)) (.proj 1))

theorem selectWithinModel (p:PR 2) (n q:M) (ok:at2 p n q=O) :
    at2 (leastAccept p) (at2 (selectWithin p) n q) q=O := by
  have nz:selectedM p (S n) q≠Z:=by
    rw [selectedSucc]
    by_cases h:selectedM p n q=Z
    · rw [ite_eq_left h,ite_eq_left ok]
      exact Equations.nz n
    · rw [ite_eq_right h];exact h
  have law:at2 (selectWithin p) n q=P (selectedM p (S n) q):=by
    unfold selectWithin at2 selectedM
    rw [oneE,twoE,incE,Equations.proj,Equations.proj]
    rfl
  rw [law]
  exact (selectedInvariant p q (S n)).2.2 nz

theorem earlierRejects (p:PR 2) (q i n:M) (ok:at2 p i q=O) (lt:i<ₚn) :
    earlierM p n q≠Z := by
  refine Model.induction (fun j=>i<ₚj→earlierM p j q≠Z) ?_ ?_ ?_ n lt
  · unfold LTh LEq earlierM;pra_matrix
  · intro hn
    exact False.elim (notLT i (leTrans hn (leZ i)))
  · intro j ih h
    rw [earlierSucc]
    by_cases e:earlierM p j q=Z
    · rw [ite_eq_left e]
      rcases ltOrEq (lePred h) with l|eq
      · exact False.elim (ih l e)
      · rw [←eq,ite_eq_left ok]
        exact Equations.nz Z
    · rw [ite_eq_right e]
      exact Equations.nz Z

theorem leastAcceptModelUnique (p:PR 2) (n m q:M)
    (hn:at2 (leastAccept p) n q=O) (hm:at2 (leastAccept p) m q=O) : n=m := by
  obtain ⟨an,bn⟩:=(leastAcceptModelLocal p n q).mp hn
  obtain ⟨am,bm⟩:=(leastAcceptModelLocal p m q).mp hm
  rcases leOrLt n m with h|h
  · rcases ltOrEq h with h|h
    · exact False.elim (earlierRejects p q n m an h bm)
    · exact h
  · exact False.elim (earlierRejects p q m n am h bn)

#print axioms leastAcceptModelUnique
#print axioms selectWithinModel
end Aperture.PRA.Packed
