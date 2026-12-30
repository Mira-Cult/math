import FiniteOrderCollapsing.PRA.LazyPRAGeometryProtocol
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def foldStateM (step : PR 1) (n p c : M) := run step n (pairN p c)
def foldM (step : PR 1) (p c : M) := G (foldStateM step p p c)

def FoldEquation (step : PR 1) (item : PR 2) : Prop :=
  ∀ s : M, at1 step s=if F s=Z then s else pairN (tail (F s)) (at2 item (head (F s)) (G s))

theorem foldRestM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (i p c : M) :
    F (foldStateM step i p c)=drop i p := by
  refine Model.induction (fun j => F (foldStateM step j p c)=drop j p) (by unfold foldStateM drop;pra_matrix) ?_ ?_ i
  · rw [foldStateM,runZ,fstPair,dropZ]
  · intro j ih
    rw [foldStateM,runS]
    change F (at1 step (foldStateM step j p c))=_
    rw [he,ih,dropS]
    split
    · rename_i h;rw [ih,h];simp only [tail,predZ,sndZ]
    · rw [fstPair]

theorem foldStableM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (p c : M) :
    at1 step (foldStateM step (width p) p c)=foldStateM step (width p) p c := by
  rw [he,foldRestM he,widthEnd]
  simp only [eq_self,ite_true]

theorem foldPadM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) {p c n : M} (h : width p≤ₚ n) :
    foldStateM step n p c=foldStateM step (width p) p c := by
  unfold foldStateM
  exact pad rfl (foldStableM he _ _) h

theorem foldWidthM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (p c : M) :
    foldM step p c=G (foldStateM step (width p) p c) := by
  unfold foldM;rw [foldPadM he (widthLe p)]

theorem foldNilM (step : PR 1) (c : M) : foldM step Z c=c := by
  rw [foldM,foldStateM,runZ,sndPair]

theorem foldConsM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (a p c : M) :
    foldM step (consN a p) c=foldM step p (at2 item a c) := by
  rw [foldWidthM he,foldWidthM he,widthCons]
  unfold foldStateM
  rw [show S (width p)=O⊕ₚ width p by rw [O,addSucc,addZero],Aperture.PRA.Packed.runPlus]
  have h : run step O (pairN (consN a p) c)=pairN p (at2 item a c) := by
    rw [O,runS,runZ,he,fstPair,sndPair,headCons,tailCons]
    have hz : consN a p≠Z := Equations.nz _
    simp only [hz,ite_false]
  rw [h]

theorem foldAppendAux {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (l r c n : M) :
    n≤ₚ width l →
    F (foldStateM step n (appendM l r) c)=appendM (F (foldStateM step n l c)) r ∧
    G (foldStateM step n (appendM l r) c)=G (foldStateM step n l c) := by
  revert n
  intro n
  refine Model.induction (fun i => i≤ₚ width l →
    F (foldStateM step i (appendM l r) c)=appendM (F (foldStateM step i l c)) r ∧
    G (foldStateM step i (appendM l r) c)=G (foldStateM step i l c))
    (by unfold foldStateM;pra_matrix) ?_ ?_ n
  · intro _;simp only [foldStateM,runZ,fstPair,sndPair,and_self]
  · intro i ih hj
    have hh := ih (leTrans (leStep _) hj)
    let s := foldStateM step i l c
    let t := foldStateM step i (appendM l r) c
    have h0 : F s≠Z := by rw [show F s=drop i l from foldRestM he _ _ _];exact bounds.mp hj
    rcases splitWord (F s) with hz|⟨a,p,hp⟩
    · contradiction
    · have ht : F t=consN a (appendM p r) := by rw [show F t=appendM (F s) r from hh.1,hp,appendConsM]
      have hs : at1 step s=pairN p (at2 item a (G s)) := by
        rw [he,hp,headCons,tailCons,ite_eq_right (show consN a p≠Z from Equations.nz _)]
      have ht' : at1 step t=pairN (appendM p r) (at2 item a (G t)) := by
        rw [he,ht,headCons,tailCons,ite_eq_right (show consN a (appendM p r)≠Z from Equations.nz _)]
      unfold foldStateM
      rw [runS,runS]
      change F (at1 step t)=appendM (F (at1 step s)) r ∧ G (at1 step t)=G (at1 step s)
      rw [hs,ht',fstPair,fstPair,sndPair,sndPair,show G t=G s from hh.2]
      exact ⟨rfl,rfl⟩

theorem foldAppendM {step : PR 1} {item : PR 2} (he : FoldEquation (M:=M) step item) (l r c : M) :
    foldM step (appendM l r) c=foldM step r (foldM step l c) := by
  have hh := foldAppendAux he l r c (width l) (leR _)
  have hF := hh.1
  rw [foldRestM he (width l) l c,widthEnd,appendNilM] at hF
  rw [foldWidthM he,appendWidthM,foldWidthM he r,foldWidthM he l]
  unfold foldStateM
  rw [Aperture.PRA.Packed.runPlus]
  have hz : run step (width l) (pairN (appendM l r) c)=pairN r (G (run step (width l) (pairN l c))) := by
    have h := decodePair (foldStateM step (width l) (appendM l r) c)
    rw [hF,hh.2] at h
    exact h.symm
  rw [hz]

#print axioms foldRestM
#print axioms foldConsM
#print axioms foldAppendM
end
end FiniteTrace.LazyNumeric

