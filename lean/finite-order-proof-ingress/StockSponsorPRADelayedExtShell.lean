import StockSponsorPRATreeCheck

/-!
Source-only local checker lemma for exactly the five outer operations of
the historical Ext provider: Fresh, ImpF, Fresh, ImpF, ImpF. All contexts
retain their actual ordered signed rows. This module neither reflects
make1 nor assumes a fake provider; it isolates the equation and the
actual recursive diagonal child that a make1 interpretation must supply.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtShell
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]

def arrM (a b : M) : M :=
  eNegM (eConjM a (eNegM b))

def rightFM (a b C : M) : M :=
  consN (sNegM b) (consN (sPosM a)
    (consN (sPosM (eNegM b)) (consN (sPosM (eConjM a (eNegM b))) C)))

def impFM (a b p : M) : M :=
  trNotFM (eConjM a (eNegM b)) (trAndTM a (eNegM b) (trNotTM b p))

private theorem here (z C : M) : memM z (consN z C) = O := by
  rw [memM_cons,ite_eq_left rfl]

theorem impExact {a b C p : M} (main : memM (sNegM (arrM a b)) C = O)
    (hp : treeCheckM p (rightFM a b C) = O) :
    treeCheckM (impFM a b p) C = O := by
  unfold impFM
  refine treeCheck_notF main (treeCheck_andT (here _ _) (treeCheck_notT ?_ hp))
  exact memM_cons_tail (here _ _)

def afterX (s yy gx C : M) : M :=
  rightFM gx (eAllM s yy) (consN (sNegM (arrM gx (eAllM s yy))) C)

def afterY (gy dg eq D : M) : M :=
  rightFM gy (arrM dg eq) (consN (sNegM (arrM gy (arrM dg eq))) D)

def shell (s rawX yy gx gy dg eq C p : M) : M :=
  trFreshM s rawX (brRoofM C)
    (impFM gx (eAllM s yy)
      (trFreshM s yy (brRoofM (afterX s yy gx C))
        (impFM gy (arrM dg eq) (impFM dg eq p))))

theorem shellExact {s rawX yy gx gy dg eq C p : M}
    (owned : memM (sNegM (eAllM s rawX)) C = O)
    (first : plugM (ePM s (brRoofM C)) Z rawX = arrM gx (eAllM s yy))
    (second : plugM (ePM s (brRoofM (afterX s yy gx C))) Z yy = arrM gy (arrM dg eq))
    (freshX : roofM rawX ≤ₚ brRoofM C)
    (freshY : roofM yy ≤ₚ brRoofM (afterX s yy gx C))
    (finish : treeCheckM p (rightFM dg eq (afterY gy dg eq (afterX s yy gx C))) = O) :
    treeCheckM (shell s rawX yy gx gy dg eq C p) C = O := by
  unfold shell
  refine treeCheck_fresh owned freshX (leR _) ?_
  rw [first]
  refine impExact (here _ _) ?_
  change treeCheckM _ (afterX s yy gx C) = O
  have ownSecond : memM (sNegM (eAllM s yy)) (afterX s yy gx C) = O := by
    unfold afterX rightFM
    exact here _ _
  refine treeCheck_fresh ownSecond freshY (leR _) ?_
  rw [second]
  refine impExact (here _ _) ?_
  change treeCheckM _ (afterY gy dg eq (afterX s yy gx C)) = O
  have ownCore : memM (sNegM (arrM dg eq)) (afterY gy dg eq (afterX s yy gx C)) = O := by
    unfold afterY rightFM
    exact here _ _
  exact impExact ownCore finish

#print axioms impExact
#print axioms shellExact
end StockSponsor.PRA.Delayed.ExtShell
