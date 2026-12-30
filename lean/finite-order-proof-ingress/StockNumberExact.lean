import StockPRAStackScore
import StockPRAWallet
import StockSponsorNumericalOmega

set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockNumberExact
open Aperture.Bridge (PR)
open Aperture.Code
open StockWordFields (field_model)
open StockStackScore (node3_model)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

def mark (b n : M) : M := consN (lit 4) (consN b (consN n (consN Z Z)))
def initial (p : M) : M := at1 StockSponsor.Number.loadPR (at1 StockSponsor.Number.imagePR p)

theorem historical_withdraw (n b : M) :
    at2 StockSponsor.Number.withdrawPR n b = StockPaidStrip.withdraw StockSponsor.Number.nextPR n b := by
  let a := push n (push b Fin.elim0)
  have h0 : a 0 = n := rfl
  have h1 : a 1 = b := rfl
  change eval StockSponsor.Number.withdrawPR a = _
  unfold StockSponsor.Number.withdrawPR
  rw [twoE,Equations.proj,incE,Equations.proj,h0,h1]
  rfl

theorem erased_unit (p n : M) :
    at2 StockSponsor.Number.FomegaPR p n =
      mark (P (StockPaidStrip.withdraw StockSponsor.Number.nextPR n (initial p))) n := by
  let a := push p (push n Fin.elim0)
  let w := at1 StockSponsor.Number.imagePR p
  have h0 : a 0 = p := rfl
  have h1 : a 1 = n := rfl
  change eval StockSponsor.Number.FomegaPR a = _
  unfold StockSponsor.Number.FomegaPR StockSponsor.Number.fromSource
  rw [twoE,oneE,Equations.proj,Equations.proj,h0,h1]
  change at2 StockSponsor.Number.unitsPR w n = _
  let g := push w (push n Fin.elim0)
  have g0 : g 0 = w := rfl
  have g1 : g 1 = n := rfl
  change eval StockSponsor.Number.unitsPR g = _
  unfold StockSponsor.Number.unitsPR StockSponsor.Number.spendPR
  simp only [node3_model,oneE,twoE,Equations.proj,Equations.zero,g0,g1]
  rw [show (at2 StockSponsor.Number.withdrawPR n (at1 StockSponsor.Number.loadPR w)) =
    StockPaidStrip.withdraw StockSponsor.Number.nextPR n (initial p) from historical_withdraw _ _]
  rfl

theorem mark_field1 (b n : M) : StockWordFields.nth (mark b n) 1 = b := by
  simp [StockWordFields.nth,StockWordFields.tailN,mark,headCons,tailCons]

theorem mark_field2 (b n : M) : StockWordFields.nth (mark b n) 2 = n := by
  simp [StockWordFields.nth,StockWordFields.tailN,mark,headCons,tailCons]

theorem mark_field3 (b n : M) : StockWordFields.nth (mark b n) 3 = Z := by
  simp [StockWordFields.nth,StockWordFields.tailN,mark,headCons,tailCons]

theorem oneDiff (n : M) : S n ⊖ₚ n = O := by
  have e : O ⊕ₚ n = S n := by rw [O,addSucc,addZero]
  rw [← e,cancelRight]

theorem strictUnit (b c n : M)
    (pay : StockPaidStrip.withdraw StockSponsor.Number.nextPR O b = S c) :
    at2 StockSponsor.Number.checkPR (mark c (S n)) (mark b n) = O := by
  let a := push (mark c (S n)) (push (mark b n) Fin.elim0)
  have p0 : a 0 = mark c (S n) := rfl
  have p1 : a 1 = mark b n := rfl
  change eval StockSponsor.Number.checkPR a = O
  unfold StockSponsor.Number.checkPR
  have k : eval (StockIndexedUnifiedPRPaintThin.node3 4 (field (.proj 0) 1)
      (field (.proj 0) 2) (field (.proj 0) 3)) a = eval (.proj 0) a := by
    simp only [node3_model,field_model,Equations.proj,p0,mark_field1,mark_field2,mark_field3]
    rfl
  rw [eqIfSame _ _ _ _ _ k,ltIf,chooseE,subE,field_model,Equations.proj,p1,mark_field2,
    field_model,Equations.proj,p0,mark_field2]
  have z : n ⊖ₚ S n = Z := leStep n
  rw [z,condZ]
  have wp : eval (two StockSponsor.Number.withdrawPR (sub (field (.proj 0) 2) (field (.proj 1) 2))
      (field (.proj 1) 1)) a = eval (inc (field (.proj 0) 1)) a := by
    simp only [twoE,subE,field_model,Equations.proj,p0,p1,mark_field1,mark_field2,incE]
    rw [oneDiff,historical_withdraw,pay]
  rw [eqIfSame _ _ _ _ _ wp,ltIf,chooseE,subE,field_model,Equations.proj,p0,mark_field2,
    field_model,Equations.proj,p1,mark_field2,oneDiff,O,condS,incE,Equations.zero]

theorem refusedUnit (b c n : M)
    (miss : StockPaidStrip.withdraw StockSponsor.Number.nextPR O b ≠ S c) :
    at2 StockSponsor.Number.checkPR (mark c (S n)) (mark b n) = Z := by
  let a := push (mark c (S n)) (push (mark b n) Fin.elim0)
  have p0 : a 0 = mark c (S n) := rfl
  have p1 : a 1 = mark b n := rfl
  change eval StockSponsor.Number.checkPR a = Z
  unfold StockSponsor.Number.checkPR
  have k : eval (StockIndexedUnifiedPRPaintThin.node3 4 (field (.proj 0) 1)
      (field (.proj 0) 2) (field (.proj 0) 3)) a = eval (.proj 0) a := by
    simp only [node3_model,field_model,Equations.proj,p0,mark_field1,mark_field2,mark_field3]
    rfl
  rw [eqIfSame _ _ _ _ _ k,ltIf,chooseE,subE,field_model,Equations.proj,p1,mark_field2,
    field_model,Equations.proj,p0,mark_field2]
  have z : n ⊖ₚ S n = Z := leStep n
  rw [z,condZ]
  have wp : eval (two StockSponsor.Number.withdrawPR (sub (field (.proj 0) 2) (field (.proj 1) 2))
      (field (.proj 1) 1)) a ≠ eval (inc (field (.proj 0) 1)) a := by
    simp only [twoE,subE,field_model,Equations.proj,p0,p1,mark_field1,mark_field2,incE]
    rw [oneDiff,historical_withdraw]
    exact miss
  rw [eqIfDiff _ _ _ _ _ wp,Equations.zero]

theorem compare_from_live (p n : M)
    (live : StockPaidStrip.withdraw StockSponsor.Number.nextPR (S n) (initial p) ≠ Z) :
    at2 StockSponsor.Number.checkPR (at2 StockSponsor.Number.FomegaPR p (S n))
      (at2 StockSponsor.Number.FomegaPR p n) = O := by
  rw [erased_unit, erased_unit]
  let b := StockPaidStrip.withdraw StockSponsor.Number.nextPR n (initial p)
  let c := StockPaidStrip.withdraw StockSponsor.Number.nextPR (S n) (initial p)
  have st : c = at1 (StockPaidStrip.optional StockSponsor.Number.nextPR) b := by
    unfold b c StockPaidStrip.withdraw
    rw [runS]
  change c ≠ Z at live
  have bn : b ≠ Z := by
    intro z
    rw [st,z,StockPaidStrip.optional_zero] at live
    exact live rfl
  have eq : StockPaidStrip.withdraw StockSponsor.Number.nextPR O (P b) = S (P c) := by
    unfold StockPaidStrip.withdraw
    rw [O,runS,runZ,StockPaidStrip.optional_some]
    have h : at1 (StockPaidStrip.optional StockSponsor.Number.nextPR) b =
        at1 StockSponsor.Number.nextPR (P b) := by
      conv => lhs; rw [← pos bn]
      rw [StockPaidStrip.optional_some]
    exact (h.symm.trans st.symm).trans (pos live).symm
  exact strictUnit _ _ _ eq

theorem compare_requires_live (p n : M)
    (hit : at2 StockSponsor.Number.checkPR (at2 StockSponsor.Number.FomegaPR p (S n))
      (at2 StockSponsor.Number.FomegaPR p n) = O) :
    StockPaidStrip.withdraw StockSponsor.Number.nextPR (S n) (initial p) ≠ Z := by
  intro dead
  rw [erased_unit, erased_unit] at hit
  let b := StockPaidStrip.withdraw StockSponsor.Number.nextPR n (initial p)
  let c := StockPaidStrip.withdraw StockSponsor.Number.nextPR (S n) (initial p)
  change c = Z at dead
  have st : c = at1 (StockPaidStrip.optional StockSponsor.Number.nextPR) b := by
    unfold b c StockPaidStrip.withdraw
    rw [runS]
  have e : StockPaidStrip.withdraw StockSponsor.Number.nextPR O (P b) ≠ S (P c) := by
    intro v
    have bn : b ≠ Z := by
      intro z
      unfold b at z
      have wn : StockPaidStrip.withdraw StockSponsor.Number.nextPR n (initial p) = Z := z
      -- The dummy residue zero can produce more work; when still both marks are zero,
      -- the historical comparator tests actual next on raw Bill zero, which refuses.
      have b0 : P b = Z := by rw [show b = Z from wn,predZ]
      rw [b0] at v
      have no : StockPaidStrip.withdraw StockSponsor.Number.nextPR (O : M) Z = Z := by
        unfold StockPaidStrip.withdraw
        rw [O,runS,runZ,StockPaidStrip.optional_some]
        unfold at1 StockSponsor.Number.nextPR
        have zz : eval (PR.proj 0) (push (Z:M) Fin.elim0) = Z := by
          rw [Equations.proj]
          rfl
        have q1 : (Z:M) ≠ lit 1 := fun h => Equations.nz _ h.symm
        have q2 : (Z:M) ≠ lit 2 := fun h => Equations.nz _ h.symm
        have q3 : (Z:M) ≠ lit 3 := fun h => Equations.nz _ h.symm
        simp only [StockWordFields.match_model,zz,StockWordFields.nth,StockWordFields.tailN,
          StockPairRaw.head_zero,q1,q2,q3,ite_false,Equations.zero]
      rw [no] at v
      exact Equations.nz _ v.symm
    have h : at1 (StockPaidStrip.optional StockSponsor.Number.nextPR) b =
        at1 StockSponsor.Number.nextPR (P b) := by
      conv => lhs; rw [← pos bn]
      rw [StockPaidStrip.optional_some]
    unfold StockPaidStrip.withdraw at v
    rw [O,runS,runZ,StockPaidStrip.optional_some,← h,← st,dead] at v
    exact Equations.nz _ v.symm
  have u := refusedUnit (P b) (P c) n e
  change at2 StockSponsor.Number.checkPR (mark (P c) (S n)) (mark (P b) n) = O at hit
  rw [u] at hit
  exact Equations.nz Z hit.symm

theorem compare_iff (p n : M) :
    at2 StockSponsor.Number.checkPR (at2 StockSponsor.Number.FomegaPR p (S n))
      (at2 StockSponsor.Number.FomegaPR p n) = O ↔
      StockPaidStrip.withdraw StockSponsor.Number.nextPR (S n) (initial p) ≠ Z :=
  ⟨compare_requires_live p n,compare_from_live p n⟩

theorem compare_from_wallet (a : StockWallet.ABI) (law : StockWallet.StepLaw (M:=M) a)
    (p c : M) (ok : at1 a.ok c = O) (u : a.unit = StockSponsor.Number.nextPR)
    (price : at1 a.price c = initial p) (n : M) :
    at2 StockSponsor.Number.checkPR (at2 StockSponsor.Number.FomegaPR p (S n))
      (at2 StockSponsor.Number.FomegaPR p n) = O := by
  apply compare_from_live
  have live := StockWallet.no_exhaustion a law c ok (S n)
  rw [u,price] at live
  exact live

#print axioms historical_withdraw
#print axioms compare_from_live
#print axioms compare_iff
#print axioms compare_from_wallet
end Aperture.PRA.StockNumberExact
