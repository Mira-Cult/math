import MarkerAddressPRA

namespace Aperture.MarkerAddress.Model
open Aperture.PRA Bridge Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

/-- A positive result after scanning the whole path implies positivity
at every internal prefix, including nonstandard indices. -/
theorem ckPrefixLive (I : Interface) (w q i : X)
    (hi : i ≤ₚ width w) (h : ck I w q ≠ Z) : ckAt I i w q ≠ Z := by
  intro z
  have eq : ckRun I (width w) w q = ckRun I i w q :=
    pad rfl (ckZeroStable I z) hi
  apply h
  rw [ckWidth,ckAt,eq]
  exact z

/-- Every internally indexed row of a successful path is an actual
accepted-status transition, not just a correct final code. -/
theorem ckPrefixStep (I : Interface) (w q i : X)
    (hi : i <ₚ width w) (h : ck I w q ≠ Z) :
    ckAt I (S i) w q = receiptEval I (ckAt I i w q) (slot i w) := by
  have hpos := ckPrefixLive I w q i (leTrans (leStep _) hi) h
  unfold ckAt
  rw [ckRun,runS]
  change G (at1 (checkStepPR I) (ckRun I i w q)) = _
  rw [ckRunSpec I i w q hpos,splitDrop hi,ckCons I _ _ _ hpos,sndPair,sndPair]

/-- The least-receipt guard may reject, but when a receipt succeeds its
result is exactly the unguarded numerical source macro result. -/
theorem receiptEval_eq_status (I : Interface) (k r : X)
    (h : receiptEval I k r ≠ Z) :
    receiptEval I k r = at3 (statusPR I) (P k) (F r) (G r) := by
  unfold receiptEval at *
  have hchoose : at3 (acceptedStatusPR I) (P k) (F r) (G r) =
      cond (at3 (leastPR I) (G r) (P k) (F r)) Z
        (at3 (statusPR I) (P k) (F r) (G r)) := by
    unfold at3 acceptedStatusPR
    rw [chooseE,threeModel]
    simp only [Equations.proj,Equations.zero,Aperture.PRA.push]
    rfl
  rw [hchoose] at h ⊢
  by_cases z : at3 (leastPR I) (G r) (P k) (F r) = Z
  · exact False.elim (h (by rw [z,condZ]))
  · rw [condNZ z]

theorem ckPrefixRawStep (I : Interface) (w q i : X)
    (hi : i <ₚ width w) (h : ck I w q ≠ Z) :
    ckAt I (S i) w q = at3 (statusPR I)
      (P (ckAt I i w q)) (F (slot i w)) (G (slot i w)) := by
  have e := ckPrefixStep I w q i hi h
  rw [e]
  apply receiptEval_eq_status
  rw [←e]
  exact ckPrefixLive I w q (S i) hi h

#print axioms ckPrefixLive
#print axioms ckPrefixStep
#print axioms ckPrefixRawStep
end Aperture.MarkerAddress.Model
namespace Aperture.MarkerAddress
open Aperture.PRA Aperture.PRA.Object Bridge Code
open Aperture.PRA.Rows
open Model

/-- The literal prefix state is computed by the existing path scan,
truncated to the specified model index. -/
def prefixStatusPR (I : Interface) : PR 3 :=
  one second (two (iterate (checkStepPR I)) (.proj 0)
    (pair (.proj 1) (inc (.proj 2))))

theorem prefixStatusModel {X : Type} [Ops X] [Aperture.PRA.Model X]
    (I : Interface) (i w q : X) :
    at3 (prefixStatusPR I) i w q = ckAt I i w q := by
  unfold at3 prefixStatusPR
  simp only [oneE,twoE,iterE,pairE,incE,Equations.proj,gE]
  rfl

def rowPR : PR 2 := hd (two (iterate tails) (.proj 0) (.proj 1))

theorem rowModel {X : Type} [Ops X] [Aperture.PRA.Model X] (i w : X) :
    at2 rowPR i w = slot i w := by
  unfold at2 rowPR
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  rfl

namespace ObjectProof
/-- Free variables: path word, initial state, prefix index.
Every shorter prefix of a successful whole scan has positive status. -/
def prefixLiveMatrix (I : Interface) : Fm :=
  .imp (.eq (.two (sub (.proj 0) (.proj 1)) (.var 2) (.one widthCode (.var 0))) .zero)
    (.imp (Fm.eq (.two (checkStatusPR I) (.var 0) (.var 1)) .zero).neg
      (Fm.eq (.three (prefixStatusPR I) (.var 2) (.var 0) (.var 1)) .zero).neg)

theorem prefixLiveProof (I : Interface) : Derives plain [] (prefixLiveMatrix I) := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [prefixLiveMatrix,Fm.holds,Fm.holdsNeg,Tm.valTwo,Tm.valOne,Tm.valThree,Tm.valZero,Tm.val]
  change at2 (sub (.proj 0) (.proj 1)) (ν 2) (at1 widthCode (ν 0)) = Z →
      ck I (ν 0) (ν 1) ≠ Z → at3 (prefixStatusPR I) (ν 2) (ν 0) (ν 1) ≠ Z
  rw [prefixStatusModel]
  intro h h'
  apply ckPrefixLive I _ _ _ _ h'
  unfold at2 at h
  rw [subE] at h
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero] at h
  exact h

/-- Every internally indexed transition in a successful word has the
literal numerical macro status at the corresponding indexed receipt. -/
def prefixRawMatrix (I : Interface) : Fm :=
  .imp (.eq (.two (sub (.proj 0) (.proj 1)) (.succ (.var 2)) (.one widthCode (.var 0))) .zero)
    (.imp (Fm.eq (.two (checkStatusPR I) (.var 0) (.var 1)) .zero).neg
      (.eq (.three (prefixStatusPR I) (.succ (.var 2)) (.var 0) (.var 1))
        (.three (statusPR I)
          (.one pred (.three (prefixStatusPR I) (.var 2) (.var 0) (.var 1)))
          (.one first (.two rowPR (.var 2) (.var 0)))
          (.one second (.two rowPR (.var 2) (.var 0))))))

theorem prefixRawProof (I : Interface) : Derives plain [] (prefixRawMatrix I) := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [prefixRawMatrix,Fm.holds,Fm.holdsNeg,Tm.valTwo,Tm.valOne,Tm.valThree,Tm.valZero,Tm.valSucc,Tm.val]
  change at2 (sub (.proj 0) (.proj 1)) (S (ν 2)) (at1 widthCode (ν 0)) = Z →
      ck I (ν 0) (ν 1) ≠ Z →
      at3 (prefixStatusPR I) (S (ν 2)) (ν 0) (ν 1) =
      at3 (statusPR I) (P (at3 (prefixStatusPR I) (ν 2) (ν 0) (ν 1)))
       (F (at2 rowPR (ν 2) (ν 0))) (G (at2 rowPR (ν 2) (ν 0)))
  rw [prefixStatusModel,prefixStatusModel,rowModel]
  intro h h'
  apply ckPrefixRawStep I _ _ _ _ h'
  unfold at2 at h
  rw [subE] at h
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero] at h
  exact h

#print axioms prefixLiveProof
#print axioms prefixRawProof
end ObjectProof
end Aperture.MarkerAddress
