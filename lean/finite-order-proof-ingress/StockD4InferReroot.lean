import StockD4ModelMatrix
import StockModelSourceRows
import StockModelScopeChild

/-! Parallel exact inference heap comparison. Equal scoped *source keys*
have equal old inference outputs. Occurrence ownership is not inferred from
this determinism statement. Actual heap fit and strict real source child
rank are separate closure premises. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4InferReroot
open Bridge Code StockSponsor.PRA
open StockIndexedSourcePRHeap (capPR scopePR)
open StockIndexedSourcePRInferRoot (inferenceStep)
open StockIndexedSourcePRRoute (stateChildPR)
open StockIndexedUnifiedPRTableAt (appendAt three)
open StockModelInferTableAt (result at_three)
open StockModelSourceRows (addr arm)
open StockModelReverseHeap (child)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def seen (r i : M) := at2 scopePR i r
def rhs (r i : M) := result inferenceStep r (addr r i)

def rhsPR : PR 2 :=
  two (appendAt inferenceStep) (sub (one capPR (.proj 1)) (inc (.proj 0))) (.proj 1)

theorem rhs_exact (i r : M) : at2 rhsPR i r = rhs r i := by
  unfold rhs addr StockModelReverseHeap.order result rhsPR at2
  rw [twoE,subE,oneE,incE,Equations.proj,Equations.proj]
  rfl

def levelPR : PR 3 :=
  let a := PR.proj 0
  let b := PR.proj 1
  let e := PR.proj 2
  let r := one first (one second e)
  let s := one second (one second e)
  let n := one first e
  let openA := two scopePR a r
  let openB := two scopePR b s
  let rawP := one second (one pred openA)
  chooseZero openA .zero (eqIf openA openB
    (chooseZero (sub rawP n)
      (eqIf (two rhsPR a r) (two rhsPR b s) .zero (inc .zero)) .zero) .zero)

theorem level_exact (r s i j n : M) :
    at3 levelPR i j (pairN n (pairN r s)) = Z ↔
      (seen r i ≠ Z → seen r i = seen s j → G (P (seen r i)) ≤ₚ n → rhs r i = rhs s j) := by
  let e := pairN n (pairN r s)
  let v := push i (push j (push e Fin.elim0))
  have v0 : v 0 = i := rfl
  have v1 : v 1 = j := rfl
  have v2 : v 2 = e := rfl
  change eval levelPR v = Z ↔ _
  unfold levelPR
  have a : eval (two scopePR (.proj 0) (one first (one second (.proj 2)))) v = seen r i := by
    rw [twoE,oneE,oneE,Equations.proj,Equations.proj,v0,v2,gE,fE]
    dsimp only [e]
    rw [sndPair,fstPair]
    rfl
  have b : eval (two scopePR (.proj 1) (one second (one second (.proj 2)))) v = seen s j := by
    rw [twoE,oneE,oneE,Equations.proj,Equations.proj,v1,v2,gE,gE]
    dsimp only [e]
    rw [sndPair,sndPair]
    rfl
  rw [chooseE,a]
  by_cases alive : seen r i = Z
  · rw [alive,condZ,Equations.zero]
    exact ⟨fun _ h => False.elim (h rfl),fun _ => rfl⟩
  · rw [condNZ alive]
    by_cases same : seen r i = seen s j
    · rw [eqIfSame _ _ _ _ _ (by rw [a,b]; exact same),chooseE,subE,oneE,oneE,a,predE,gE,
        oneE,Equations.proj,v2,fE]
      change cond (G (P (seen r i)) ⊖ₚ F e) _ _ = Z ↔ _
      dsimp only [e]
      rw [fstPair]
      by_cases fit : G (P (seen r i)) ≤ₚ n
      · rw [show G (P (seen r i)) ⊖ₚ n = Z from fit,condZ]
        have x : eval (two rhsPR (.proj 0) (one first (one second (.proj 2)))) v = rhs r i := by
          rw [twoE,oneE,oneE,Equations.proj,Equations.proj,v0,v2,gE,fE]
          dsimp only [e]
          rw [sndPair,fstPair,rhs_exact]
        have y : eval (two rhsPR (.proj 1) (one second (one second (.proj 2)))) v = rhs s j := by
          rw [twoE,oneE,oneE,Equations.proj,Equations.proj,v1,v2,gE,gE]
          dsimp only [e]
          rw [sndPair,sndPair,rhs_exact]
        by_cases hh : rhs r i = rhs s j
        · rw [eqIfSame _ _ _ _ _ (by rw [x,y]; exact hh),Equations.zero]
          exact ⟨fun _ _ _ _ => hh,fun _ => rfl⟩
        · rw [eqIfDiff _ _ _ _ _ (by rw [x,y]; exact hh),incE,Equations.zero]
          exact ⟨fun falseEq => False.elim (oneNeZero falseEq),
            fun full => False.elim (hh (full alive same fit))⟩
      · rw [condNZ fit,Equations.zero]
        exact ⟨fun _ _ _ h => False.elim (fit h),fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [a,b]; exact same),Equations.zero]
      exact ⟨fun _ _ h => False.elim (same h),fun _ => rfl⟩

def readiness (r : M) : Prop :=
  ∀ i : M, i <ₚ at1 capPR r → seen r i ≠ Z →
    i ≠ Z ∧ (∀ a : M, a = Z ∨ a = O →
      at2 stateChildPR (P (seen r i)) a ≠ Z →
      child i a <ₚ at1 capPR r ∧
      G (P (at2 stateChildPR (P (seen r i)) a)) <ₚ G (P (seen r i)))

def scanAgreement (r s n : M) : Prop :=
  at3 (StockD4ModelMatrix.scan levelPR) (at1 capPR r) (at1 capPR s)
    (pairN n (pairN r s)) = Z

theorem scan_iff (r s n : M) :
    scanAgreement r s n ↔ ∀ i j : M, i <ₚ at1 capPR r → j <ₚ at1 capPR s →
      seen r i ≠ Z → seen r i = seen s j →
      G (P (seen r i)) ≤ₚ n → rhs r i = rhs s j := by
  unfold scanAgreement
  rw [StockD4ModelMatrix.all]
  exact ⟨fun h i j hi hj => (level_exact r s i j n).mp (h i j hi hj),
    fun h i j hi hj => (level_exact r s i j n).mpr (h i j hi hj)⟩

theorem compare (r s n : M) (rr : readiness r) (ss : readiness s) :
    scanAgreement r s n := by
  have next (k : M)
      (prior : ∀ p : M, p <ₚ k → scanAgreement r s p) :
      scanAgreement r s k := by
    apply (scan_iff r s k).mpr
    intro i j hi hj live same hRank
    let w := seen r i
    have sw : seen s j ≠ Z := same ▸ live
    let p := G (P w)
    let c := F (P w)
    have eq : w = S (pairN c p) := by
      have e := StockPairRaw.pair_eta (P w)
      change pairN c p = P w at e
      rw [e,pos live]
    have a := rr i hi live
    have b := ss j hj sw
    have aRoom (o : M) (bit : o = Z ∨ o = O)
        (l : at2 stateChildPR (pairN c p) o ≠ Z) : child i o <ₚ at1 capPR r := by
      apply (a.2 o bit _).1
      change at2 stateChildPR (P w) o ≠ Z
      rw [eq,predS]
      exact l
    have bRoom (o : M) (bit : o = Z ∨ o = O)
        (l : at2 stateChildPR (pairN c p) o ≠ Z) : child j o <ₚ at1 capPR s := by
      apply (b.2 o bit _).1
      rw [← same,show seen r i = w from rfl,eq,predS]
      exact l
    have aEq : at2 scopePR i r = S (pairN c p) := eq
    have bEq : at2 scopePR j s = S (pairN c p) := same.symm.trans eq
    have arms (o : M) (bit : o = Z ∨ o = O) :
        arm r i c p o = arm s j c p o := by
      unfold arm
      let v := at2 stateChildPR (pairN c p) o
      change cond v Z (rhs r (child i o)) = cond v Z (rhs s (child j o))
      by_cases z : v = Z
      · rw [z,condZ,condZ]
      · rw [condNZ z,condNZ z]
        have leftSeen : seen r (child i o) = v := by
          unfold seen
          rw [StockModelScopeChild.exact r i o bit a.1,aEq,condS,predS]
        have rightSeen : seen s (child j o) = v := by
          unfold seen
          rw [StockModelScopeChild.exact s j o bit b.1,bEq,condS,predS]
        have lo : G (P v) <ₚ p := by
          have hp := (a.2 o bit (by rw [show seen r i = w from rfl,eq,predS]; exact z)).2
          rw [show seen r i = w from rfl,eq,predS] at hp
          rw [sndPair] at hp
          exact hp
        have lk : G (P v) <ₚ k := leTrans lo hRank
        have use := (scan_iff r s _).mp (prior _ lk) _ _ (aRoom o bit z) (bRoom o bit z)
          (leftSeen ▸ z) (leftSeen.trans rightSeen.symm)
        exact use (by rw [leftSeen]; exact leR _)
    unfold rhs
    rw [StockModelSourceRows.exact r i c p a.1 hi aEq aRoom,
      StockModelSourceRows.exact s j c p b.1 hj bEq bRoom,arms Z (.inl rfl),arms O (.inr rfl)]
  -- Strong induction uses the *same* finite numeric scan word at each rank.
  let f : PR 2 := three (StockD4ModelMatrix.scan levelPR)
    (one capPR (one first (.proj 1))) (one capPR (one second (.proj 1)))
    (pair (.proj 0) (.proj 1))
  have e (k : M) : at2 f k (pairN r s) = Z ↔ scanAgreement r s k := by
    let v := push k (push (pairN r s) Fin.elim0)
    have v0 : v 0 = k := rfl
    have v1 : v 1 = pairN r s := rfl
    change eval f v = Z ↔ _
    unfold f scanAgreement
    rw [at_three,oneE,oneE,oneE,oneE,pairE,Equations.proj,Equations.proj,v0,v1,
      fE,gE,fstPair,sndPair]
  apply (e n).mp
  exact strong_induction f (pairN r s) (fun k ih =>
    (e k).mpr (next k (fun p lo => (e p).mp (ih p lo)))) n

theorem exact (r s i j : M) (hr : readiness r) (hs : readiness s)
    (hi : i <ₚ at1 capPR r) (hj : j <ₚ at1 capPR s)
    (live : seen r i ≠ Z) (same : seen r i = seen s j) : rhs r i = rhs s j :=
  (scan_iff r s _).mp (compare r s (G (P (seen r i))) hr hs) i j hi hj live same (leR _)

#print axioms level_exact
#print axioms exact
end Aperture.PRA.StockD4InferReroot
