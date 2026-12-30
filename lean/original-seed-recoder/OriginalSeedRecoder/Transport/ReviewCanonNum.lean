import OriginalSeedRecoder.Transport.ReviewTerm
import OriginalSeedRecoder.Transport.ReviewProofInd

/-! Canonical arithmetic terms, including rejected padding in a zero and
    rejection of all nonstandard constructor tags. Payloads remain unbounded. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqv eqvE eqvHit eqvMiss ltLit)

def normN (x : M) := at1 Q.normNum x
def rawArg : E := right (left arg)
def rawU : E := left rawArg
def rawV : E := right rawArg
theorem rawTag (s : E) (t d : M) : at1 tagP (frame s (pairN t d)) = t := by
  simp only [tagP,at1,pra_eval,frameF]
theorem rawData (s : E) (t d : M) : at1 rawArg (frame s (pairN t d)) = d := by
  simp only [rawArg,at1,pra_eval,frameF]
theorem rawFirst (s : E) (t d : M) : at1 rawU (frame s (pairN t d)) = F d := by
  simp only [rawU,rawArg,at1,pra_eval,frameF]
theorem rawSecond (s : E) (t d : M) : at1 rawV (frame s (pairN t d)) = G d := by
  simp only [rawV,rawArg,at1,pra_eval,frameF]

theorem positiveData {t : M} (h : t ≠ Z) (d : M) : d <ₚ pairN t d := by
  have l : O ≤ₚ t := by rw [← pos h];exact leSucc (leZ _)
  have r := strictData (x:=pairN t d) (by rw [fstPair];exact l)
  rw [sndPair] at r;exact r

theorem backData (s : E) {t : M} (h : t ≠ Z) (d : M) :
    at1 (Q.backAt rawArg) (frame s (pairN t d)) = at1 (Q.course s) d := by
  rw [back,rawData]
  rw [rawData];exact positiveData h d
theorem backFirst (s : E) {t : M} (h : t ≠ Z) (d : M) :
    at1 (Q.backAt rawU) (frame s (pairN t d)) = at1 (Q.course s) (F d) := by
  rw [back,rawFirst]
  rw [rawFirst];exact leTrans (leSucc (fieldL d)) (positiveData h d)
theorem backSecond (s : E) {t : M} (h : t ≠ Z) (d : M) :
    at1 (Q.backAt rawV) (frame s (pairN t d)) = at1 (Q.course s) (G d) := by
  rw [back,rawSecond]
  rw [rawSecond];exact leTrans (leSucc (fieldR d)) (positiveData h d)

def nShape (t d x y z : M) :=
  cond t (pairN t d)
    (eqv t O (pairN t Z)
    (eqv t (lit 2) (pairN t x)
      (pairN (eqv t (lit 3) t (lit 4)) (pairN y z))))
theorem nStep (m : M) :
    at1 Q.numStep m = nShape (at1 tagP m) (at1 rawArg m)
      (at1 (Q.backAt rawArg) m) (at1 (Q.backAt rawU) m) (at1 (Q.backAt rawV) m) := by
  simp only [at1,Q.numStep,nShape,tagP,rawArg,rawU,rawV,eqvE,pra_eval];rfl

theorem normNumeral (t d : M) :
    normN (pairN t d) = nShape t d (normN d) (normN (F d)) (normN (G d)) := by
  rw [normN,Q.normNum,current,nStep,rawTag,rawData]
  by_cases h : t = Z
  · rw [h,nShape,nShape,condZ,condZ]
  rw [backData _ h,backFirst _ h,backSecond _ h];rfl

theorem normTermM (t d : M) :
    normT (pairN t d) = cond t (pairN Z (normN d)) (pairN t d) := by
  simp only [normT,Q.normTerm,at1,pra_eval];rfl

#print axioms normNumeral
#print axioms normTermM

def NumData (j : Nat) (d : M) :=
  match j with
  | 0 => d
  | 1 => Z
  | 2 => normN d
  | _ => pairN (normN (F d)) (normN (G d))

theorem numTag (t d : M) (h : normN (pairN t d) = pairN t d) :
    ∃ j : Nat, j ≤ 4 ∧ t = lit j := by
  rcases Exec.leOrLt t (lit 4) with b|b
  · exact bounded b
  have v0 : t ≠ Z := (ltNe (leTrans (ltLit (show 0 < 4 by decide)) (leTrans (leStep _) b))).symm
  have v1 : t ≠ O := (ltNe (leTrans (ltLit (show 1 < 4 by decide)) (leTrans (leStep _) b))).symm
  have v2 : t ≠ lit 2 := (ltNe (leTrans (ltLit (show 2 < 4 by decide)) (leTrans (leStep _) b))).symm
  have v3 : t ≠ lit 3 := (ltNe (leTrans (ltLit (show 3 < 4 by decide)) (leTrans (leStep _) b))).symm
  rw [normNumeral,nShape,condNZ v0,eqvMiss _ _ v1,eqvMiss _ _ v2,eqvMiss _ _ v3,pairEq] at h
  exact False.elim (ltNe b h.1)

theorem numShape {j : Nat} (b : j ≤ 4) (d : M) :
    normN (pairN (lit j) d) = pairN (lit j) (NumData j d) := by
  rw [normNumeral,nShape]
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · rw [show (lit 0:M) = Z from rfl,condZ];rfl
  · rw [condNZ (rootPositive (show 1 ≤ 1 by decide)),eqvHit _ _ (show (lit 1:M) = O from rfl)];rfl
  · rw [condNZ twoPositive,eqvMiss _ _ twoNotOne,eqvHit _ _ rfl];rfl
  · rw [condNZ (rootPositive (show 1 ≤ 3 by decide)),
      eqvMiss _ _ (show lit 3 ≠ O from (ltNe (ltLit (show 1 < 3 by decide))).symm),
      eqvMiss _ _ (ltNe (ltLit (show 2 < 3 by decide))).symm,eqvHit _ _ rfl];rfl
  · rw [condNZ (rootPositive (show 1 ≤ 4 by decide)),
      eqvMiss _ _ (show lit 4 ≠ O from (ltNe (ltLit (show 1 < 4 by decide))).symm),
      eqvMiss _ _ (ltNe (ltLit (show 2 < 4 by decide))).symm,
      eqvMiss _ _ (ltNe (ltLit (show 3 < 4 by decide))).symm];rfl

theorem numCanonical (t d : M) :
    normN (pairN t d) = pairN t d ↔ ∃ j : Nat, j ≤ 4 ∧ t = lit j ∧ NumData j d = d := by
  constructor
  · intro h
    obtain ⟨j,b,rfl⟩ := numTag _ _ h
    rw [numShape b,pairEq] at h
    exact ⟨j,b,rfl,h.2⟩
  · rintro ⟨j,b,rfl,k⟩;rw [numShape b,k]
#print axioms numCanonical
end Aperture.PRA.Finite.Checker
