import OriginalSeedRecoder.Transport.ReviewFormInd

/-! The interpreted Boolean checker sees the correct grade under
    arbitrary nested binders. Its width channel is computed, not assumed
    to agree with the caller's grade. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (litInjective ltLit eqv eqvE eqvHit eqvMiss lessE small large)

def resultF (c a : M) := readN Q.wfF c a
def slotType (t s : M) := eqv t O s (S s)
def atomCheck (c t s x y : M) :=
  let e := slotType t s
  cond t O (guardM (guardM (atM e (F c)) (hasM c s x)) (hasM c e y))

theorem resultAtom {t : M} (h : t <ₚ lit 3) (d c : M) :
    resultF c (pairN t d) = pairN (F c)
      (atomCheck c t (F d) (F (G d)) (G (G d))) := by
  rw [resultF,Printer.readLeaf _ h]
  simp only [Q.wfF,at1,eqvE,pra_eval];rfl

theorem resultNeg (c d : M) : resultF c (pairN (lit 3) d) = resultF c d := by
  rw [resultF,Printer.readNeg]
  simp only [closeD,Q.wfF,at1,eqvE,pra_eval,eqvHit _ _ rfl];rfl

theorem resultBinary {t : M} (a : lit 3 <ₚ t) (b : t <ₚ lit 7) (d c : M) :
    resultF c (pairN t d) =
    pairN (F (resultF c (G d))) (guardM (wfM c (F d)) (wfM c (G d))) := by
  rw [resultF,Printer.readPair _ a b]
  simp only [closeD,Q.wfF,at1,eqvE,lessE,pra_eval,eqvMiss _ _ (ltNe a).symm,small b];rfl

theorem resultQuant {t : M} (h : lit 7 ≤ₚ t) (d c : M) :
    let k := pushM c (F d)
    let n := F (resultF k (G d))
    resultF c (pairN t d) = pairN n (guardM (atM (F d) n) (wfM k (G d))) := by
  have e : t ≠ lit 3 := (ltNe (leTrans (ltLit (show 3 < 7 by decide)) h)).symm
  rw [resultF,Printer.readQuant _ h]
  simp only [closeD,shiftD,Q.wfF,Q.ltB,at1,eqvE,lessE,pra_eval,eqvMiss _ _ e,large h];rfl

theorem resultGrade (c x : M) : F (resultF c x) = F c := by
  refine byForm (fun x c => F (resultF c x) = F c)
    (Test.eq (readTerm Q.wfF Num.arg.snd Num.arg.fst).fst Num.arg.snd.fst)
    (fun t c => pushM c t) (pushTerm Num.arg.snd Num.arg.fst.snd.fst)
    ?_ ?_ ?_ ?_ x c
  · intro t d k h;rw [resultAtom h,fstPair]
  · intro d k h;rw [resultNeg,h]
  · intro t d k a b _ h;rw [resultBinary a b,fstPair,h]
  · intro t d k a h;rw [resultQuant a,fstPair,h,ctxWidth]

theorem wfAtom {t : M} (h : t <ₚ lit 3) (d c : M) :
    wfM c (pairN t d) = atomCheck c t (F d) (F (G d)) (G (G d)) := by
  change G (resultF c _) = _
  rw [resultAtom h,sndPair]
theorem wfBottom (c : M) : wfM c Z = O := by
  have h := wfAtom (t:=Z) (ltLit (show 0 < 3 by decide)) Z c
  rw [zeroPair,atomCheck,condZ] at h
  exact h
theorem wfEq (c s x y : M) :
    wfM c (bin 1 s (pairN x y)) ≠ Z ↔ (s <ₚ F c ∧ hasM c s x ≠ Z) ∧ hasM c s y ≠ Z := by
  rw [bin,wfAtom (ltLit (show 1 < 3 by decide)),fstPair,sndPair,fstPair,sndPair]
  simp only [atomCheck,slotType,eqvHit _ _ (show (lit 1:M) = O from rfl),
    condNZ (show (lit 1:M) ≠ Z from Equations.nz _),andNZ,atNZ]
theorem wfMem (c s x y : M) :
    wfM c (bin 2 s (pairN x y)) ≠ Z ↔
      (S s <ₚ F c ∧ hasM c s x ≠ Z) ∧ hasM c (S s) y ≠ Z := by
  rw [bin,wfAtom (ltLit (show 2 < 3 by decide)),fstPair,sndPair,fstPair,sndPair]
  simp only [atomCheck,slotType,eqvMiss _ _ twoNotOne,condNZ twoPositive,andNZ,atNZ]
theorem wfNeg (c d : M) : wfM c (pairN (lit 3) d) = wfM c d := by
  exact congrArg G (resultNeg c d)
theorem wfBinary {t : M} (a : lit 3 <ₚ t) (b : t <ₚ lit 7) (c l r : M) :
    wfM c (pairN t (pairN l r)) ≠ Z ↔ wfM c l ≠ Z ∧ wfM c r ≠ Z := by
  change G (resultF c _) ≠ _ ↔ _
  rw [resultBinary a b,sndPair,fstPair,sndPair,andNZ]
theorem wfQuant {t : M} (h : lit 7 ≤ₚ t) (c s x : M) :
    wfM c (pairN t (pairN s x)) ≠ Z ↔ s <ₚ F c ∧ wfM (pushM c s) x ≠ Z := by
  change G (resultF c _) ≠ _ ↔ _
  rw [resultQuant h,sndPair,fstPair,sndPair,resultGrade,ctxWidth,andNZ,atNZ]

#print axioms resultGrade
#print axioms wfEq
#print axioms wfMem
#print axioms wfQuant
end Aperture.PRA.Finite.Checker
