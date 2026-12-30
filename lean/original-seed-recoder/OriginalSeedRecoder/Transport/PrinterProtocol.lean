import OriginalSeedRecoder.Transport.PrinterWire
import OriginalSeedRecoder.Transport.PrinterProgram

/-! Local symbolic transitions for the executable printer. The split
    distinguishes program recursion from stencil recursion at a seal. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


def boxP (tag n x : M) := pairN tag (pairN n x)
theorem startP (i : M) :
    let p := G (G i)
    let n := F (G i)
    let d := F i
    let t := tagP p
    let v := bodyP p
    at1 progs.w.enter i =
      cond t (ret (pairN n (G (G p))))
        (eqv t (lit 2)
          (req (regN d (P n) (F v)) (boxP O n (regN d (P n) (G v))))
          (eqv t (lit 3)
            (req (regN d (P n) (F v)) (boxP (lit 3) n (cardN d (G v))))
            (req (regN d (P n) v) (boxP Z n t)))) := by
  simp only [progs,printProg,at1,eqvE,tagP,bodyP,boxP,regN,pra_eval];rfl

theorem stopP (n t v : M) :
    at1 progs.w.back (pairN (boxP Z n t) v) = ret (pairN n (pairN t v)) := by
  simp only [progs,printProg,boxP,at1,pra_eval]

theorem nextP (n p v : M) :
    at1 progs.w.back (pairN (boxP O n p) v) = req p (boxP (lit 2) n v) := by
  simp only [progs,printProg,boxP,at1,pra_eval,eqvE,O,lit,eqvHit _ _ rfl]

theorem finalP (n x y : M) :
    at1 progs.w.back (pairN (boxP (lit 2) n x) y) =
      ret (pairN n (pairN (lit 2) (pairN x y))) := by
  simp (config := { decide := true }) only
    [progs,printProg,boxP,at1,pra_eval,eqvE,Exec.eqvLit,condNZ twoPositive,ite_false,ite_true]

theorem sealPBack (n x y : M) :
    at1 progs.w.back (pairN (boxP (lit 3) n x) y) =
      ret (pairN n (pairN (lit 3) (pairN y x))) := by
  simp (config := { decide := true }) only
    [progs,printProg,boxP,at1,pra_eval,eqvE,Exec.eqvLit,condNZ
      (show (lit 3 : M) ≠ Z from Equations.nz _),ite_false]

theorem validP : progs.Valid M := by
  refine ⟨progSafe,?_⟩
  intro i
  simp only [Schema.Local,syntaxP,show progs.geometry = progProfile from rfl,
    progArity,progLeft,progRight,startP]
  by_cases h : tagP (G (G i)) = Z
  · rw [h,condZ,condZ]
    exact .inl ⟨rfl,_,rfl⟩
  by_cases a : tagP (G (G i)) = lit 2
  · simp only [condNZ h,eqvHit _ _ a]
    exact .inr ⟨twoPositive,_,_,rfl,(by rw [regN,sndPair,sndPair]),.inr ⟨twoNotOne,fun v =>
      ⟨_,_,nextP ..,(by rw [regN,sndPair,sndPair]),fun u => ⟨_,finalP ..⟩⟩⟩⟩
  by_cases b : tagP (G (G i)) = lit 3
  · simp only [condNZ h,eqvMiss _ _ a,eqvHit _ _ b]
    exact .inr ⟨Equations.nz _,_,_,rfl,(by rw [regN,sndPair,sndPair]),
      .inl ⟨True.intro,fun v => ⟨_,sealPBack ..⟩⟩⟩
  · simp only [condNZ h,eqvMiss _ _ a,eqvMiss _ _ b]
    exact .inr ⟨Equations.nz _,_,_,rfl,(by rw [regN,sndPair,sndPair]),
      .inl ⟨True.intro,fun v => ⟨_,stopP ..⟩⟩⟩

#print axioms validP
end Aperture.PRA.Finite.Printer