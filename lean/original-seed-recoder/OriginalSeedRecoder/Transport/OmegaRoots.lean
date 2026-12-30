import OriginalSeedRecoder.Transport.OmegaTwice
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

theorem growN (s x a b : M) :
    at1 grow (pairN s (pairN x (pairN a b))) =
      pairN (S s) (pairN x (pairN (expandN s b b x) (expandN s b b blankN))) := by
  simp only [at1,grow,pra_eval,fstPair,sndPair]

theorem memberZero (x y : M) : memberWN Z x y = dblWN y := condZ ..
theorem memberSuccRaw (s x y : M) :
    memberWN (S s) x y = expandN s (rootMN s x) (rootBN s x) y := by
  rw [memberWN,condS,predS]

theorem basisSucc (s x : M) : basisN (S s) x = at1 grow (basisN s x) :=
  runS ..

def roots (s x : M) :=
  pairN s (pairN x (pairN (memberWN s blankN x) (memberWN s blankN blankN)))

theorem basisRoots (s x : M) : basisN s x = roots s x := by
  refine bySort (fun t x => basisN t x = roots t x)
    ⟨BoolCode.test (basisN (F sym) (G sym)) (roots (F sym) (G sym)),
      by intro u;simp only [roots,omega_quote,BoolCode.test_iff]⟩
    (fun _ e => e) (fun _ _ => blankN) Num.arg.snd
    ⟨blankN,by intro u;simp only [omega_quote]⟩ ?_ ?_ s x
  · intro x;rw [basisN,runZ,roots,memberZero,memberZero]
  · intro t x h k
    rw [basisSucc,h,roots,growN,roots,memberSuccRaw,memberSuccRaw,rootMN,rootBN,k]
    simp only [roots,fstPair,sndPair]

theorem rootM (s x : M) : rootMN s x = memberWN s blankN x := by
  rw [rootMN,basisRoots,roots,sndPair,sndPair,fstPair]
theorem rootB (s x : M) : rootBN s x = memberWN s blankN blankN := by
  rw [rootBN,basisRoots,roots,sndPair,sndPair,sndPair]

theorem memberSucc (s x y : M) :
    memberWN (S s) x y =
      boxN (arrN (quantWN s (bothWN (memberWN s blankN x) (memberWN s blankN blankN))) (dblWN y)) := by
  rw [memberSuccRaw,rootM,rootB];rfl

theorem equalZero (x y : M) : equalWN Z x y = blankN := condZ ..
theorem equalSucc (s x y : M) :
    equalWN (S s) x y = quantWN s (bothWN (memberWN s blankN x) (memberWN s blankN y)) := by
  rw [equalWN,condS,predS,rootM,rootM]

#print axioms basisRoots
#print axioms memberSucc
#print axioms equalSucc
end Aperture.PRA.Finite.View
