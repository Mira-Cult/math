import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaDepth
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (liftM substM underM termLift)
declare_model_quote qliftM for liftM [a, b, c] unfolding [Checker.liftM]
declare_model_quote qsubstM for substM [a, b, c, d]
declare_model_quote qtermLift for termLift [a, b, c] unfolding [termLift, Checker.nLift]
declare_model_quote qunderM for underM [a, b, c]

theorem liftBot (s k d : M) : liftM s k (pairN Z d) = pairN Z d := by
  rw [Checker.liftM,Printer.readLeaf _ (t:=Z) (ltLit (show 0 < 3 by decide))]
  simp only [DescentReview.Q.liftF,DescentReview.Q.change,at1,pra_eval]
theorem subBot (s k w d : M) : substM s k w (pairN Z d) = pairN Z d := by
  rw [substM,Printer.readLeaf _ (t:=Z) (ltLit (show 0 < 3 by decide))]
  simp only [DescentReview.Q.substF,DescentReview.Q.change,at1,pra_eval]

def scopeStep (t e : M) := pairN (F e) (pairN (underM (F e) (F (G e)) t) (termLift t Z (G (G e))))
def depthChangeN (a s k w : M) := BoolCode.both
    (BoolCode.test (depth (liftM s k a)) (depth a)) (BoolCode.test (depth (substM s k w a)) (depth a))

theorem depthChange (s k w a : M) : depth (liftM s k a) = depth a ∧ depth (substM s k w a) = depth a := by
  have goal := Checker.byForm (fun a e => depth (liftM (F e) (F (G e)) a) = depth a ∧
      depth (substM (F e) (F (G e)) (G (G e)) a) = depth a)
    ⟨depthChangeN (F sym) (F (G sym)) (F (G (G sym))) (G (G (G sym))),
      by intro u;simp only [depthChangeN,omega_quote,BoolCode.both_iff,BoolCode.test_iff]⟩
    scopeStep ⟨scopeStep (F (G (F sym))) (G sym),by intro u;simp only [scopeStep,omega_quote]⟩
    (by intro t d e h
        by_cases q : t = Z
        · rw [q,liftBot,subBot];exact ⟨rfl,rfl⟩
        obtain ⟨m,x,y,rfl⟩ : ∃ m x y, d = pairN m (pairN x y) :=
          ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
        simp only [Checker.liftAtomM h q,Checker.subAtomM h q,depthLeaf h,fstPair,and_self])
    (by intro d e ih
        simp only [Checker.liftNegM,Checker.subNegM,depthNeg,ih.1,ih.2,and_self])
    (by intro t d e l h x y
        obtain ⟨a,b,rfl⟩ : ∃ a b, d = pairN a b := ⟨_,_,(pair_decode _).symm⟩
        rw [fstPair] at x;rw [sndPair] at y
        simp only [Checker.liftPairM l h,Checker.subPairM l h,depthPair l h,
          fstPair,sndPair,x.1,x.2,y.1,y.2,and_self])
    (by intro t d e l h
        obtain ⟨a,b,rfl⟩ : ∃ a b, d = pairN a b := ⟨_,_,(pair_decode _).symm⟩
        simp only [scopeStep,fstPair,sndPair] at h
        simp only [Checker.liftQuantM l,Checker.subQuantM l,depthQuant l,
          fstPair,sndPair,h.1,h.2,and_self]) a (pairN s (pairN k w))
  simpa only [fstPair,sndPair] using goal

theorem depthLift (s k a : M) : depth (liftM s k a) = depth a := (depthChange s k Z a).1
theorem depthSub (s k w a : M) : depth (substM s k w a) = depth a := (depthChange s k w a).2

#print axioms depthLift
#print axioms depthSub
end Aperture.PRA.Finite.View
