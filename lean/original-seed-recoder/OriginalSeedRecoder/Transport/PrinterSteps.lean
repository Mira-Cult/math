import OriginalSeedRecoder.Transport.PrinterSeed

/-! Contextual big-step rules for the *actual* compiler stack in any
    PRA model. Each descent and return takes exactly one stack operation. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

def ret (v : M) := pairN Z v
def req (i k : M) := pairN (S i) k
def Call (w : Machine) (i n v s : M) :=
  PRA.run (Walk.advance w) n (pairN (at1 w.enter i) s) = pairN (ret v) s

@[pra_eval] theorem giveE (x : E) (a : Fin 1 → M) :
    eval (out x) a = ret (eval x a) := by simp only [out,ret,pra_eval,lit]
@[pra_eval] theorem askE (x k : E) (a : Fin 1 → M) :
    eval (ask x k) a = req (eval x a) (eval k a) := by simp only [ask,req,pra_eval]

theorem enterM (w : Machine) (i k s : M) :
    at1 (Walk.advance w) (pairN (req i k) s) =
      pairN (at1 w.enter i) (consN k s) := by
  unfold at1 Walk.advance req
  simp only [pra_eval];rfl

theorem backM (w : Machine) (v k s : M) :
    at1 (Walk.advance w) (pairN (ret v) (consN k s)) =
      pairN (at1 w.back (pairN k v)) s := by
  unfold at1 Walk.advance ret
  simp only [pra_eval,condNZ (show consN k s ≠ Z from Equations.nz _)];rfl

theorem stay (w : Machine) (v : M) :
    at1 (Walk.advance w) (pairN (ret v) Z) = pairN (ret v) Z := by
  simp only [at1,Walk.advance,ret,pra_eval]

theorem runFirst (w : E) (n i : M) :
    PRA.run w (S n) i = PRA.run w n (at1 w i) := by
  have h := runPlus w O n i
  rw [O,addSucc,addZero,runS w Z,runZ] at h
  exact h

variable {w : Machine} {i n j k v s y m a b z : M}

theorem block (u : Call w i n v (consN k s)) :
    PRA.run (Walk.advance w) (S (S n)) (pairN (req i k) s) =
    pairN (at1 w.back (pairN k v)) s := by
  rw [runS,runFirst,enterM,u,backM]

theorem leaf (u : at1 w.enter i = ret v) : Call w i Z v s := by
  rw [Call,u,runZ]

theorem single (u : at1 w.enter i = req j k)
    (f : Call w j n y (consN k s))
    (g : at1 w.back (pairN k y) = ret v) :
    Call w i (S (S n)) v s := by
  rw [Call,u,block f,g]

theorem double (u : at1 w.enter i = req j k)
    (f : Call w j n y (consN k s))
    (g : at1 w.back (pairN k y) = req a b)
    (h : Call w a m z (consN b s))
    (r : at1 w.back (pairN b z) = ret v) :
    Call w i (S (S n) ⊕ₚ S (S m)) v s := by
  rw [Call,u,runPlus,block f,g,block h,r]

theorem complete (u : Call w i n v Z) (b : n ≤ₚ m) :
    result w m i = v := by
  rw [result,pad u (stay _ _) b,fstPair,ret,sndPair]

#print axioms double
#print axioms complete
end Aperture.PRA.Finite.Printer