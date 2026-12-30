import OriginalSeedRecoder.Arithmetic.PRAPublic

namespace Aperture.PRA.Exec
open Bridge Graded
open Aperture.Code (E remainder fifth revMap iterate tails)
variable {M : Type} [Ops M] [Model M]

@[pra_exec] theorem fixedDispatchE (d x k op a : E) (s : Fin 1 → M) :
    eval (Wide.dispatch 0 d x k op a) s =
      dispatch (lit 0) (eval d s) (eval x s) (eval k s) (eval op s) (eval a s) := by
  rw [show Wide.dispatch 0 d x k op a =
      Wide.Dynamic.dispatch (Code.constant 0) d x k op a from rfl,dispatchE,constE]

def pick (a l : M) := less a (P (F l)) a (P (F l))

@[pra_exec] theorem pickE (a l : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.pickIndex a l) s = pick (eval a s) (eval l s) := by
  unfold PrimitiveDescent.Encoded.pickIndex pick
  simp only [pra_exec,pra_eval] <;> rfl

def ticketBuild (d x k p l : M) :=
  let t := F (G p)
  let a := G (G p)
  cond t (read l (pick a l) k)
    (eqv t (lit 1) (out (protect d (frame 4 (pairN a l))) k)
     (eqv t (lit 2) (out x (put 1 (pairN (F a) l) (put 2 (pairN (G a) l) k)))
      (eqv t (lit 3)
        (out x (put 1 (pairN (F a) l) (put 5 (lit 0)
          (put 7 (pairN (G a) (pairN (lit 0) (lit 0))) k))))
        (out x (put 1 (pairN a l) (put 5 (lit 0)
          (put 6 (pairN d (pairN (lit (Graded.Code.link (Graded.gap 1))) (lit 1))) k)))))))

@[pra_exec] theorem ticketBuildE (d x k p l : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.build d x k p l) s = ticketBuild (eval d s) (eval x s) (eval k s) (eval p s) (eval l s) := by
  unfold PrimitiveDescent.Encoded.build ticketBuild
  simp only [pra_exec,pra_eval] <;> rfl

def ticketWire (d x k w z r : M) :=
  let t := F (G w)
  let a := G (G w)
  let data := pairN z (pairN r x)
  cond t (out (guardBox d (gapAt z) (flip r) x) k)
    (eqv t (lit 1) (hit d a x k z r)
      (eqv t (lit 2)
        (out (protect d (frame 5 (pairN (F a) (pairN (G a) data)))) k)
        (out (protect d (frame 6 (pairN a data))) k)))

@[pra_exec] theorem ticketWireE (d x k w z r : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.wire d x k w z r) s = ticketWire (eval d s) (eval x s) (eval k s) (eval w s) (eval z s) (eval r s) := by
  unfold PrimitiveDescent.Encoded.wire ticketWire
  simp only [pra_exec,pra_eval] <;> rfl

def ticketDispatch (d root x k op : M) :=
  let t := F op
  let u := G op
  eqv t (lit 0) (dispatch (lit 0) d x k op root)
    (eqv t (lit 1) (ticketBuild d x k (F u) (G u))
      (eqv t (lit 7) (ticketWire d x k (F u) (F (G u)) (G (G u)))
        (dispatch (lit 0) d x k op (lit 0))))

@[pra_exec] theorem ticketDispatchE (d root x k op : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.dispatch d root x k op) s = ticketDispatch (eval d s) (eval root s) (eval x s) (eval k s) (eval op s) := by
  unfold PrimitiveDescent.Encoded.dispatch ticketDispatch
  simp only [pra_exec,pra_eval] <;> rfl

def bodyDigit (p l : M) :=
  let t := F (G p)
  let a := G (G p)
  let i := pick a l
  cond t (cond (F p) i (plusM (plusM i i) (plusM i (plusM i i)))) t

@[pra_exec] theorem bodyDigitE (p l : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.outBody p l) s = bodyDigit (eval p s) (eval l s) := by
  unfold PrimitiveDescent.Encoded.outBody bodyDigit
  simp only [pra_exec,pra_eval] <;> rfl

def wireDigit (w : M) :=
  let t := F (G w)
  let a := G (G w)
  cond t (lit 0)
    (eqv t (lit 1) (cond (F w) (S a) (S (S (S a))))
      (eqv t (lit 2) (lit 1) (lit 2)))

@[pra_exec] theorem wireDigitE (w : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.outWire w) s = wireDigit (eval w s) := by
  unfold PrimitiveDescent.Encoded.outWire wireDigit
  simp only [pra_exec,pra_eval] <;> rfl

def emit (root op : M) :=
  let t := F op
  let u := G op
  eqv t (lit 0) (F root)
    (eqv t (lit 1) (bodyDigit (F u) (G u))
      (eqv t (lit 7) (wireDigit (F u)) (lit 0)))

@[pra_exec] theorem emitE (root op : E) (s : Fin 1 → M) :
    eval (PrimitiveDescent.Encoded.emit root op) s = emit (eval root s) (eval op s) := by
  unfold PrimitiveDescent.Encoded.emit emit
  simp only [pra_exec,pra_eval] <;> rfl

def stream (d g root x k op w : M) :=
  pairN (pairN d (pairN g root)) (pairN (pairN x (consN op k)) w)

theorem driverMove (d g root x k op w : M) :
    at1 PrimitiveDescent.Encoded.next (stream d g root x k op w) =
      pairN (pairN d (pairN g root))
        (pairN (P (ticketDispatch d root x k op)) (consN (emit root op) w)) := by
  unfold at1 PrimitiveDescent.Encoded.next stream
  simp only [pra_exec,pra_eval]

theorem nextDigit (d g root x k op w : M) :
    Joint.emitAt (stream d g root x k op w) = emit root op := by
  rw [Joint.emitAt,driverMove,sndPair,sndPair,headCons]

#print axioms driverMove
#print axioms nextDigit

end Aperture.PRA.Exec
