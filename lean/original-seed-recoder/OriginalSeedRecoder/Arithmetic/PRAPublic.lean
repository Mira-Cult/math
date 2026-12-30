import OriginalSeedRecoder.Arithmetic.PRAFrames

namespace Aperture.PRA.Exec
open Bridge Graded
open Aperture.Code (E remainder fifth revMap iterate tails)
variable {M : Type} [Ops M] [Model M]

def protect (d f : M) :=
  guardBox d (lit (Graded.Code.link (.shift 0))) (lit 0) f

@[pra_exec] theorem protectE (d f : E) (s : Fin 1 → M) :
    eval (Wide.protect d f) s = protect (eval d s) (eval f s) := by
  unfold Wide.protect protect
  simp only [pra_exec,pra_eval] <;> rfl

def movePool (d l : M) :=
  let n := F l
  let acc := pairN (G l) (lit 0)
  let body := run Wide.drag n (pairN d acc)
  pairN n (at2 (revMap (.proj 0)) n (G (G body)))

@[pra_exec] theorem movePoolE (d l : E) (s : Fin 1 → M) :
    eval (Wide.movePool d l) s = movePool (eval d s) (eval l s) := by
  unfold Wide.movePool movePool
  simp only [pra_exec,pra_eval] <;> rfl

def build (d x k a p l : M) :=
  let q := P p
  let t := at2 remainder a (lit 5)
  cond p (read l (at2 remainder a (F l)) k)
    (cond t (read l (at2 remainder (at1 fifth a) (F l)) k)
      (eqv t (lit 1) (out (protect d (frame 4 (pairN q l))) k)
       (eqv t (lit 2) (out x (put 1 (pairN q l) (put 2 (pairN q l) k)))
        (eqv t (lit 3)
          (out x (put 1 (pairN q l) (put 5 (lit 0)
            (put 7 (pairN d (pairN (lit 0) (lit 0))) k))))
          (out x (put 1 (pairN q l) (put 5 (lit 0)
            (put 6 (pairN d (pairN (lit (Graded.Code.link (Graded.gap 1))) (lit 1))) k))))))))

@[pra_exec] theorem buildE (d x k a p l : E) (s : Fin 1 → M) :
    eval (Wide.buildCode d x k a p l) s = build (eval d s) (eval x s) (eval k s) (eval a s) (eval p s) (eval l s) := by
  unfold Wide.buildCode build
  simp only [pra_exec,pra_eval] <;> rfl

def arrowCall (d x k data : M) :=
  let u := F data
  let v := F (G data)
  let z := F (G (G data))
  let r := F (G (G (G data)))
  let g := G (G (G (G data)))
  out x (put 7 (pairN u (pairN z (flip r)))
    (put 3 (protect d g) (put 7 (pairN v (pairN z r)) k)))

@[pra_exec] theorem arrowCallE (d x k data : E) (s : Fin 1 → M) :
    eval (Wide.arrowCall d x k data) s = arrowCall (eval d s) (eval x s) (eval k s) (eval data s) := by
  unfold Wide.arrowCall arrowCall
  simp only [pra_exec,pra_eval] <;> rfl

def call (d x k f : M) :=
  let t := tag f
  let u := args f
  eqv t (lit 9) (callGuard x k u)
    (eqv t (lit 4) (callClosure x k u)
      (eqv t (lit 5) (arrowCall d x k u)
        (cond t (out (protect d (signal x)) k)
          (eqv t (lit 7) (out (protect d (frame 8 (pairN (F u) x))) k)
            (eqv t (lit 8) (out x (put 8 u k)) halt)))))

@[pra_exec] theorem callE (d x k f : E) (s : Fin 1 → M) :
    eval (Wide.callCode d x k f) s = call (eval d s) (eval x s) (eval k s) (eval f s) := by
  unfold Wide.callCode call
  simp only [pra_exec,pra_eval] <;> rfl

def opening (d x k : M) :=
  let t := tag x
  let u := args x
  let n := F u
  let data := G u
  let z := F data
  let r := F (G data)
  let g := G (G data)
  eqv t (lit 9)
    (cond n halt (out g (put 4 (lit 0)
      (put 6 (pairN (P n) (pairN (liftAt (lit 0) z) r)) k))))
    (eqv t (lit 4)
      (out x (put 1 (pairN n (movePool d data)) k))
      (eqv t (lit 6)
        (out (protect d g) (put 4 (lit 0) (put 7 (pairN n (pairN (S z) r)) k)))
        (eqv t (lit 7)
          (cond data halt (out (protect d (frame 7 (pairN n (lit 0)))) k))
          halt)))

@[pra_exec] theorem openingE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.openingCode d x k) s = opening (eval d s) (eval x s) (eval k s) := by
  unfold Wide.openingCode opening
  simp only [pra_exec,pra_eval] <;> rfl

def observe (d x k : M) :=
  let u := G (protect d x)
  let f := G (tail u)
  cond u halt (cond (head u) (cond (F (tail u))
    (eqv (tag f) (lit 1) (out x (lit 0))
      (eqv (tag f) (lit 2) (out x (put 10 (args f) k)) halt))
    halt) halt)

@[pra_exec] theorem observeE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.observeCode d x k) s = observe (eval d s) (eval x s) (eval k s) := by
  unfold Wide.observeCode observe
  simp only [pra_exec,pra_eval] <;> rfl

def send (d c x k z : M) :=
  let g := guardBox d (pin c z) (lit 1) x
  let data := consN c (pairN z g)
  out (protect d (frame 3 data data)) k

@[pra_exec] theorem sendE (d c x k z : E) (s : Fin 1 → M) :
    eval (Wide.send d c x k z) s = send (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Wide.send send
  simp only [pra_exec,pra_eval] <;> rfl

def keep (d c z k u : M) :=
  eqv (tag u) (lit 1) halt
    (eqv (tag u) (lit 2) halt
      (out (guardBox d (pin c z) (lit 0) u) k))

@[pra_exec] theorem keepE (d c z k u : E) (s : Fin 1 → M) :
    eval (Wide.keepPayload d c z k u) s = keep (eval d s) (eval c s) (eval z s) (eval k s) (eval u s) := by
  unfold Wide.keepPayload keep
  simp only [pra_exec,pra_eval] <;> rfl

def receive (d c x k z : M) :=
  let a := G (protect d x)
  cond a halt (eqv (head a) c
    (eqv (F (tail a)) z (keep d c z k (G (tail a))) halt) halt)

@[pra_exec] theorem receiveE (d c x k z : E) (s : Fin 1 → M) :
    eval (Wide.receive d c x k z) s = receive (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Wide.receive receive
  simp only [pra_exec,pra_eval] <;> rfl

def hit (d c x k z r : M) :=
  let go := cond r (receive d c x k z) (send d c x k z)
  cond c go (cond z halt go)

@[pra_exec] theorem hitE (d c x k z r : E) (s : Fin 1 → M) :
    eval (Wide.hitCode d c x k z r) s = hit (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) (eval r s) := by
  unfold Wide.hitCode hit
  simp only [pra_exec,pra_eval] <;> rfl

def launch (d x k a : M) :=
  let initial := prepend (protect d (lit (Graded.Code.box .dot))) (lit (Graded.Code.pool []))
  out x (put 1 (pairN a initial) (put 9 (lit 0) k))

@[pra_exec] theorem launchE (d x k a : E) (s : Fin 1 → M) :
    eval (Wide.launchCode d x k a) s = launch (eval d s) (eval x s) (eval k s) (eval a s) := by
  unfold Wide.launchCode launch
  simp only [pra_exec,pra_eval] <;> rfl

def second (d x k u : M) :=
  out x (put 1 u (put 3 (protect d x) k))

@[pra_exec] theorem secondE (d x k u : E) (s : Fin 1 → M) :
    eval (Wide.continueCode d x k u) s = second (eval d s) (eval x s) (eval k s) (eval u s) := by
  unfold Wide.continueCode second
  simp only [pra_exec,pra_eval] <;> rfl

def unpack (d x k : M) := out (protect d x) (put 4 (lit 0) k)

@[pra_exec] theorem unpackE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.openCode d x k) s = unpack (eval d s) (eval x s) (eval k s) := by
  unfold Wide.openCode unpack
  simp only [pra_exec,pra_eval] <;> rfl

def loop (d x k u : M) :=
  cond (F u) (out x k)
    (out x (put 3 (protect d (G u)) (put 8 (pairN (P (F u)) (G u)) k)))

@[pra_exec] theorem loopE (d x k u : E) (s : Fin 1 → M) :
    eval (Wide.loopCode d x k u) s = loop (eval d s) (eval x s) (eval k s) (eval u s) := by
  unfold Wide.loopCode loop
  simp only [pra_exec,pra_eval] <;> rfl

def ask (d k f a : M) :=
  out (protect d (frame 7 (pairN a (lit 1))))
    (put 3 (protect d f) (put 9 (lit 0) k))

@[pra_exec] theorem askE (d k f a : E) (s : Fin 1 → M) :
    eval (Wide.askCode d k f a) s = ask (eval d s) (eval k s) (eval f s) (eval a s) := by
  unfold Wide.askCode ask
  simp only [pra_exec,pra_eval] <;> rfl

def wire (g d x k w z r a : M) :=
  let u := P w
  let data := pairN z (pairN r x)
  let sendHit (j : M) := hit d (at2 remainder j (S g)) x k z r
  cond a (out (guardBox d (gapAt z) (flip r) x) k)
    (cond w (sendHit (P a))
      (eqv a (lit 1) (out (protect d (frame 5 (pairN u (pairN u data)))) k)
        (eqv a (lit 2) (out (protect d (frame 6 (pairN u data))) k)
          (sendHit (subM a (lit 3))))))

@[pra_exec] theorem wireE (g d x k w z r a : E) (s : Fin 1 → M) :
    eval (Wide.Dynamic.wireCode g d x k w z r a) s = wire (eval g s) (eval d s) (eval x s) (eval k s) (eval w s) (eval z s) (eval r s) (eval a s) := by
  unfold Wide.Dynamic.wireCode wire
  simp only [pra_exec,pra_eval] <;> rfl

def dispatch (g d x k op a : M) :=
  let t := F op
  let u := G op
  eqv t (lit 0) (launch d x k a)
    (eqv t (lit 1) (build d x k a (F u) (G u))
    (eqv t (lit 2) (second d x k u)
    (eqv t (lit 3) (call d x k u)
    (eqv t (lit 4) (opening d x k)
    (eqv t (lit 5) (unpack d x k)
    (eqv t (lit 6) (transport x k u)
    (eqv t (lit 7) (wire g d x k (F u) (F (G u)) (G (G u)) a)
    (eqv t (lit 8) (loop d x k u)
    (eqv t (lit 9) (observe d x k)
      (ask d k u a))))))))))

@[pra_exec] theorem dispatchE (g d x k op a : E) (s : Fin 1 → M) :
    eval (Wide.Dynamic.dispatch g d x k op a) s = dispatch (eval g s) (eval d s) (eval x s) (eval k s) (eval op s) (eval a s) := by
  unfold Wide.Dynamic.dispatch dispatch
  simp only [pra_exec,pra_eval] <;> rfl

theorem publicStep {q : M} (live : G q ≠ Z) (g d a : M) :
    Joint.forward g d q a =
      P (dispatch g d (F q) (tail (G q)) (head (G q)) a) := by
  unfold Joint.forward at1 Wide.Dynamic.machine
  simp only [pra_exec,pra_eval]
  rw [condNZ live]

theorem activeStep (g d x k op a : M) :
    Joint.forward g d (pairN x (consN op k)) a = P (dispatch g d x k op a) := by
  rw [publicStep, fstPair, sndPair, headCons, tailCons]
  rw [sndPair]
  exact Equations.nz _

#print axioms activeStep

end Aperture.PRA.Exec
