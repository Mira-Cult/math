import OriginalSeedRecoder.Arithmetic.PRAExec

namespace Aperture.PRA.Exec
open Bridge Graded
open Aperture.Code (E remainder fifth revMap iterate tails)
variable {M : Type} [Ops M] [Model M]

attribute [pra_exec] eqvE lessE

@[pra_exec] theorem FE (x : E) (s : Fin 1 → M) :
    eval (Code.left x) s = F (eval x s) := by
  rw [Code.left,oneE]; rfl

@[pra_exec] theorem GE (x : E) (s : Fin 1 → M) :
    eval (Code.right x) s = G (eval x s) := by
  rw [Code.right,oneE]; rfl

def flip (x : M) := cond x O Z

@[pra_exec] theorem flipE (x : E) (s : Fin 1 → M) :
    eval (Code.neg x) s = flip (eval x s) := by
  rw [Code.neg,chooseE,constE,constE]; rfl

def getAt (w i : M) := head (run tails i w)

@[pra_exec] theorem getAtE (w i : E) (s : Fin 1 → M) :
    eval (Code.entry w i) s = getAt (eval w s) (eval i s) := by
  unfold Code.entry getAt
  simp only [pra_exec,pra_eval, Code.nth]

@[pra_exec] theorem consNE (x y : E) (s : Fin 1 → M) :
    eval (Code.consCode x y) s = consN (eval x s) (eval y s) := by
  rw [Code.consCode,incE,pairE]; rfl

def liftAt (p m : M) := pairN (S (F m)) (pairN (F (G m)) (consN p (G (G m))))

@[pra_exec] theorem liftAtE (p m : E) (s : Fin 1 → M) :
    eval (Graded.Code.liftCode p m) s = liftAt (eval p s) (eval m s) := by
  unfold Graded.Code.liftCode liftAt
  simp only [pra_exec,pra_eval]

def gapAt (z : M) := run (Graded.Code.liftCode (Code.constant 0) (.proj 0)) z (lit (Graded.Code.link (.shift 1)))

@[pra_exec] theorem gapAtE (z : E) (s : Fin 1 → M) :
    eval (Graded.Code.gapCode z) s = gapAt (eval z s) := by
  unfold Graded.Code.gapCode gapAt
  simp only [pra_exec,pra_eval]

def linkAt (r c m i : M) :=
  let depth := F m
  let n := F (G m)
  let f := getAt (G (G m)) i
  let yes := S i
  let flagged := cond f yes (eqv f (S c) yes Z)
  less i depth flagged
    (cond r (S (i ⊕ₚ n)) (less i (depth ⊕ₚ n) Z (S (i ⊖ₚ n))))

@[pra_exec] theorem linkAtE (r c m i : E) (s : Fin 1 → M) :
    eval (Graded.Code.getCode r c m i) s = linkAt (eval r s) (eval c s) (eval m s) (eval i s) := by
  unfold Graded.Code.getCode linkAt
  simp only [pra_exec,pra_eval, lit]

def summaryAt (m r v : M) :=
  let c := head v
  let j := linkAt r c m (F (tail v))
  let keep := consN c (pairN (P j) (G (tail v)))
  cond v Z (cond j Z (cond c keep (eqv (linkAt r (P c) m Z) O keep Z)))

@[pra_exec] theorem summaryAtE (m r v : E) (s : Fin 1 → M) :
    eval (Graded.Code.shiftSummary m r v) s = summaryAt (eval m s) (eval r s) (eval v s) := by
  unfold Graded.Code.shiftSummary summaryAt
  simp only [pra_exec,pra_eval]; rfl

def frame (t : Nat) (x : M) (v : M := Z) := pairN (pairN (lit t) x) v

@[pra_exec] theorem frameE (t : Nat) (x v : E) (s : Fin 1 → M) :
    eval (Graded.Code.make t x v) s = frame t (eval x s) (eval v s) := by
  unfold Graded.Code.make frame
  simp only [pra_exec,pra_eval]

def guardBox (h m r f : M) := frame 9 (pairN h (pairN m (pairN r f))) (summaryAt m r (G f))

@[pra_exec] theorem guardBoxE (h m r f : E) (s : Fin 1 → M) :
    eval (Graded.Code.makeGuard h m r f) s = guardBox (eval h s) (eval m s) (eval r s) (eval f s) := by
  unfold Graded.Code.makeGuard guardBox
  simp only [pra_exec,pra_eval]

def prepend (x l : M) := pairN (S (F l)) (consN x (G l))

@[pra_exec] theorem prependE (x l : E) (s : Fin 1 → M) :
    eval (Graded.Code.prepend x l) s = prepend (eval x s) (eval l s) := by
  unfold Graded.Code.prepend prepend
  simp only [pra_exec,pra_eval]

def put (t : Nat) (x k : M) := consN (pairN (lit t) x) k

@[pra_exec] theorem putE (t : Nat) (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.push t x k) s = put t (eval x s) (eval k s) := by
  unfold Graded.Code.push put
  simp only [pra_exec,pra_eval]

def out (x k : M) := S (pairN x k)

@[pra_exec] theorem outE (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.ret x k) s = out (eval x s) (eval k s) := by
  unfold Graded.Code.ret out
  simp only [pra_exec,pra_eval]

def halt  := (O : M)

@[pra_exec] theorem haltE  (s : Fin 1 → M) :
    eval (Graded.Code.block) s = halt  := by
  rw [Graded.Code.block,constE]; rfl

def read (l i k : M) := less i (F l) (out (getAt (G l) i) k) halt

@[pra_exec] theorem readE (l i k : E) (s : Fin 1 → M) :
    eval (Graded.Code.readPool l i k) s = read (eval l s) (eval i s) (eval k s) := by
  unfold Graded.Code.readPool read
  simp only [pra_exec,pra_eval]

def tag (v : M) := F (F v)

@[pra_exec] theorem tagE (v : E) (s : Fin 1 → M) :
    eval (Graded.Code.tag v) s = tag (eval v s) := by
  unfold Graded.Code.tag tag
  simp only [pra_exec,pra_eval]

def args (v : M) := G (F v)

@[pra_exec] theorem argsE (v : E) (s : Fin 1 → M) :
    eval (Graded.Code.args v) s = args (eval v s) := by
  unfold Graded.Code.args args
  simp only [pra_exec,pra_eval]

def callGuard (x k data : M) :=
  let n := F data
  let h := P n
  let m := F (G data)
  let r := F (G (G data))
  let g := G (G (G data))
  cond n halt (out (guardBox h m (flip r) x) (put 3 g (put 6 (pairN h (pairN m r)) k)))

@[pra_exec] theorem callGuardE (x k data : E) (s : Fin 1 → M) :
    eval (Graded.Code.guardedCall x k data) s = callGuard (eval x s) (eval k s) (eval data s) := by
  unfold Graded.Code.guardedCall callGuard
  simp only [pra_exec,pra_eval]

def callClosure (x k data : M) := out x (put 1 (pairN (F data) (prepend x (G data))) k)

@[pra_exec] theorem callClosureE (x k data : E) (s : Fin 1 → M) :
    eval (Graded.Code.closureCall x k data) s = callClosure (eval x s) (eval k s) (eval data s) := by
  unfold Graded.Code.closureCall callClosure
  simp only [pra_exec,pra_eval]

def signal (x : M) :=
  let info := consN Z (pairN Z (frame 2 x))
  frame 3 info info

@[pra_exec] theorem signalE (x : E) (s : Fin 1 → M) :
    eval (Graded.Code.signal x) s = signal (eval x s) := by
  unfold Graded.Code.signal signal
  simp only [pra_exec,pra_eval]; rfl

def shift (z : M) := pairN Z (pairN z Z)

@[pra_exec] theorem shiftE (z : E) (s : Fin 1 → M) :
    eval (Graded.Code.shiftLink z) s = shift (eval z s) := by
  unfold Graded.Code.shiftLink shift
  simp only [pra_exec,pra_eval, lit]

def pin (c z : M) := cond c (shift z) (liftAt c (shift (P z)))

@[pra_exec] theorem pinE (c z : E) (s : Fin 1 → M) :
    eval (Graded.Code.pin c z) s = pin (eval c s) (eval z s) := by
  unfold Graded.Code.pin pin
  simp only [pra_exec,pra_eval]

def transport (x k u : M) := out (guardBox (F u) (F (G u)) (G (G u)) x) k

@[pra_exec] theorem transportE (x k u : E) (s : Fin 1 → M) :
    eval (Graded.Code.transportCode x k u) s = transport (eval x s) (eval k s) (eval u s) := by
  unfold Graded.Code.transportCode transport
  simp only [pra_exec,pra_eval]

end Aperture.PRA.Exec
