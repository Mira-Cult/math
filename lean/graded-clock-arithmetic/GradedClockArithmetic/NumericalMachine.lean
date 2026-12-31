import PRALogic.ModelAutomation.PackedArithmetic
import GradedClocks.Internal.ApertureWideDual
import GradedClockArithmetic.Attributes

/-! Reusable numerical machine equations in arbitrary PRA models. The
packed arithmetic and fixed clock code are the only dependencies. The
identities concern local execution and packed words, not a proof-search
controller, source theory, or semantic well-foundedness. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code Aperture.Graded
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M] {n : Nat}

def eqv (x y a b : M) := cond ((x ⊖ₚ y) ⊕ₚ (y ⊖ₚ x)) a b
def less (x y a b : M) := cond (y ⊖ₚ x) b a

theorem eqvE (x y a b : PR n) (s : Fin n → M) :
    eval (Code.eqIf x y a b) s = eqv (eval x s) (eval y s) (eval a s) (eval b s) := by
  rw [Code.eqIf,chooseE,addE,subE,subE]; rfl

theorem lessE (x y a b : PR n) (s : Fin n → M) :
    eval (Code.ltIf x y a b) s = less (eval x s) (eval y s) (eval a s) (eval b s) := by
  rw [Code.ltIf,chooseE,subE]; rfl

theorem eqvHit {x y : M} (a b : M) (e : x = y) : eqv x y a b = a := by
  rw [eqv,e,subSelf,addZ,condZ]

theorem eqvMiss {x y : M} (a b : M) (e : x ≠ y) : eqv x y a b = b := by
  let v := Aperture.PRA.push x (Aperture.PRA.push y (Aperture.PRA.push a (Aperture.PRA.push b Fin.elim0)))
  have h := eqIfDiff (.proj 0) (.proj 1) (.proj 2) (.proj 3) v (by
    rw [Equations.proj,Equations.proj]; exact e)
  rw [eqvE] at h
  simp only [Equations.proj] at h; exact h

theorem small {x y : M} (h : x <ₚ y) (a b : M) : less x y a b = a := by
  rw [less,ltDiff h,condS]
theorem large {x y : M} (h : y ≤ₚ x) (a b : M) : less x y a b = b := by
  rw [less,show y ⊖ₚ x = Z from h,condZ]

attribute [clock_model] eqvE lessE

@[clock_model] theorem FE (x : E) (s : Fin 1 → M) :
    eval (Code.left x) s = F (eval x s) := by
  rw [Code.left,oneE]; rfl

@[clock_model] theorem GE (x : E) (s : Fin 1 → M) :
    eval (Code.right x) s = G (eval x s) := by
  rw [Code.right,oneE]; rfl

def flip (x : M) := cond x O Z

@[clock_model] theorem flipE (x : E) (s : Fin 1 → M) :
    eval (Code.neg x) s = flip (eval x s) := by
  rw [Code.neg,chooseE,constE,constE]; rfl

def getAt (w i : M) := head (run tails i w)

@[clock_model] theorem getAtE (w i : E) (s : Fin 1 → M) :
    eval (Code.entry w i) s = getAt (eval w s) (eval i s) := by
  unfold Code.entry getAt
  simp only [clock_model,pra_eval, Code.nth]

@[clock_model] theorem consNE (x y : E) (s : Fin 1 → M) :
    eval (Code.consCode x y) s = consN (eval x s) (eval y s) := by
  rw [Code.consCode,incE,pairE]; rfl

def liftAt (p m : M) := pairN (S (F m)) (pairN (F (G m)) (consN p (G (G m))))

@[clock_model] theorem liftAtE (p m : E) (s : Fin 1 → M) :
    eval (Graded.Code.liftCode p m) s = liftAt (eval p s) (eval m s) := by
  unfold Graded.Code.liftCode liftAt
  simp only [clock_model,pra_eval]

def gapAt (z : M) := run (Graded.Code.liftCode (Code.constant 0) (.proj 0)) z (lit (Graded.Code.link (.shift 1)))

@[clock_model] theorem gapAtE (z : E) (s : Fin 1 → M) :
    eval (Graded.Code.gapCode z) s = gapAt (eval z s) := by
  unfold Graded.Code.gapCode gapAt
  simp only [clock_model,pra_eval]

def linkAt (r c m i : M) :=
  let depth := F m
  let n := F (G m)
  let f := getAt (G (G m)) i
  let yes := S i
  let flagged := cond f yes (eqv f (S c) yes Z)
  less i depth flagged
    (cond r (S (i ⊕ₚ n)) (less i (depth ⊕ₚ n) Z (S (i ⊖ₚ n))))

@[clock_model] theorem linkAtE (r c m i : E) (s : Fin 1 → M) :
    eval (Graded.Code.getCode r c m i) s = linkAt (eval r s) (eval c s) (eval m s) (eval i s) := by
  unfold Graded.Code.getCode linkAt
  simp only [clock_model,pra_eval, lit]

def summaryAt (m r v : M) :=
  let c := head v
  let j := linkAt r c m (F (tail v))
  let keep := consN c (pairN (P j) (G (tail v)))
  cond v Z (cond j Z (cond c keep (eqv (linkAt r (P c) m Z) O keep Z)))

@[clock_model] theorem summaryAtE (m r v : E) (s : Fin 1 → M) :
    eval (Graded.Code.shiftSummary m r v) s = summaryAt (eval m s) (eval r s) (eval v s) := by
  unfold Graded.Code.shiftSummary summaryAt
  simp only [clock_model,pra_eval]; rfl

def frame (t : Nat) (x : M) (v : M := Z) := pairN (pairN (lit t) x) v

@[clock_model] theorem frameE (t : Nat) (x v : E) (s : Fin 1 → M) :
    eval (Graded.Code.make t x v) s = frame t (eval x s) (eval v s) := by
  unfold Graded.Code.make frame
  simp only [clock_model,pra_eval]

def guardBox (h m r f : M) := frame 9 (pairN h (pairN m (pairN r f))) (summaryAt m r (G f))

@[clock_model] theorem guardBoxE (h m r f : E) (s : Fin 1 → M) :
    eval (Graded.Code.makeGuard h m r f) s = guardBox (eval h s) (eval m s) (eval r s) (eval f s) := by
  unfold Graded.Code.makeGuard guardBox
  simp only [clock_model,pra_eval]

def prepend (x l : M) := pairN (S (F l)) (consN x (G l))

@[clock_model] theorem prependE (x l : E) (s : Fin 1 → M) :
    eval (Graded.Code.prepend x l) s = prepend (eval x s) (eval l s) := by
  unfold Graded.Code.prepend prepend
  simp only [clock_model,pra_eval]

def put (t : Nat) (x k : M) := consN (pairN (lit t) x) k

@[clock_model] theorem putE (t : Nat) (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.push t x k) s = put t (eval x s) (eval k s) := by
  unfold Graded.Code.push put
  simp only [clock_model,pra_eval]

def out (x k : M) := S (pairN x k)

@[clock_model] theorem outE (x k : E) (s : Fin 1 → M) :
    eval (Graded.Code.ret x k) s = out (eval x s) (eval k s) := by
  unfold Graded.Code.ret out
  simp only [clock_model,pra_eval]

def halt  := (O : M)

@[clock_model] theorem haltE  (s : Fin 1 → M) :
    eval (Graded.Code.block) s = halt  := by
  rw [Graded.Code.block,constE]; rfl

def read (l i k : M) := less i (F l) (out (getAt (G l) i) k) halt

@[clock_model] theorem readE (l i k : E) (s : Fin 1 → M) :
    eval (Graded.Code.readPool l i k) s = read (eval l s) (eval i s) (eval k s) := by
  unfold Graded.Code.readPool read
  simp only [clock_model,pra_eval]

def tag (v : M) := F (F v)

@[clock_model] theorem tagE (v : E) (s : Fin 1 → M) :
    eval (Graded.Code.tag v) s = tag (eval v s) := by
  unfold Graded.Code.tag tag
  simp only [clock_model,pra_eval]

def args (v : M) := G (F v)

@[clock_model] theorem argsE (v : E) (s : Fin 1 → M) :
    eval (Graded.Code.args v) s = args (eval v s) := by
  unfold Graded.Code.args args
  simp only [clock_model,pra_eval]

def callGuard (x k data : M) :=
  let n := F data
  let h := P n
  let m := F (G data)
  let r := F (G (G data))
  let g := G (G (G data))
  cond n halt (out (guardBox h m (flip r) x) (put 3 g (put 6 (pairN h (pairN m r)) k)))

@[clock_model] theorem callGuardE (x k data : E) (s : Fin 1 → M) :
    eval (Graded.Code.guardedCall x k data) s = callGuard (eval x s) (eval k s) (eval data s) := by
  unfold Graded.Code.guardedCall callGuard
  simp only [clock_model,pra_eval]

def callClosure (x k data : M) := out x (put 1 (pairN (F data) (prepend x (G data))) k)

@[clock_model] theorem callClosureE (x k data : E) (s : Fin 1 → M) :
    eval (Graded.Code.closureCall x k data) s = callClosure (eval x s) (eval k s) (eval data s) := by
  unfold Graded.Code.closureCall callClosure
  simp only [clock_model,pra_eval]

def signal (x : M) :=
  let info := consN Z (pairN Z (frame 2 x))
  frame 3 info info

@[clock_model] theorem signalE (x : E) (s : Fin 1 → M) :
    eval (Graded.Code.signal x) s = signal (eval x s) := by
  unfold Graded.Code.signal signal
  simp only [clock_model,pra_eval]; rfl

def shift (z : M) := pairN Z (pairN z Z)

@[clock_model] theorem shiftE (z : E) (s : Fin 1 → M) :
    eval (Graded.Code.shiftLink z) s = shift (eval z s) := by
  unfold Graded.Code.shiftLink shift
  simp only [clock_model,pra_eval, lit]

def pin (c z : M) := cond c (shift z) (liftAt c (shift (P z)))

@[clock_model] theorem pinE (c z : E) (s : Fin 1 → M) :
    eval (Graded.Code.pin c z) s = pin (eval c s) (eval z s) := by
  unfold Graded.Code.pin pin
  simp only [clock_model,pra_eval]

def transport (x k u : M) := out (guardBox (F u) (F (G u)) (G (G u)) x) k

@[clock_model] theorem transportE (x k u : E) (s : Fin 1 → M) :
    eval (Graded.Code.transportCode x k u) s = transport (eval x s) (eval k s) (eval u s) := by
  unfold Graded.Code.transportCode transport
  simp only [clock_model,pra_eval]

def protect (d f : M) :=
  guardBox d (lit (Graded.Code.link (.shift 0))) (lit 0) f

@[clock_model] theorem protectE (d f : E) (s : Fin 1 → M) :
    eval (Wide.protect d f) s = protect (eval d s) (eval f s) := by
  unfold Wide.protect protect
  simp only [clock_model,pra_eval] <;> rfl

def movePool (d l : M) :=
  let n := F l
  let acc := pairN (G l) (lit 0)
  let body := run Wide.drag n (pairN d acc)
  pairN n (at2 (revMap (.proj 0)) n (G (G body)))

@[clock_model] theorem movePoolE (d l : E) (s : Fin 1 → M) :
    eval (Wide.movePool d l) s = movePool (eval d s) (eval l s) := by
  unfold Wide.movePool movePool
  simp only [clock_model,pra_eval] <;> rfl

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

@[clock_model] theorem buildE (d x k a p l : E) (s : Fin 1 → M) :
    eval (Wide.buildCode d x k a p l) s = build (eval d s) (eval x s) (eval k s) (eval a s) (eval p s) (eval l s) := by
  unfold Wide.buildCode build
  simp only [clock_model,pra_eval] <;> rfl

def arrowCall (d x k data : M) :=
  let u := F data
  let v := F (G data)
  let z := F (G (G data))
  let r := F (G (G (G data)))
  let g := G (G (G (G data)))
  out x (put 7 (pairN u (pairN z (flip r)))
    (put 3 (protect d g) (put 7 (pairN v (pairN z r)) k)))

@[clock_model] theorem arrowCallE (d x k data : E) (s : Fin 1 → M) :
    eval (Wide.arrowCall d x k data) s = arrowCall (eval d s) (eval x s) (eval k s) (eval data s) := by
  unfold Wide.arrowCall arrowCall
  simp only [clock_model,pra_eval] <;> rfl

def call (d x k f : M) :=
  let t := tag f
  let u := args f
  eqv t (lit 9) (callGuard x k u)
    (eqv t (lit 4) (callClosure x k u)
      (eqv t (lit 5) (arrowCall d x k u)
        (cond t (out (protect d (signal x)) k)
          (eqv t (lit 7) (out (protect d (frame 8 (pairN (F u) x))) k)
            (eqv t (lit 8) (out x (put 8 u k)) halt)))))

@[clock_model] theorem callE (d x k f : E) (s : Fin 1 → M) :
    eval (Wide.callCode d x k f) s = call (eval d s) (eval x s) (eval k s) (eval f s) := by
  unfold Wide.callCode call
  simp only [clock_model,pra_eval] <;> rfl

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

@[clock_model] theorem openingE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.openingCode d x k) s = opening (eval d s) (eval x s) (eval k s) := by
  unfold Wide.openingCode opening
  simp only [clock_model,pra_eval] <;> rfl

def observe (d x k : M) :=
  let u := G (protect d x)
  let f := G (tail u)
  cond u halt (cond (head u) (cond (F (tail u))
    (eqv (tag f) (lit 1) (out x (lit 0))
      (eqv (tag f) (lit 2) (out x (put 10 (args f) k)) halt))
    halt) halt)

@[clock_model] theorem observeE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.observeCode d x k) s = observe (eval d s) (eval x s) (eval k s) := by
  unfold Wide.observeCode observe
  simp only [clock_model,pra_eval] <;> rfl

def send (d c x k z : M) :=
  let g := guardBox d (pin c z) (lit 1) x
  let data := consN c (pairN z g)
  out (protect d (frame 3 data data)) k

@[clock_model] theorem sendE (d c x k z : E) (s : Fin 1 → M) :
    eval (Wide.send d c x k z) s = send (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Wide.send send
  simp only [clock_model,pra_eval] <;> rfl

def keep (d c z k u : M) :=
  eqv (tag u) (lit 1) halt
    (eqv (tag u) (lit 2) halt
      (out (guardBox d (pin c z) (lit 0) u) k))

@[clock_model] theorem keepE (d c z k u : E) (s : Fin 1 → M) :
    eval (Wide.keepPayload d c z k u) s = keep (eval d s) (eval c s) (eval z s) (eval k s) (eval u s) := by
  unfold Wide.keepPayload keep
  simp only [clock_model,pra_eval] <;> rfl

def receive (d c x k z : M) :=
  let a := G (protect d x)
  cond a halt (eqv (head a) c
    (eqv (F (tail a)) z (keep d c z k (G (tail a))) halt) halt)

@[clock_model] theorem receiveE (d c x k z : E) (s : Fin 1 → M) :
    eval (Wide.receive d c x k z) s = receive (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) := by
  unfold Wide.receive receive
  simp only [clock_model,pra_eval] <;> rfl

def hit (d c x k z r : M) :=
  let go := cond r (receive d c x k z) (send d c x k z)
  cond c go (cond z halt go)

@[clock_model] theorem hitE (d c x k z r : E) (s : Fin 1 → M) :
    eval (Wide.hitCode d c x k z r) s = hit (eval d s) (eval c s) (eval x s) (eval k s) (eval z s) (eval r s) := by
  unfold Wide.hitCode hit
  simp only [clock_model,pra_eval] <;> rfl

def launch (d x k a : M) :=
  let initial := prepend (protect d (lit (Graded.Code.box .dot))) (lit (Graded.Code.pool []))
  out x (put 1 (pairN a initial) (put 9 (lit 0) k))

@[clock_model] theorem launchE (d x k a : E) (s : Fin 1 → M) :
    eval (Wide.launchCode d x k a) s = launch (eval d s) (eval x s) (eval k s) (eval a s) := by
  unfold Wide.launchCode launch
  simp only [clock_model,pra_eval] <;> rfl

def second (d x k u : M) :=
  out x (put 1 u (put 3 (protect d x) k))

@[clock_model] theorem secondE (d x k u : E) (s : Fin 1 → M) :
    eval (Wide.continueCode d x k u) s = second (eval d s) (eval x s) (eval k s) (eval u s) := by
  unfold Wide.continueCode second
  simp only [clock_model,pra_eval] <;> rfl

def unpack (d x k : M) := out (protect d x) (put 4 (lit 0) k)

@[clock_model] theorem unpackE (d x k : E) (s : Fin 1 → M) :
    eval (Wide.openCode d x k) s = unpack (eval d s) (eval x s) (eval k s) := by
  unfold Wide.openCode unpack
  simp only [clock_model,pra_eval] <;> rfl

def loop (d x k u : M) :=
  cond (F u) (out x k)
    (out x (put 3 (protect d (G u)) (put 8 (pairN (P (F u)) (G u)) k)))

@[clock_model] theorem loopE (d x k u : E) (s : Fin 1 → M) :
    eval (Wide.loopCode d x k u) s = loop (eval d s) (eval x s) (eval k s) (eval u s) := by
  unfold Wide.loopCode loop
  simp only [clock_model,pra_eval] <;> rfl

def ask (d k f a : M) :=
  out (protect d (frame 7 (pairN a (lit 1))))
    (put 3 (protect d f) (put 9 (lit 0) k))

@[clock_model] theorem askE (d k f a : E) (s : Fin 1 → M) :
    eval (Wide.askCode d k f a) s = ask (eval d s) (eval k s) (eval f s) (eval a s) := by
  unfold Wide.askCode ask
  simp only [clock_model,pra_eval] <;> rfl

def wire (g d x k w z r a : M) :=
  let u := P w
  let data := pairN z (pairN r x)
  let sendHit (j : M) := hit d (at2 remainder j (S g)) x k z r
  cond a (out (guardBox d (gapAt z) (flip r) x) k)
    (cond w (sendHit (P a))
      (eqv a (lit 1) (out (protect d (frame 5 (pairN u (pairN u data)))) k)
        (eqv a (lit 2) (out (protect d (frame 6 (pairN u data))) k)
          (sendHit (subM a (lit 3))))))

@[clock_model] theorem wireE (g d x k w z r a : E) (s : Fin 1 → M) :
    eval (Wide.Dynamic.wireCode g d x k w z r a) s = wire (eval g s) (eval d s) (eval x s) (eval k s) (eval w s) (eval z s) (eval r s) (eval a s) := by
  unfold Wide.Dynamic.wireCode wire
  simp only [clock_model,pra_eval] <;> rfl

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

@[clock_model] theorem dispatchE (g d x k op a : E) (s : Fin 1 → M) :
    eval (Wide.Dynamic.dispatch g d x k op a) s = dispatch (eval g s) (eval d s) (eval x s) (eval k s) (eval op s) (eval a s) := by
  unfold Wide.Dynamic.dispatch dispatch
  simp only [clock_model,pra_eval] <;> rfl

theorem litInjective (a b : Nat) (h : (lit a : M) = lit b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b
    · rfl
    · exact False.elim (Equations.nz _ h.symm)
  | succ a ih =>
    cases b
    · exact False.elim (Equations.nz _ h)
    · exact congrArg Nat.succ (ih _ (Equations.inj _ _ h))

theorem eqvLit (a b : Nat) (x y : M) :
    eqv (lit a) (lit b) x y = if a = b then x else y := by
  split
  · exact eqvHit _ _ (by subst_vars; rfl)
  · rename_i h; exact eqvMiss _ _ (fun e => h (litInjective _ _ e))

theorem condLit (a : Nat) (x y : M) :
    cond (lit a) x y = if a = 0 then x else y := by
  cases a
  · exact condZ _ _
  · exact condS _ _ _

theorem ltLit {a b : Nat} (h : a < b) : (lit a : M) <ₚ lit b := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst b; exact leR (S (lit a))
    | inr e => exact leTrans (ih e) (leStep _)

theorem litAdd (m n : Nat) : (lit (m+n) : M) = lit m ⊕ₚ lit n := by
  induction n with
  | zero => rw [Nat.add_zero,lit,addZ]
  | succ n ih => rw [Nat.add_succ,lit,ih,lit,addS]

theorem litTri (m : Nat) : (lit (Batch.tri m) : M) = tri (lit m) := by
  induction m with
  | zero => rw [Batch.tri,lit,triZ]
  | succ m ih => rw [Batch.tri,lit,litAdd,ih,lit,triS]

theorem litPair (m n : Nat) : (lit (Batch.encode m n) : M) = pairN (lit m) (lit n) := by
  rw [Batch.encode,litAdd,litTri,litAdd]; rfl


def dot : M := lit (Graded.Code.box .dot)
theorem frameLit (t x a : Nat) :
    (lit (Graded.Code.frame t x a) : M) = frame t (lit x) (lit a) := by
  rw [Graded.Code.frame,litPair,litPair];rfl

theorem dotEq : (dot : M) = frame 0 Z (consN Z (pairN Z (frame 1 Z))) := by
  rw [dot,Graded.Code.box,frameLit,Graded.Code.summary,lit,lit,litPair,litPair,frameLit];rfl

theorem shiftLit (n : Nat) :
    (lit (Graded.Code.link (.shift n)) : M) = shift (lit n) := by
  rw [Graded.Code.link,litPair,litPair];rfl

theorem protectEq (d x : M) : protect d x = guardBox d (shift Z) Z x := by
  rw [protect,shiftLit];rfl

theorem initialEq : (lit Graded.Code.initial : M) = pairN dot (put 0 Z Z) := by
  rw [Graded.Code.initial,Graded.start,Graded.Code.state,litPair]
  rw [Graded.Code.stackCons,lit,Graded.Code.instr,litPair,litPair];rfl

theorem skipEq (a u v : M) :
    at1 skip (pairN (consN a u) (consN a v)) = pairN u v := by
  unfold at1 skip
  rw [chooseE,oneE,Equations.proj]
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,consN]
  rw [eqIfSame]
  · simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,tail]
  · simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,head]

theorem skipStop (a u : M) :
    at1 skip (pairN (consN a u) Z) = pairN (consN a u) Z := by
  unfold at1 skip
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,consN]

theorem finalStop (a u : M) :
    at1 finalTest (pairN (consN a u) Z) = O := by
  unfold at1 finalTest O
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,consN]

theorem skipSuccess {v w a u i : M}
    (h : run skip i (pairN v w) = pairN (consN a u) Z) (fuel : i ≤ₚ v) :
    at2 compareWords v w = O := by
  unfold at2 compareWords
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  change at1 finalTest (run skip v (pairN v w)) = O
  rw [pad h (skipStop _ _) fuel,finalStop]

theorem live (w s : M) : at1 liveTest (pairN w (S s)) = O := by
  unfold at1 liveTest O
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval]

theorem advanceLive (f : PR 2) (a w s : M) :
    at1 (advance f) (pairN (consN a w) (S s)) =
    pairN w (at2 f s a) := by
  unfold at1 advance
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,consN,head,tail]

theorem advanceStop (f : PR 2) (s : M) :
    at1 (advance f) (pairN Z s) = pairN Z s := by
  unfold at1 advance
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval]

def reverseStep : PR 1 := revStep (.proj 0)

theorem reverseOne (a w t : M) :
    at1 reverseStep (pairN (consN a w) t) = pairN w (consN a t) := by
  unfold at1 reverseStep revStep consN
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,head,tail]
  unfold at1; rw [Equations.proj]; rfl

def roll (n w : M) := run reverseStep n (pairN w Z)

theorem reverseMany (n w : M) :
    at2 (revMap (.proj 0)) n w = G (roll n w) := by
  unfold at2 revMap roll reverseStep
  simp only [Aperture.PRA.push, Fin.cases_zero,pra_eval]; rfl

theorem runFirst (u : PR 1) (n s : M) : run u (S n) s = run u n (at1 u s) := by
  have p := runPlus u (S Z) n s
  rw [addSucc,addZero,runS u Z,runZ] at p; exact p

theorem skipPair (v w : M) :
    at1 skip (pairN v w) = pairN v w ∨ F (at1 skip (pairN v w)) <ₚ v := by
  rcases splitWord v with rfl|⟨a,u,rfl⟩
  · left; unfold at1 skip; simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval]
  rcases splitWord w with rfl|⟨b,t,rfl⟩
  · exact .inl (skipStop _ _)
  by_cases e : a = b
  · subst b
    right; rw [skipEq,fstPair]
    exact consGrows a u
  · left
    unfold at1 skip
    simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,clock_model,eqvMiss _ _ e,consN,head]

theorem skipProgress (s : M) :
    at1 skip s = s ∨ F (at1 skip s) <ₚ F s := by
  have h := skipPair (F s) (G s)
  rw [decodePair] at h
  exact h

theorem enough (v w : M) :
    at1 skip (run skip v (pairN v w)) = run skip v (pairN v w) := by
  let f := fun i => run skip i (pairN v w)
  have t : ∀ i, at1 skip (f i) = f i ∨ i ⊕ₚ F (f i) ≤ₚ v := by
    refine Model.induction (fun i => at1 skip (f i) = f i ∨ i ⊕ₚ F (f i) ≤ₚ v)
      (by unfold f; pra_matrix) ?_ ?_
    · right; rw [addZero]; simp only [f,runZ,fstPair]; exact leR _
    · intro i ih
      have e : f (S i) = at1 skip (f i) := runS ..
      rw [e]
      rcases skipProgress (f i) with st|lt
      · left; rw [st,st]
      · rcases ih with st|b
        · rw [st] at lt; exact False.elim (notLT _ lt)
        · right
          rw [addSucc,← addS]
          exact leTrans (leAddLeft i lt) b
  rcases t v with st|b
  · exact st
  · rcases skipProgress (f v) with st|lt
    · exact st
    · have u := leTrans (leAddLeft v lt) b
      rw [addS] at u
      exact False.elim (notLT _ (leTrans (leSucc (leParts _ _)) u))

theorem words (v w : M) :
    at2 compareWords v w = at1 finalTest (run skip v (pairN v w)) := by
  unfold at2 compareWords
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero];rfl

theorem cancel (g v w : M) :
    at2 compareWords (consN g v) (consN g w) = at2 compareWords v w := by
  rw [words,words,consN,runFirst]
  rw [show at1 skip (pairN (S (pairN g v)) (consN g w)) = pairN v w from skipEq g v w]
  rw [pad (n:=v) (s:=pairN v w) rfl (enough v w) (sndSmall g v)]

theorem zeroNot : (Z:M) ≠ O := Ne.symm (Equations.nz _)

theorem numeric (x y : M) : less x y O Z = O ↔ x <ₚ y := by
  rcases leOrLt y x with h|h
  · rw [large h]
    exact ⟨fun e => False.elim (zeroNot e),fun a => False.elim (notLT _ (leTrans a h))⟩
  rw [small h];exact ⟨fun _ => h,fun _ => rfl⟩

theorem beforeNil (a v : M) : at2 compareWords (consN a v) Z = O :=
  skipSuccess (i:=Z) (runZ _ _) (leZ _)

theorem afterNil (x : M) : at2 compareWords Z x ≠ O := by
  rw [words,runZ]
  unfold at1 finalTest
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  exact zeroNot

variable {a b u v : M}
theorem diff (e : a ≠ b) (u v : M) :
    at2 compareWords (consN a u) (consN b v) = O ↔ a <ₚ b := by
  have t : at1 skip (pairN (consN a u) (consN b v)) =
      pairN (consN a u) (consN b v) := by
    unfold at1 skip
    simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,clock_model,eqvMiss _ _ e,consN,head]
  rw [words,runStable t,← numeric]
  unfold at1 finalTest
  simp only [Aperture.PRA.push,Fin.cases_zero,pra_eval,clock_model,consN,head]
  rfl

theorem lessLetter (h : a <ₚ b) (u v : M) :
    at2 compareWords (consN a u) (consN b v) = O :=
  (diff (ltNe h) u v).mpr h

theorem offOrSame (h : at2 compareWords (consN a u) (consN b v) = O) :
    a <ₚ b ∨ (a = b ∧ at2 compareWords u v = O) := by
  by_cases e : a = b
  · subst b; rw [cancel] at h; exact .inr ⟨rfl,h⟩
  exact .inl ((diff e _ _).mp h)


#print axioms dispatchE
#print axioms cancel
end Aperture.Graded.ArrowFloor.Arithmetic
