import PrimitiveDescent.Internal.PRDescentUniform

/-!
A bounded stack evaluator for structural PR traversals, *as an actual
Bridge.PR expression*. Each descent and each return uses one iteration.
A second child can depend on the first result. No bound on growth of a
frame or value, no totality axiom, and no search for a terminating stage.
-/
namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Bridge Aperture.Batch
open Aperture.Code (E one two pair left right hd tl consCode inc pred
  constant chooseZero unary loop loopStep frozen iterate runIterate
  runOne runTwo)
def arg : E := .proj 0

def via (f x : E) := one f x

@[clock_code] theorem oneE (f x : E) (s : Nat) : unary (via f x) s = unary f (unary x s) :=
  runOne _ _ _

@[clock_code] theorem argE (s : Nat) : unary arg s = s := rfl

structure Machine where
  enter : E
  back : E

def yieldV (v : Nat) := encode 0 v
def request (x k : Nat) := encode (x+1) k
def out (v : E) := pair (constant 0) v
def ask (x k : E) := pair (inc x) k

@[clock_code] theorem outSpec (v : E) (s) : unary (out v) s = yieldV (unary v s) := by
  simp only [out,yieldV,clock_code]
@[clock_code] theorem askSpec (x k : E) (s) : unary (ask x k) s = request (unary x s) (unary k s) := by
  simp only [ask,request,clock_code]

variable (W : Machine)

def advance : E :=
  let a := left arg
  let stack := right arg
  chooseZero (left a)
    (chooseZero stack arg (pair (via W.back (pair (hd stack) (right a))) (tl stack)))
    (pair (via W.enter (one pred (left a))) (consCode (right a) stack))

def push (k s : Nat) := encode k s + 1

theorem enterStep (x k s : Nat) :
    unary (advance W) (encode (request x k) s) =
    encode (unary W.enter x) (push k s) := by
  simp only [advance,request,push,clock_code,decoded,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

theorem backStep (y k s : Nat) :
    unary (advance W) (encode (yieldV y) (push k s)) =
    encode (unary W.back (encode k y)) s := by
  simp only [advance,yieldV,push,clock_code,decoded,Nat.succ_ne_zero,
    ite_false,ite_true,Nat.add_sub_cancel]

theorem terminal (y : Nat) :
    unary (advance W) (encode (yieldV y) 0) = encode (yieldV y) 0 := by
  simp only [advance,yieldV,clock_code,decoded,ite_true]

def Valid (a v bound : Nat) :=
  ∃ n ≤ bound, ∀ s, loop (unary (advance W)) n (encode a s) = encode (yieldV v) s

def Eval (i v bound : Nat) := Valid W (unary W.enter i) v bound

variable {W} {i v a y m n b k : Nat}

theorem stop (h : a = yieldV v) : Valid W a v b :=
  ⟨0,Nat.zero_le _,fun _ => by rw [h];rfl⟩

theorem leaf (h : unary W.enter i = yieldV v) : Eval W i v b :=
  stop h

theorem cat (f : Nat → Nat) (r t u : Nat) : loop f (r+t) u = loop f t (loop f r u) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,loop,ih,loop]

theorem call (h : a = request i k) (p : Eval W i y m)
    (q : Valid W (unary W.back (encode k y)) v n) (w : m+n+2 ≤ b) : Valid W a v b := by
  obtain ⟨c,hc,u⟩ := p
  obtain ⟨d,hd,r⟩ := q
  refine ⟨c+(d+1)+1,by omega,?_⟩
  intro s
  rw [h,loopStep,enterStep,cat,u,loopStep,backStep]
  exact r s

theorem single (h : unary W.enter a = request i k) (p : Eval W i y m)
    (q : unary W.back (encode k y) = yieldV v) (w : m+2 ≤ b) : Eval W a v b :=
  call h p (stop (b:=0) q) w

theorem both {j z l} (h : unary W.enter a = request i k) (p : Eval W i y m)
    (q : unary W.back (encode k y) = request j l) (r : Eval W j z n)
    (u : unary W.back (encode l z) = yieldV v) (w : m+n+4 ≤ b) : Eval W a v b :=
  call h p (call (b:=n+2) q r (stop (b:=0) u) (by omega)) (by omega)

def run (M : Machine) (fuel input : E) :=
  right (left (two (iterate (advance M)) fuel (pair (via M.enter input) (constant 0))))

theorem runSpec {fuel input : E} {s : Nat} (p : Eval W i v b)
    (f : unary fuel s = b) (x : unary input s = i) : unary (run W fuel input) s = v := by
  obtain ⟨n,hn,h⟩ := p
  have iter : ∀ t z : E, unary (two (iterate (advance W)) t z) s =
      loop (unary (advance W)) (unary t s) (unary z s) :=
    fun t z => (runTwo _ _ _ _).trans (runIterate _ _ _)
  simp only [run,clock_code,iter,f,x]
  rw [←Nat.add_sub_of_le hn,cat,h,frozen (terminal W v),decoded,yieldV,decoded]

#print axioms both
#print axioms runSpec
end Aperture.Graded.PrimitiveDescent.Walk