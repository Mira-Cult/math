import OriginalSeedRecoder.Arithmetic.PRADigits

/-!
Continuation-independent signatures for the eleven real operation tags.
x, k refer to the private box and continuation; y, j to their public counterparts.
The conclusions identify the updates but deliberately do not infer that the
results remain typed, related by erasure, or even active.
-/
namespace Aperture.PRA.Exec
variable {M : Type} [Ops M] [Model M]

structure Rule (d g root x k y j : M) (t : Nat) (u v a b digit : M) : Prop where
  privateStep : ticketDispatch d root x k (pairN (lit t) u) = a
  output : emit root (pairN (lit t) u) = digit
  publicStep : dispatch g d y j (pairN (lit t) v) digit = b

def before (d g root x k y j : M) (t : Nat) (u v w r : M) :=
  Joint.packet (stream d g root x k (pairN (lit t) u) w) (pairN y (put t v j)) r

theorem Rule.tick {d g root x k y j u v a b digit : M} {t : Nat}
    (e : Rule d g root x k y j t u v a b digit) (p : Joint) (i n w r : M)
    (grade : F n = g) (width : F (at1 p.build n) = d) :
    p.tick i n (before d g root x k y j t u v w r) =
      Joint.packet (pairN (pairN d (pairN g root)) (pairN (P a) (consN digit w))) (P b)
        (at3 p.revise i n (before d g root x k y j t u v w r)) := by
  simp only [Joint.tick,Joint.driver,Joint.view,before,Joint.packet,fstPair,sndPair,
    grade,width,put,driverMove,nextDigit,activeStep,e.output,e.privateStep,e.publicStep]

/-- Close the three literal transition equations of a rule. -/
macro "prove_literal_dispatch_rule" : tactic =>
  `(tactic| constructor <;> simp (config := { decide := true }) only
    [ticketDispatch,emit,dispatch,fstPair,sndPair,eqvLit,ite_true,ite_false])

theorem launchRule (d g root x k y j u v : M) :
    Rule d g root x k y j 0 u v
      (launch d x k root) (launch d y j (F root)) (F root) := by
  prove_literal_dispatch_rule

theorem buildRule (d g root x k y j p l h m : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN h m)
      (ticketBuild d x k p l) (build d y j (bodyDigit p l) h m) (bodyDigit p l) := by
  prove_literal_dispatch_rule

theorem secondRule (d g root x k y j u v : M) :
    Rule d g root x k y j 2 u v
      (second d x k u) (second d y j v) (lit 0) := by
  prove_literal_dispatch_rule

theorem callRule (d g root x k y j u v : M) :
    Rule d g root x k y j 3 u v
      (call d x k u) (call d y j v) (lit 0) := by
  prove_literal_dispatch_rule

theorem openingRule (d g root x k y j u v : M) :
    Rule d g root x k y j 4 u v
      (opening d x k) (opening d y j) (lit 0) := by
  prove_literal_dispatch_rule

theorem unpackRule (d g root x k y j u v : M) :
    Rule d g root x k y j 5 u v
      (unpack d x k) (unpack d y j) (lit 0) := by
  prove_literal_dispatch_rule

theorem transportRule (d g root x k y j u v : M) :
    Rule d g root x k y j 6 u v
      (transport x k u) (transport y j v) (lit 0) := by
  prove_literal_dispatch_rule

theorem wireRule (d g root x k y j w h z r : M) :
    Rule d g root x k y j 7 (pairN w (pairN z r)) (pairN h (pairN z r))
      (ticketWire d x k w z r) (wire g d y j h z r (wireDigit w)) (wireDigit w) := by
  prove_literal_dispatch_rule

theorem loopRule (d g root x k y j u v : M) :
    Rule d g root x k y j 8 u v
      (loop d x k u) (loop d y j v) (lit 0) := by
  prove_literal_dispatch_rule

theorem observeRule (d g root x k y j u v : M) :
    Rule d g root x k y j 9 u v
      (observe d x k) (observe d y j) (lit 0) := by
  prove_literal_dispatch_rule

theorem askRule (d g root x k y j u v : M) :
    Rule d g root x k y j 10 u v
      (ask d k u (lit 0)) (ask d j v (lit 0)) (lit 0) := by
  constructor <;> simp (config := { decide := true }) only
    [ticketDispatch,emit,dispatch,fstPair,sndPair,eqvLit,ite_false]

#print axioms Rule.tick
#print axioms wireRule
end Aperture.PRA.Exec
