import OriginalSeedRecoder.Arithmetic.PRAStart

/-!
Paired continuation rewriting. Neither side assumes that closing a ticket
computes a value. Each equality inspects one head and leaves both tails
untouched. A guard must have positive residual height; the two zero-height
blocking cases are recorded separately.
-/

namespace Aperture.PRA.Exec
variable {M : Type} [Ops M] [Model M]

def arrowBox (u v z r f : M) :=
  frame 5 (pairN u (pairN v (pairN z (pairN r f))))
def pairBox (u z r f : M) :=
  frame 6 (pairN u (pairN z (pairN r f)))

theorem closeCall (d x k p l : M) :
    call d x k (frame 4 (pairN p l)) =
      out x (put 1 (pairN p (prepend x l)) k) := by
  simp (config := { decide := true }) only [call,callClosure,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem arrowPass (d x k u v z r f : M) :
    call d x k (arrowBox u v z r f) =
      out x (put 7 (pairN u (pairN z (flip r)))
        (put 3 (protect d f) (put 7 (pairN v (pairN z r)) k))) := by
  simp (config := { decide := true }) only [call,arrowBox,arrowCall,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem guardPass (d x k h m r f : M) :
    call d x k (guardBox (S h) m r f) =
      out (guardBox h m (flip r) x) (put 3 f (put 6 (pairN h (pairN m r)) k)) := by
  simp (config := { decide := true }) only [call,callGuard,guardBox,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_true,condS,predS]

theorem closeOpen (d k p l : M) :
    opening d (frame 4 (pairN p l)) k =
      out (frame 4 (pairN p l)) (put 1 (pairN p (movePool d l)) k) := by
  simp (config := { decide := true }) only [opening,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_false,ite_true]

theorem pairOpen (d k u z r f : M) :
    opening d (pairBox u z r f) k =
      out (protect d f) (put 4 Z (put 7 (pairN u (pairN (S z) r)) k)) := by
  simp (config := { decide := true }) only [opening,pairBox,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_false,ite_true]
  rfl

theorem guardOpen (d k h m r f : M) :
    opening d (guardBox (S h) m r f) k =
      out f (put 4 Z (put 6 (pairN h (pairN (liftAt Z m) r)) k)) := by
  simp (config := { decide := true }) only [opening,guardBox,tag,args,frame,
    fstPair,sndPair,eqvLit,ite_true,condS,predS]
  rfl

theorem guardSpent (d x k m r f : M) :
    call d x k (guardBox Z m r f) = halt ∧ opening d (guardBox Z m r f) k = halt := by
  constructor <;> simp (config := { decide := true }) only
    [call,callGuard,opening,guardBox,tag,args,frame,fstPair,sndPair,eqvLit,ite_true,condZ]

theorem applyClosure (d g root x k y j p l q m : M) :
    Rule d g root x k y j 3 (frame 4 (pairN p l)) (frame 4 (pairN q m))
      (out x (put 1 (pairN p (prepend x l)) k))
      (out y (put 1 (pairN q (prepend y m)) j)) Z := by
  rw [← closeCall d,← closeCall d]
  exact callRule ..

theorem applyArrow (d g root x k y j u v f u' v' f' z r : M) :
    Rule d g root x k y j 3 (arrowBox u v z r f) (arrowBox u' v' z r f')
      (out x (put 7 (pairN u (pairN z (flip r)))
        (put 3 (protect d f) (put 7 (pairN v (pairN z r)) k))))
      (out y (put 7 (pairN u' (pairN z (flip r)))
        (put 3 (protect d f') (put 7 (pairN v' (pairN z r)) j)))) Z := by
  rw [← arrowPass d,← arrowPass d]
  exact callRule ..

theorem applyGuard (d g root x k y j h m r f f' : M) :
    Rule d g root x k y j 3 (guardBox (S h) m r f) (guardBox (S h) m r f')
      (out (guardBox h m (flip r) x) (put 3 f (put 6 (pairN h (pairN m r)) k)))
      (out (guardBox h m (flip r) y) (put 3 f' (put 6 (pairN h (pairN m r)) j))) Z := by
  rw [← guardPass d,← guardPass d]
  exact callRule ..

theorem openClosure (d g root k j p l q m : M) :
    Rule d g root (frame 4 (pairN p l)) k (frame 4 (pairN q m)) j 4 Z Z
      (out (frame 4 (pairN p l)) (put 1 (pairN p (movePool d l)) k))
      (out (frame 4 (pairN q m)) (put 1 (pairN q (movePool d m)) j)) Z := by
  rw [← closeOpen,← closeOpen]
  exact openingRule ..

theorem openPair (d g root k j u f u' f' z r : M) :
    Rule d g root (pairBox u z r f) k (pairBox u' z r f') j 4 Z Z
      (out (protect d f) (put 4 Z (put 7 (pairN u (pairN (S z) r)) k)))
      (out (protect d f') (put 4 Z (put 7 (pairN u' (pairN (S z) r)) j))) Z := by
  rw [← pairOpen,← pairOpen]
  exact openingRule ..

theorem openGuard (d g root k j h m r f f' : M) :
    Rule d g root (guardBox (S h) m r f) k (guardBox (S h) m r f') j 4 Z Z
      (out f (put 4 Z (put 6 (pairN h (pairN (liftAt Z m) r)) k)))
      (out f' (put 4 Z (put 6 (pairN h (pairN (liftAt Z m) r)) j))) Z := by
  rw [← guardOpen d,← guardOpen d]
  exact openingRule ..

theorem continueSecond (d g root x k y j p l q m : M) :
    Rule d g root x k y j 2 (pairN p l) (pairN q m)
      (out x (put 1 (pairN p l) (put 3 (protect d x) k)))
      (out y (put 1 (pairN q m) (put 3 (protect d y) j))) Z := secondRule ..

theorem continueUnseal (d g root x k y j : M) :
    Rule d g root x k y j 5 Z Z
      (out (protect d x) (put 4 Z k)) (out (protect d y) (put 4 Z j)) Z := unpackRule ..

theorem continueMove (d g root x k y j h m r : M) :
    Rule d g root x k y j 6 (pairN h (pairN m r)) (pairN h (pairN m r))
      (out (guardBox h m r x) k) (out (guardBox h m r y) j) Z := by
  have h' := transportRule d g root x k y j (pairN h (pairN m r)) (pairN h (pairN m r))
  simp only [transport,fstPair,sndPair] at h'
  exact h'

#print axioms applyClosure
#print axioms applyArrow
#print axioms applyGuard
#print axioms openClosure
#print axioms openPair
#print axioms openGuard
end Aperture.PRA.Exec
