import OriginalSeedRecoder.Arithmetic.PRASelectCheck

/-!
Root, every body alternative, and the literal arrow back to Joint.tick.
All heights, widths, replies and values may be nonstandard.
-/
namespace Aperture.PRA.Exec
open Rows

variable {M : Type} [Ops M] [Model M]
variable {d n p q l m u v h w i t a : M}
variable {R : M → M → M → Prop}

def launchPool (d : M) := prepend (protect d (lit (Graded.Code.box .dot))) (lit (Graded.Code.pool []))

def dot : M := lit (Graded.Code.box .dot)

omit [Model M] in
theorem launchPoolExact (d : M) : launchPool d = prepend (protect d dot) Z := by rfl

theorem launchTracks (ok : R (protect d dot) (protect d dot) t) :
    Pool.Tracks R (launchPool d) (launchPool d) (consN t Z) := by
  rw [launchPoolExact];exact (Pool.Tracks.empty R).cons ok

theorem launchBody (g root x k y j b c : M) (height : F root = q) :
    Rule d g root x k y j 0 b c
      (out x (put 1 (pairN root (launchPool d)) (put 9 Z k)))
      (out y (put 1 (pairN q (launchPool d)) (put 9 Z j))) q := by
  subst q;exact launchRule _ _ _ _ _ _ _ _ _

namespace Select

theorem pickRule (s : Select d n p q (Action.pick i)) (h : Pool.Tracks R l m a)
    (hn : F l = n) (hi : At i a t) (g root x k y j : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN q m)
      (out (slot i (G l)) k) (out (slot i (G m)) j) (bodyDigit p l) ∧
    R (slot i (G l)) (slot i (G m)) t := by
  let b := G (G p)
  have v : p = ticket q 0 b := s.pickInfo.1
  have e : i = Exec.pick b l := by rw [Exec.pick,hn]; exact s.pickInfo.2
  have w' : Exec.pick b l <ₚ width a := by rw [← e];exact hi.1
  have z := h.pick d g root x k y j q b w'
  rw [← v,← e,hi.2] at z
  exact z

theorem bindRule (s : Select d n p q (Action.bind u h)) (g root x k y j l m : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN q m)
      (out (protect d (frame 4 (pairN u l))) k)
      (out (protect d (frame 4 (pairN h m))) j) (bodyDigit p l) := by
  obtain ⟨rfl,rfl,_⟩ := s.bindInfo
  have r := buildRule d g root x k y j (ticket (S h) 1 u) l (S h) m
  rw [bindChoice] at r
  have a : ticketBuild d x k (ticket (S h) 1 u) l =
      out (protect d (frame 4 (pairN u l))) k := by
    simp (config := {decide := true}) only
      [ticketBuild,ticket,fstPair,sndPair,eqvLit,condLit,ite_true,ite_false]
  rw [a] at r; exact r

theorem feedRule (s : Select d n p q (Action.feed u h v h)) (g root x k y j l m : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN q m)
      (out x (put 1 (pairN u l) (put 2 (pairN v l) k)))
      (out y (put 1 (pairN h m) (put 2 (pairN h m) j))) (bodyDigit p l) := by
  obtain ⟨rfl,rfl,_⟩ := s.feedInfo
  have r := buildRule d g root x k y j (ticket (S h) 2 (pairN u v)) l (S h) m
  rw [feedChoice] at r
  have a : ticketBuild d x k (ticket (S h) 2 (pairN u v)) l =
      out x (put 1 (pairN u l) (put 2 (pairN v l) k)) := by
    simp (config := {decide := true}) only
      [ticketBuild,ticket,fstPair,sndPair,eqvLit,condLit,ite_true,ite_false]
  rw [a] at r;exact r

theorem sealRule (s : Select d n p q (Action.seal u h w d)) (g root x k y j l m : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN q m)
      (out x (put 1 (pairN u l) (put 5 Z (put 7 (pairN w (pairN Z Z)) k))))
      (out y (put 1 (pairN h m) (put 5 Z (put 7 (pairN d (pairN Z Z)) j))))
      (bodyDigit p l) := by
  obtain ⟨rfl,rfl,_⟩ := s.sealInfo
  have r := buildRule d g root x k y j (ticket (S h) 3 (pairN u w)) l (S h) m
  rw [sealChoice] at r
  have a : ticketBuild d x k (ticket (S h) 3 (pairN u w)) l =
      out x (put 1 (pairN u l) (put 5 (lit 0) (put 7 (pairN w (pairN (lit 0) (lit 0))) k))) := by
    simp (config := {decide := true}) only
      [ticketBuild,ticket,fstPair,sndPair,eqvLit,condLit,ite_true,ite_false]
  rw [a] at r;exact r

def reentry (d k : M) := put 5 Z (put 6 (pairN d (pairN (lit (Graded.Code.link (Graded.gap 1))) O)) k)

theorem replayRule (s : Select d n p q (Action.replay u h)) (g root x k y j l m : M) :
    Rule d g root x k y j 1 (pairN p l) (pairN q m)
      (out x (put 1 (pairN u l) (reentry d k)))
      (out y (put 1 (pairN h m) (reentry d j))) (bodyDigit p l) := by
  obtain ⟨rfl,rfl,_⟩ := s.replayInfo
  have r := buildRule d g root x k y j (ticket (S h) 4 u) l (S h) m
  rw [replayChoice] at r
  have a : ticketBuild d x k (ticket (S h) 4 u) l =
      out x (put 1 (pairN u l) (reentry d k)) := by
    simp (config := {decide := true}) only
      [ticketBuild,ticket,fstPair,sndPair,eqvLit,condLit,ite_false];rfl
  rw [a] at r;exact r

end Select

/-- A convenience form of Rule.tick with the successor wrappers removed. -/
theorem Rule.run {d g root x k y j u v x' k' y' j' digit : M} {t : Nat}
    (e : Rule d g root x k y j t u v (out x' k') (out y' j') digit)
    (p : Joint) (i n w r : M) (grade : F n = g) (width : F (at1 p.build n) = d) :
    p.tick i n (before d g root x k y j t u v w r) =
      Joint.packet (pairN (pairN d (pairN g root)) (pairN (pairN x' k') (consN digit w)))
        (pairN y' j') (at3 p.revise i n (before d g root x k y j t u v w r)) := by
  rw [e.tick p i n w r grade width,out,out,predS,predS]

#print axioms launchBody
#print axioms Select.pickRule
#print axioms Select.bindRule
#print axioms Select.feedRule
#print axioms Select.sealRule
#print axioms Select.replayRule
#print axioms Rule.run
end Aperture.PRA.Exec
