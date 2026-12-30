import OriginalSeedRecoder.Transport.ZeroEnvironment

/-! A separate grade check on private body tickets: every reachable
stencil satisfies the supplied PR colour check. The height on the
ticket is the fuel for a two-child traversal, never a semantic rank. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvLit ticket Select)
open BoolCode (both both_iff)
variable {M : Type} [Ops M] [Model M]

def bodyLeft (x : M) :=
  let g := F x
  let t := F (G (G x))
  let a := G (G (G x))
  pairN g (eqv t (lit 2) (F a) (eqv t (lit 3) (F a) a))
def bodyRight (x : M) := pairN (F x) (G (G (G (G x))))
def bodyClose (W : PR 1) (u : M) :=
  let t := F (G (G (F u)))
  let l := F (G u)
  let r := G (G u)
  eqv t (lit 0) O (eqv t (lit 2) (both l r)
    (eqv t (lit 3) (both l (at1 W (bodyRight (F u)))) l))

def bodyWalk (W : PR 1) : Binary := ⟨O,bodyLeft sym,bodyRight sym,bodyClose W sym⟩
def bodyGate (W : PR 1) : PR 1 := (bodyWalk W).valueP (F (G sym)) sym
def BodyOK (W : PR 1) (g p : M) := at1 (bodyGate W) (pairN g p) = O
def WireOK (W : PR 1) (g w : M) := at1 W (pairN g w) = O

theorem bodyRun (W : PR 1) (g p : M) :
    at1 (bodyGate W) (pairN g p) = (bodyWalk W).value (F p) (pairN g p) := by
  unfold bodyGate at1
  rw [Binary.valueE]
  change (bodyWalk W).value (at1 (F (G sym)) (pairN g p)) (at1 sym (pairN g p)) = _
  simp only [sym,omega_quote,sndPair]

theorem bodyNext (W : PR 1) (g h a : M) (n : Nat) :
    at1 (bodyGate W) (pairN g (ticket (S h) n a)) =
      eqv (lit n) (lit 0) O
        (eqv (lit n) (lit 2)
          (both ((bodyWalk W).value h (pairN g (F a))) ((bodyWalk W).value h (pairN g (G a))))
          (eqv (lit n) (lit 3)
            (both ((bodyWalk W).value h (pairN g (F a))) (at1 W (pairN g (G a))))
            ((bodyWalk W).value h (pairN g a)))) := by
  rw [bodyRun,ticket,fstPair,Binary.valueS]
  simp only [Binary.merge,bodyWalk,bodyClose,bodyLeft,bodyRight,sym,omega_quote,fstPair,sndPair]
  simp only [eqvLit]
  split
  · rfl
  split
  · simp
  split
  · simp
  · simp

namespace BodyOK
variable {W : PR 1} {g h q r w i : M}

theorem pick (W : PR 1) (g h i : M) : BodyOK W g (ticket h 0 i) := by
  rcases casesZS h with z|⟨k,z⟩
  · rw [BodyOK,z,bodyRun,ticket,fstPair,Binary.valueZ];simp only [bodyWalk,omega_quote]
  · rw [BodyOK,z,bodyNext];exact Exec.eqvHit _ _ rfl

theorem bind (q0 : F q = h) :
    BodyOK W g (ticket (S h) 1 q) ↔ BodyOK W g q := by
  rw [BodyOK,BodyOK,bodyNext,bodyRun,q0]
  simp (config := {decide := true}) only [eqvLit,ite_false]

theorem feed (q0 : F q = h) (r0 : F r = h) :
    BodyOK W g (ticket (S h) 2 (pairN q r)) ↔ BodyOK W g q ∧ BodyOK W g r := by
  simp (config := {decide := true}) only [BodyOK,bodyNext,eqvLit,ite_false,ite_true,
    fstPair,sndPair,both_iff]
  rw [bodyRun,bodyRun,q0,r0]

theorem «seal» (q0 : F q = h) :
    BodyOK W g (ticket (S h) 3 (pairN q w)) ↔ BodyOK W g q ∧ WireOK W g w := by
  rw [BodyOK,BodyOK,bodyNext,bodyRun,q0]
  simp (config := {decide := true}) only [eqvLit,ite_false,ite_true,fstPair,sndPair,both_iff,WireOK]

theorem replay (q0 : F q = h) :
    BodyOK W g (ticket (S h) 4 q) ↔ BodyOK W g q := by
  rw [BodyOK,BodyOK,bodyNext,bodyRun,q0]
  simp (config := {decide := true}) only [eqvLit,ite_false]


theorem bindChild {d n p b : M} (a : BodyOK W g p)
    (s : Select d n p b (Exec.Action.bind q h)) : BodyOK W g q := by
  rcases s.bindInfo with ⟨rfl,_,j⟩
  exact (bind j).mp a

theorem feedChildren {d n p b : M} (a : BodyOK W g p)
    (s : Select d n p b (Exec.Action.feed q h r h)) : BodyOK W g q ∧ BodyOK W g r := by
  rcases s.feedInfo with ⟨rfl,_,j,k,_⟩
  exact (feed j k).mp a

theorem sealChildren {d n p b : M} (a : BodyOK W g p)
    (s : Select d n p b (Exec.Action.seal q h w d)) : BodyOK W g q ∧ WireOK W g w := by
  rcases s.sealInfo with ⟨rfl,_,j,_,_⟩
  exact («seal» j).mp a

theorem replayChild {d n p b : M} (a : BodyOK W g p)
    (s : Select d n p b (Exec.Action.replay q h)) : BodyOK W g q := by
  rcases s.replayInfo with ⟨rfl,_,j⟩
  exact (replay j).mp a

end BodyOK
#print axioms BodyOK.seal
end Aperture.PRA.Finite.Expr
