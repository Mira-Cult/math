import GradedClockArithmetic.ClosedOpening.ModelStep

/-! Literal Build actions on arbitrary model pool words, including the
original refusal. The finite external decision selects only metadata;
captured model values are never replaced by standard numerals. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def moveAction (d : Nat) (x k l : M) : Option Move → M
  | none => halt
  | some (.pick i) => read l (lit i) k
  | some (.bind q) => out (protect (lit d) (frame 4 (pairN (lit (planEncode q)) l))) k
  | some (.feed p q) => out x (put 1 (pairN (lit (planEncode p)) l)
      (put 2 (pairN (lit (planEncode q)) l) k))
  | some (.seal p w) => out x (put 1 (pairN (lit (planEncode p)) l)
      (put 5 Z (put 7 (pairN (lit (stencilEncode w)) (pairN Z Z)) k)))
  | some (.replay p) => out x (put 1 (pairN (lit (planEncode p)) l)
      (put 5 Z (put 6 (pairN (lit d) (pairN (lit (Graded.Code.link (gap 1))) O)) k)))

theorem buildActionExact (d : Nat) (x k l : M) (m : Option Move) :
    buildAction d x k l (lit (buildAnswer m)) = moveAction d x k l m := by
  cases m with
  | none => rw [buildAnswer,buildAction,show (lit 0:M)=Z from rfl,condZ]; rfl
  | some m =>
    cases m <;> simp only [buildAction,buildAnswer,moveCode,moveAction,
      show ∀ n : Nat, (lit (n+1):M) = S (lit n) from fun _ => rfl,
      head,tail,predS,litPair,fstPair,sndPair,condS,show (lit 0:M)=Z from rfl,condZ]
    case bind => rw [eqvHit _ _ rfl]
    case feed =>
      rw [eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ e)),eqvHit _ _ rfl]
    case «seal» =>
      rw [eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ e)),
        eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ (Equations.inj _ _ e))),
        eqvHit _ _ rfl]
    case replay =>
      rw [eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ e)),
        eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ (Equations.inj _ _ e))),
        eqvMiss _ _ (fun e => Equations.nz _ (Equations.inj _ _ (Equations.inj _ _ (Equations.inj _ _ e))))]

theorem buildActual (n d : Nat) (x k l a : M) (q : Plan) (len : Nat) (hl : F l = lit len) :
    ∃ r < period d, at2 remainder a (lit (period d)) = lit r ∧
      at2 (boardNextPR n d) (pairN x (put 1 (pairN (lit (planEncode q)) l) k)) a =
        moveAction d x k l (q.build n d len r) := by
  obtain ⟨r,hr,rem,e⟩ := buildResidue n d x k l a q len hl
  exact ⟨r,hr,rem,e.trans (buildActionExact _ _ _ _ _)⟩

#print axioms buildActionExact
#print axioms buildActual
end Aperture.Graded.Port.Numerical.Physical
