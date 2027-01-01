import GradedClockACAProof.ModelWireControl
import GradedClockACAProof.ModelGuard

/-! The marked fresh slot at colour zero. The reverse move stores the
actual protected operand under tag zero. The forward move either
blocks or recovers that certified payload. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelWireHit
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.Raw
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelGuard ModelControl ModelWireControl
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

theorem hitForward (C : Physical.BoardClosed n d T) (A : Form) (ok : Supported d A)
    (U V : Nat → Nat) (r s : M) (same : ∀ x,B (U 0) x ↔ Value B T n d V A x s)
    (h : Nat) (x : M) (hx : Value B T n d U (.slot 0) x r) :
    ModelValue.Good T (fun y=>Value B T n d V A y s) (wireOp ⟨h,.hit 0,Nat.zero_le _⟩ Z Z) x := by
  intro k hk
  apply hitT C
  rw [ArrowFloor.Arithmetic.hit,condZ,condZ]
  simp only [receive,protectEq,guardBox,frame,sndPair,summaryId]
  rcases splitWord (G x) with e|⟨c,l,e⟩
  · rw [e,condZ]; exact blocked C
  · rw [e,condNZ (show consN c l ≠ Z from Equations.nz _),headCons,tailCons]
    by_cases hc : c=Z
    · rw [eqvHit _ _ hc]
      by_cases hl : F l=Z
      · rw [eqvHit _ _ hl]
        let v := G l
        have eq : G x=consN Z (pairN Z v) := by
          rw [e,hc]
          have e := decodePair l
          rw [hl] at e
          rw [← e]
        have pv : Value B T n d V A v s := (same v).mp (hx v eq)
        unfold keep
        by_cases endTag : tag v=lit 1
        · rw [eqvHit _ _ endTag]
          exact blocked C
        · rw [eqvMiss _ _ endTag]
          by_cases gateTag : tag v=lit 2
          · rw [eqvHit _ _ gateTag]
            exact blocked C
          · rw [eqvMiss _ _ gateTag,pin,condZ]
            exact paysOut (hk _ (guardValue C A A V V (shift Z) (lit 0) s s (lit d) v
              (identityMatch A ok V s (lit 0)) pv))
      · rw [eqvMiss _ _ hl]; exact blocked C
    · rw [eqvMiss _ _ hc]; exact blocked C

theorem hitBackwardDir (C : Physical.BoardClosed n d T) (A : Form) (ok : Supported d A)
    (U V : Nat → Nat) (r s : M) (same : ∀ x,B (U 0) x ↔ Value B T n d V A x s)
    (h : Nat) (dir : M) (nz : dir ≠ Z) (x : M) (hx : Value B T n d V A x s) :
    ModelValue.Good T (fun y=>Value B T n d U (.slot 0) y r) (wireOp ⟨h,.hit 0,Nat.zero_le _⟩ Z dir) x := by
  intro k hk
  apply hitT C
  rw [ArrowFloor.Arithmetic.hit,condZ,condNZ nz,send,pin,condZ]
  let g := guardBox (lit d) (shift Z) (lit 1) x
  have pg := guardValue C A A V V (shift Z) (lit 1) s s (lit d) x
    (identityMatch A ok V s (lit 1)) hx
  have slot : Value B T n d U (.slot 0) (frame 3 (consN Z (pairN Z g)) (consN Z (pairN Z g))) r := by
    intro y e
    rw [frame,sndPair] at e
    change consN Z (pairN Z g) = consN Z (pairN Z y) at e
    have hy := congrArg (fun q=>G (tail q)) e
    rw [tailCons,tailCons,sndPair,sndPair] at hy
    rw [←hy]
    exact (same g).mpr pg
  exact paysOut (hk _ (protectValue C (.slot 0) trivial U r _ slot))

theorem hitBackward (C : Physical.BoardClosed n d T) (A : Form) (ok : Supported d A)
    (U V : Nat → Nat) (r s : M) (same : ∀ x,B (U 0) x ↔ Value B T n d V A x s)
    (h : Nat) (x : M) (hx : Value B T n d V A x s) :
    ModelValue.Good T (fun y=>Value B T n d U (.slot 0) y r) (wireOp ⟨h,.hit 0,Nat.zero_le _⟩ Z O) x :=
  hitBackwardDir C A ok U V r s same h O Physical.oneNonzero x hx

#print axioms hitForward
#print axioms hitBackward
end Aperture.Graded.Port.Numerical.ModelWireHit
