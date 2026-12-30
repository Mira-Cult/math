import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaTicket
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! All hits of a printed ticket are inside the active colour span.
Leaf tickets may have any public width. Internal tickets consume one
unit and their children must actually carry the predecessor. -/

def wireJudge (w g a b : M) :=
  either (both (test (wt w) Z) (test (wd w) Z))
    (either (both (test (wt w) O) (le (wd w) g))
      (both (no (test (F w) Z))
        (either (both (test (wt w) (lit 2))
          (both (test (F (F (wd w))) (P (F w)))
            (both (test (F (G (wd w))) (P (F w))) (both a b))))
          (both (test (wt w) (lit 3)) (both (test (F (wd w)) (P (F w))) a)))))
def wireJoin (u : M) := wireJudge (F (F u)) (G (F u)) (F (G u)) (G (G u))
def wireFold : TicketFold := ⟨G sym,G sym,wireJoin sym⟩
def wellWireN (g w : M) := wireFold.call w g
def wellWire (g w : M) := wellWireN g w = O

declare_model_quote qwellWireN for wellWireN [g, w] unfolding [wellWireN, TicketFold.call]
theorem wireJoinE (u : M) : at1 (wireJoin sym) u = wireJoin u := by
  simp only [wireJoin,wireJudge,wt,wd,omega_quote]
theorem wireFinish (w g a b : M) :
    wireFold.finish w g a b = wireJudge w g a b := by
  rw [TicketFold.finish,show wireFold.decideN = wireJoin sym from rfl,wireJoinE]
  simp only [wireJoin,fstPair,sndPair]

theorem wireJudgeE (w g a b : M) :
    wireJudge w g a b = O ↔
      (wt w = Z ∧ wd w = Z) ∨ (wt w = O ∧ wd w ≤ₚ g) ∨
      (F w ≠ Z ∧ ((wt w = lit 2 ∧ F (F (wd w)) = P (F w) ∧ F (G (wd w)) = P (F w) ∧
        a = O ∧ b = O) ∨ (wt w = lit 3 ∧ F (wd w) = P (F w) ∧ a = O))) := by
  simp only [wireJudge,either_iff,both_iff,no_iff,Ne,test_iff,le_iff]

theorem wellWireIff (g w : M) : wellWire g w ↔
    (wt w = Z ∧ wd w = Z) ∨ (wt w = O ∧ wd w ≤ₚ g) ∨
    (F w ≠ Z ∧ ((wt w = lit 2 ∧ F (F (wd w)) = P (F w) ∧ F (G (wd w)) = P (F w) ∧
      wellWire g (wl w) ∧ wellWire g (wr w)) ∨
      (wt w = lit 3 ∧ F (wd w) = P (F w) ∧ wellWire g (wl w)))) := by
  rcases wireFold.eitherCase w g with ⟨k,u⟩|⟨_,u⟩
  · simp only [wellWire,wellWireN,u,wireFinish,wireJudgeE,k,ne_eq,not_true_eq_false,false_and]
  · rw [show wireFold.childL = G sym from rfl,show wireFold.childR = G sym from rfl,
      quoteG,qSym,sndPair] at u
    rw [wellWire,wellWireN,u,wireFinish,wireJudgeE];rfl

theorem litSame {a b : Nat} : (lit a : M) = lit b ↔ a = b :=
  ⟨Exec.litInjective _ _,fun u => by rw [u]⟩

theorem wellWireBlank (g b : M) : wellWire g (blankTicket b) := by
  rw [wellWireIff];left;simp only [wt,wd,blankTicket,fstPair,sndPair,and_self]

theorem wellWireHit (g b c : M) : wellWire g (hitTicket b c) ↔ c ≤ₚ g := by
  rw [wellWireIff]
  simp only [wt,wd,hitTicket,fstPair,sndPair]
  change ((lit 1 : M) = lit 0 ∧ _ ∨ True ∧ _ ∨ _ ∧
    ((lit 1:M) = lit 2 ∧ _ ∨ (lit 1:M) = lit 3 ∧ _)) ↔ _
  simp (config := {decide := true}) only [litSame,false_and,true_and,and_false,false_or,or_false]

theorem wellWireArr (g b u v : M) : wellWire g (arrTicket b u v) ↔
    b ≠ Z ∧ F u = P b ∧ F v = P b ∧ wellWire g u ∧ wellWire g v := by
  rw [wellWireIff]
  simp only [wt,wd,arrTicket,fstPair,sndPair]
  change ((lit 2 : M) = lit 0 ∧ _ ∨ (lit 2:M) = lit 1 ∧ _ ∨ _ ∧
    (True ∧ _ ∨ (lit 2:M) = lit 3 ∧ _)) ↔ _
  simp (config := {decide := true}) only [litSame,false_and,true_and,false_or,or_false]
  constructor
  · rintro ⟨k,l,r,i,j⟩
    rw [show wl (pairN b (pairN (lit 2) (pairN u v))) = u from wlArr v l] at i
    rw [show wr (pairN b (pairN (lit 2) (pairN u v))) = v from wrArr u r] at j
    exact ⟨k,l,r,i,j⟩
  · rintro ⟨k,l,r,i,j⟩
    exact ⟨k,l,r,(wlArr v l).symm ▸ i,(wrArr u r).symm ▸ j⟩

theorem wellWireBox (g b u : M) : wellWire g (boxTicket b u) ↔
    b ≠ Z ∧ F u = P b ∧ wellWire g u := by
  rw [wellWireIff]
  simp only [wt,wd,boxTicket,fstPair,sndPair]
  change ((lit 3 : M) = lit 0 ∧ _ ∨ (lit 3:M) = lit 1 ∧ _ ∨ _ ∧
    ((lit 3:M) = lit 2 ∧ _ ∨ True ∧ _)) ↔ _
  simp (config := {decide := true}) only [litSame,false_and,true_and,false_or]
  constructor
  · rintro ⟨k,l,i⟩
    rw [show wl (pairN b (pairN (lit 3) u)) = u from wlBox l] at i
    exact ⟨k,l,i⟩
  · rintro ⟨k,l,i⟩
    exact ⟨k,l,(wlBox l).symm ▸ i⟩

theorem wellWire_childL {g b p q : M} (h : wellWire g (arrTicket b p q)) :
    wellWire g p := ((wellWireArr ..).mp h).2.2.2.1
theorem wellWire_childR {g b p q : M} (h : wellWire g (arrTicket b p q)) :
    wellWire g q := ((wellWireArr ..).mp h).2.2.2.2
theorem wellWire_under {g b p : M} (h : wellWire g (boxTicket b p)) :
    wellWire g p := ((wellWireBox ..).mp h).2.2
theorem wellWire_hit {g b c : M} (h : wellWire g (hitTicket b c)) :
    c ≤ₚ g := (wellWireHit ..).mp h

#print axioms wellWireHit
#print axioms wellWireArr
#print axioms wellWireBox
end Aperture.PRA.Finite.Expr
