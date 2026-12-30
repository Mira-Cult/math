import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewLogical
import OriginalSeedRecoder.Transport.ReviewQuant
import OriginalSeedRecoder.Transport.ReviewSchemas

/-! A successful parent has successful children in exactly the contexts
    passed by the stock rules. The guard for a leaf is intentionally absent. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def childCtx (t : Nat) (c d : M) := if t = 21 ∨ t = 23 then pushM c (F d) else c
def Good (c p : M) := recognized p ∧ infer c p ≠ Z

theorem childEnv (t : Nat) (c d p q : M) :
    at1 (Q.machine.first t) (taskN (lit t) d p q c) = childCtx t c d := by
  by_cases a : t = 21
  · subst t;simp only [Q.machine,Q.before,childCtx,at1,pra_eval,taskN,nodeN];rfl
  by_cases b : t = 23
  · subst t;simp only [Q.machine,Q.before,childCtx,at1,pra_eval,taskN,nodeN];rfl
  simp [Q.machine,Q.before,childCtx,a,b,at1,pra_eval,taskN]

theorem childWidth (t : Nat) (c d : M) : F (childCtx t c d) = F c := by
  unfold childCtx;split
  · rw [pushM,fstPair]
  · rfl

theorem fstNonzero {t : Nat} (a : 3 ≤ t ∧ t < 24) {c d p q u : M}
    (h : infer c (nodeN (lit t) d p q) = S u) :
    infer (childCtx t c d) p ≠ Z := by
  have e : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((rule3 c d p q u).mp h).2.1
  · exact ((rule4 c d p q u).mp h).2.1
  · exact ((rule5 c d p q u).mp h).1
  · exact ((rule6 c d p q u).mp h).1
  · exact ((rule7 c d p q u).mp h).1
  · exact ((rule8 c d p q u).mp h).1
  · exact ((rule9 c d p q u).mp h).2.1
  · exact ((rule10 c d p q u).mp h).1
  · exact ((rule11 c d p q u).mp h).1
  · exact ((rule12 c d p q u).mp h).1
  · exact ((rule13 c d p q u).mp h).1
  · exact ((rule14 c d p q u).mp h).2.1
  · exact ((rule15 c d p q u).mp h).2.1
  · exact ((rule16 c d p q u).mp h).1
  · exact ((rule17 c d p q u).mp h).1
  · exact ((rule18 c d p q u).mp h).2.1
  · exact ((rule19 c d p q u).mp h).2.1
  · exact ((rule20 c d p q u).mp h).2.1
  · change infer (pushM c (F d)) p ≠ Z
    rw [((rule21 c d p q u).mp h).2.1];exact Equations.nz _
  · exact ((rule22 c d p q u).mp h).2.1
  · change infer (pushM c (F d)) p ≠ Z
    rw [((rule23 c d p q u).mp h).2.1];exact Equations.nz _

theorem sndNonzero {t : Nat} (a : Walk.Binary t) {c d p q u : M}
    (h : infer c (nodeN (lit t) d p q) = S u) : infer c q ≠ Z := by
  rcases a with rfl|rfl|rfl|rfl
  · exact ((rule9 c d p q u).mp h).2.2.1
  · exact ((rule12 c d p q u).mp h).2.1
  · exact ((rule16 c d p q u).mp h).2.1
  · exact ((rule17 c d p q u).mp h).2.1

theorem leftGood {t : Nat} (a : 3 ≤ t ∧ t < 24) {c d p q : M}
    (h : Good c (nodeN (lit t) d p q)) : Good (childCtx t c d) p := by
  have k := ((shape (t:=t) (by omega) (by omega) d p q).mp h.1).2.1
  rw [ite_eq_left a] at k
  exact ⟨k,fstNonzero a (pos h.2).symm⟩

theorem rightGood {t : Nat} (a : Walk.Binary t) {c d p q : M}
    (h : Good c (nodeN (lit t) d p q)) : Good c q := by
  have b : 1 ≤ t ∧ t ≤ 29 := by unfold Walk.Binary at a;omega
  have k := ((shape b.1 b.2 d p q).mp h.1).2.2
  rw [ite_eq_left a] at k
  exact ⟨k,sndNonzero a (pos h.2).symm⟩

theorem rootGood {x : M} (h : at1 Q.uniform x = O) :
    Good (initEnv (S (S (F x)))) (G x) := by
  obtain ⟨a,b⟩ := (uniform x).mp h
  exact ⟨a,by rw [b];exact Equations.nz _⟩

#print axioms rootGood
#print axioms leftGood
#print axioms rightGood
end Aperture.PRA.Finite.Checker
