import GradedClocks.Internal.ApertureTierMeter
import GradedClocks.Internal.ApertureTierReader

/-! Regrade the original CBV reader derivation to its actual largest
specialization, not the convenient legacy library ceiling. -/
namespace FiniteTrace.SourceGradeExact
open Aperture.Tier Aperture.Tier.Native

variable {g h : Nat} {Γ : List Ty} {m : Aperture.Pure.S} {a : Ty}

def req {g : Nat} {Γ : List Ty} {m : Aperture.Pure.S} {a : Ty} (d : CBV g Γ m a) : Nat :=
  match d with
  | .var _ | .draw => 0
  | .lam r | .gen _ r => req r
  | .app f x => max (req f) (req x)
  | .spec (j := j) _ _ r => max j (req r)

def regrade {g h : Nat} {Γ : List Ty} {m : Aperture.Pure.S} {a : Ty}
    (d : CBV g Γ m a) (le : req d ≤ h) : CBV h Γ m a :=
  match d with
  | .var p => .var p
  | .draw => .draw
  | .lam r => .lam (regrade r le)
  | .gen v r => .gen v (regrade r le)
  | .app f x => .app (regrade f (Nat.max_le.mp le).1) (regrade x (Nat.max_le.mp le).2)
  | .spec x _ r => .spec x (Nat.max_le.mp le).1 (regrade r (Nat.max_le.mp le).2)

theorem scanBound (d : CBV g Γ m a) (c : Nat) (f : Nat → Nat)
    (hf : ∀ x, max x c ≤ f x) :
    max (req d) c ≤ Meter.scan true d f := by
  induction d generalizing c f with
  | var p =>
    simpa [req,Meter.scan,Meter.localCost] using hf 0
  | draw =>
    simp [req,Meter.scan,Meter.localCost]
    have e := hf (Meter.score true (Native.typedNum (g := g) []))
    omega
  | lam d ih =>
    simp only [req,Meter.scan,Meter.localCost,ite_true,Nat.zero_max]
    change max (req d) c ≤ f (Meter.scan true d id)
    have b := ih 0 id (by simp)
    have e := hf (Meter.scan true d id)
    omega
  | gen v d ih =>
    simp only [req,Meter.scan,Meter.localCost,ite_true,Nat.zero_max]
    change max (req d) c ≤ f (Meter.scan true d id)
    have b := ih 0 id (by simp)
    have e := hf (Meter.scan true d id)
    omega
  | @app Γ m x a b df dx ihf ihx =>
    simp only [req,Meter.scan]
    apply Nat.le_trans ?_ (ihf (max (req dx) c) _ ?_)
    · omega
    · intro x
      have hz := ihx (max x c) (fun y => Meter.appScore true (Native.V b) x y f) (by
        intro y
        simp [Meter.appScore,Meter.localCost]
        have e := hf 0
        omega)
      omega
  | @spec Γ m j a x jg d ih =>
    simp only [req,Meter.scan]
    apply Nat.le_trans ?_ (ih (max j c) _ ?_)
    · omega
    · intro y
      simp [Meter.instScore]
      have e := hf (max j y)
      omega

theorem reqAppFinal {g : Nat} {f x : Aperture.Pure.S} {a b : Ty}
    (df : CBV g [] f (.arr a b)) (dx : CBV g [] x a) :
    req (.app df dx) ≤ Meter.finalScore true (.app df dx) := by
  simp only [req,Meter.finalScore,Meter.scan]
  apply scanBound df (req dx)
  intro i
  have hz := scanBound dx i (fun j => Meter.appScore true (Native.V b) i j (fun _ => 0)) (by
    intro j
    simp [Meter.appScore,Meter.localCost]
    omega)
  omega

def exactRegradeApp {g h : Nat} {f x : Aperture.Pure.S} {a b : Ty}
    (df : CBV g [] f (.arr a b)) (dx : CBV g [] x a)
    (le : Meter.finalScore true (.app df dx) ≤ h) : CBV h [] (.app f x) b :=
  regrade (.app df dx) (Nat.le_trans (reqAppFinal df dx) le)

open Aperture.Pure.Online (Library Test)
open Aperture.Tier.Native.Ask

/-- Actual original reader, regraded at its measured emitted request
bound. This is the exact same term and all original visible replies. -/
def readerExactRegrade {g h : Nat} {e : Test} (L : Library e) (w : Source g)
    (le : Factor.used (lower L w).proof ≤ h) :
    CBV h [] (w.termS L) I := by
  have b : Meter.finalScore true (w.readerTyped L) ≤ h := by
    rw [← Meter.colourEq]
    exact le
  unfold Source.readerTyped at b
  exact exactRegradeApp _ _ b

theorem readerAtMeasuredGrade {g : Nat} {e : Test} (L : Library e) (w : Source g) :
    Nonempty (CBV (Factor.used (lower L w).proof) [] (w.termS L) I) ∧
    Aperture.Pure.Runs (Aperture.Pure.start (w.termS L)) (Aperture.Cache.reader e w.tree []) :=
  ⟨⟨readerExactRegrade L w (Nat.le_refl _)⟩, w.readerRuns L⟩

#print axioms scanBound
#print axioms reqAppFinal
#print axioms exactRegradeApp
#print axioms readerExactRegrade
#print axioms readerAtMeasuredGrade
end FiniteTrace.SourceGradeExact
