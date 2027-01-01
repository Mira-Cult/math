import OrdinalAnalysisAdaptersGroundReaderFunctional436.MajorantCorrectness
import OrdinalAnalysisAdaptersGroundReaderFunctional436.OracleTransport
/-! Executable monotone oracle envelope and branch-independent bound.
The actual program has no reference to the binary branch being varied. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Ground.Small.Op

def envelope : RTerm :=
  .recN (plusR one (app .ask .zero))
    (plusR (.proj 0) (app .ask (app .succ (.proj 1))))

theorem envelopeZero (f : Oracle) : val envelope f 0=1+f 0 := by
  change (plusR one (app .ask .zero) : RPR 0).eval f Fin.elim0=_
  rw [plusREval,evApp]
  rfl

theorem envelopeSucc (f : Oracle) (n : Nat) :
    val envelope f (n+1)=val envelope f n+f (n+1) := by
  change (plusR (.proj 0) (app .ask (app .succ (.proj 1))) : RPR 2).eval f
    (cons (val envelope f n) (cons n Fin.elim0))=_
  rw [plusREval,evApp,evApp]
  rfl

theorem envelopeIncreasing (f : Oracle) : Increasing (val envelope f) := by
  intro a b ab
  induction b with
  | zero=>
    have e : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih=>
    by_cases e : a=b+1
    · subst a; exact Nat.le_refl _
    · rw [envelopeSucc]
      have v:=ih (by omega)
      omega

theorem envelopeDominates (f : Oracle) (n : Nat) :
    f n≤val envelope f n ∧ 1≤val envelope f n := by
  induction n with
  | zero=>rw [envelopeZero]; omega
  | succ n ih=>rw [envelopeSucc]; omega

/-- Slot X is an arbitrary binary membership oracle; all other slots
are the real source oracle. The envelope does not query the slot. -/
def mixedOracle (X : Nat) (f branch : Oracle) : Oracle :=
  fun k=>if (decode k).1=X then branch (decode k).2 else f k

theorem mixedDominated (X : Nat) (f branch : Oracle)
    (binary : ∀ k,branch k≤1) : ∀ k,mixedOracle X f branch k≤val envelope f k := by
  intro k
  unfold mixedOracle
  split
  · exact Nat.le_trans (binary _) (envelopeDominates f k).2
  · exact (envelopeDominates f k).1

def independentBound {n : Nat} (p : RPR n) : RTerm :=
  withOracle envelope (majorize p)

theorem independentBoundExact {n : Nat} (p : RPR n) (f : Oracle) (B : Nat) :
    val (independentBound p) f B=val (majorize p) (val envelope f) B :=
  withOracleExact envelope (majorize p) f _

theorem branchIndependent {n : Nat} (p : RPR n) (X : Nat)
    (f branch : Oracle) (binary : ∀ k,branch k≤1)
    (B : Nat) (xs : Fin n→Nat) (hx : ∀ i,xs i≤B) :
    p.eval (mixedOracle X f branch) xs≤val (independentBound p) f B := by
  rw [independentBoundExact]
  exact majorBound p _ _ (envelopeIncreasing f) (mixedDominated X f branch binary) B xs hx

theorem branchLocality {n : Nat} (p : RPR n) (X : Nat)
    (f branch other : Oracle) (binary : ∀ k,branch k≤1)
    (B : Nat) (xs : Fin n→Nat) (hx : ∀ i,xs i≤B)
    (agree : ∀ k≤val (independentBound p) f B,branch k=other k) :
    p.eval (mixedOracle X f branch) xs=p.eval (mixedOracle X f other) xs := by
  apply majorLocality p (val envelope f) _ _ (envelopeIncreasing f)
    (mixedDominated X f branch binary) B xs hx
  intro k hk
  unfold mixedOracle
  split
  · apply agree
    rw [independentBoundExact]
    have h : (decode k).2≤k := by
      have e := encoded k
      rw [←e]
      rw [decoded]
      unfold encode
      omega
    omega
  · rfl

#print axioms independentBoundExact
#print axioms branchIndependent
#print axioms branchLocality
end Ground.RelativeFrontend
