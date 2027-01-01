import GradedClockArithmetic.ClosedOpening.Root
import GradedClocks.ClosedOpening.Numerical.Ranks
import GradedClockArithmetic.ClosedOpening.ObjectOrder
import GradedClockACAProof.ArrowFloorProgressive

/-!
# Minimum of the accepted Arrow Floor histories

Search terms · ACA₀ | Arrow Floor | restricted minimum | root cone |
Henkin arithmetic models | predicate filtering

A least member of an arbitrary set in the padded order might be in the
invalid part. Restrict the set to the precise acceptance test before
using modelLeast. The syntactic predicate transformation below transports
all arithmetic induction instances to that restriction. The final
application of extractRelation gives a derivation in the source calculus.
-/

set_option autoImplicit false
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open Aperture.Bridge Aperture.PRA Aperture.Code
open Aperture.Graded.ArrowFloor Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

/-- Restrict each free set to a fixed domain test in the language of arithmetic. -/
def filterAtoms (p : PR 1) : {n : Nat} → Relation n → Relation n
  | _, .check q => .check q
  | _, .mem X q => .and (.mem X q) (.check (one p q))
  | _, .imp r t => .imp (filterAtoms p r) (filterAtoms p t)
  | _, .neg r => .neg (filterAtoms p r)
  | _, .all r => .all (filterAtoms p r)

theorem filterAtomsExact (B : Nat → M → Prop) (p : PR 1) {n : Nat} (r : Relation n)
    (xs : Fin n → M) :
    modelHolds B (filterAtoms p r) xs ↔
      modelHolds (fun X x => B X x ∧ at1 p x = O) r xs := by
  induction r with
  | check => rfl
  | mem X q => rw [filterAtoms, modelAnd, modelHolds, modelHolds, oneE]; rfl
  | imp r t ih jh => exact imp_congr (ih xs) (jh xs)
  | neg r ih => exact not_congr (ih xs)
  | all r ih => exact forall_congr' fun a => ih (Fin.cases a xs)

theorem filteredInduction {B : Nat → M → Prop} (I : FullInduction B) (p : PR 1) :
    FullInduction (fun X x => B X x ∧ at1 p x = O) := by
  intro n r xs h k x
  exact (filterAtomsExact B p r _).mp (I (filterAtoms p r) xs
    ((filterAtomsExact B p r _).mpr h)
    (fun j hj => (filterAtomsExact B p r _).mpr (k j ((filterAtomsExact B p r _).mp hj))) x)

private theorem actual {d : Nat} {x : M} (h : at1 (legalCode d) x = O) : valid d x :=
  (validAt _ _).mp (fun e => Equations.nz _ (h.symm.trans e))

theorem modelArrowRoot {B : Nat → M → Prop} (I : FullInduction B) (d X : Nat) :
    modelHolds B (Cone.good X (.check (legalCode d)) (.check compareWords)) Fin.elim0 := by
  simp only [Cone.good, Cone.occupied, Cone.least, Cone.member, modelHolds, modelEx, modelAnd, Equations.proj, Fin.cases_zero]
  intro p
  obtain ⟨x,hx,least⟩ := modelLeast (filteredInduction I (legalCode d)) d X p
  refine ⟨x,hx,?_⟩
  intro y hy edge
  change modelHolds B (.and (.mem X (.proj 0)) (.check (projectPR (legalCode d) Cone.other)))
    (Fin.cases y (Fin.cases x Fin.elim0)) at hy
  change eval (projectPR compareWords Cone.firstTwo) (Fin.cases y (Fin.cases x Fin.elim0)) = O at edge
  simp only [modelAnd, modelHolds, projectPR, Equations.comp, Equations.proj, Fin.cases_zero] at hy edge
  have oneArg : (fun i : Fin 1 => Fin.cases y (Fin.cases x Fin.elim0) (Cone.other i)) =
      Fin.cases (motive:=fun _ => M) y Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  have bothArgs : (fun i : Fin 2 => Fin.cases y (Fin.cases x Fin.elim0) (Cone.firstTwo i)) =
      Fin.cases (motive:=fun _ => M) y (Fin.cases x Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  rw [oneArg] at hy
  rw [bothArgs] at edge
  exact least y ((beforeValid d (actual hy.2) (actual hx.2)).mpr edge) hy

theorem arrowRoot {T : Form → Prop} (d X : Nat) :
    L2Logic.ACA0.Derives T (Cone.rootGood X (.check (legalCode d)) (.check compareWords)) := by
  apply extractRelation (fun Dg => (ZValue Dg).symm) (fun Dg t => (succValue Dg t).symm)
    (Cone.good X (.check (legalCode d)) (.check compareWords))
  intro Dg
  letI := numberOps Dg
  letI := numberModel Dg
  exact modelArrowRoot (fullInduction Dg (ZValue Dg).symm (fun t => (succValue Dg t).symm)) d X
end L2Logic.ACA0.ArithmeticHenkin

namespace Aperture.Graded.Port.Numerical.ObjectOrder
open L2Logic L2Logic.ACA0.ArithmeticHenkin

theorem arrowProgram (d : Nat) : arrowWordPR d = ArrowFloor.legalCode d := rfl

theorem zeroProgram (d : Nat) : orderPR 0 d = ArrowFloor.program d := rfl

/-- The level-zero formula is already the public ACA₀ formula. -/
theorem zeroDerives (d : Nat) : ACA0.Derives (fun _ => False) (sentence 0 d) :=
  arrowFloorWF d

theorem checkedZero (d : Nat) : ∃ c, Pi11CA0.check c (sentence 0 d) = true :=
  certificate_zero d (arrowRoot d 1)

/-- Only the positive-level decorated root remains. -/
theorem fromDecorated {Θ : L2.Form → Prop} (n d : Nat)
    (decorated : 0 < n → ACA0.Derives Θ (root (decoratedPR n d))) :
    ACA0.Derives Θ (sentence n d) :=
  fromRoots n d (arrowRoot d 1) decorated

theorem checkedFromDecorated (n d : Nat)
    (decorated : 0 < n → Pi11CA0.Derives (root (decoratedPR n d))) :
    ∃ c, Pi11CA0.check c (sentence n d) = true :=
  (Pi11CA0.derivesIffCheck _).mp (fromDecorated n d decorated)

/-- The physical goal uses the precise starting box and instruction list.
Both are represented by closed numeral terms. -/
def startGoal (n d : Nat) : L2.Form :=
  (ConeForm.T (boardNextPR n d) 1).compile Root.initial

theorem fromStart {Θ : L2.Form → Prop} (n d : Nat)
    (start : 0 < n → ACA0.Derives Θ (startGoal n d)) :
    ACA0.Derives Θ (sentence n d) :=
  fromDecorated n d (fun hn => Root.fromStart (T:=Θ) (Γ:=[]) (boardNextPR n d) 1 (start hn))

open L2Logic.ACA0 Aperture.Bridge Aperture.Tree
theorem zeroSameOrder (d y x : Nat) :
    (K 0 d).lt y x ↔ (ArrowFloor.historyOrder d).lt y x := by
  rw [← sameOrder, zeroProgram]
  change test (ArrowFloor.program d) y x = 1 ↔ _
  rw [ArrowFloor.decides]
  split <;> simp_all

theorem zeroSameRank (d : Nat) (full : Bool) :
    Same (histories 0 d full []) (ArrowFloor.cap d full) := by
  have transport {R S : Rules Nat Nat} (eq : R = S) (r : Stops R start) (s : Stops S start) :
      branch (fun op => full || Graded.prompt op) start (accessible r) =
        branch (fun op => full || Graded.prompt op) start (accessible s) := by
    subst S
    rfl
  unfold ArrowFloor.cap
  rw [← transport (arrowBoard d) (arrowStops d) (ArrowFloor.stopsFrom (clockStops 0 d))]
  exact bottomSame d full

private theorem noExtraValid (c : Certificate) (E : L2.Form → Bool)
    (h : c.validb (fun _ => false) = true) : c.validb E = true := by
  induction c <;> simp_all [Certificate.validb]

theorem commonCertificate {p : L2.Form} (proof : ACA0.Derives (fun _ => False) p) : ∃ c,
    Certificate.check (fun _ => false) c p = true ∧
    Pi11CA0.check c p = true := by
  obtain ⟨c,h,e⟩ := Certificate.complete (extra:=fun _ => false)
    (fun _ => by simp) proof
  exact ⟨c,by simp [Certificate.check,h,e],by simp [Pi11CA0.check,Certificate.check,noExtraValid c _ h,e]⟩

theorem sameChecker (d : Nat) : ∃ c,
    Certificate.check (fun _ => false) c (sentence 0 d) = true ∧
    Pi11CA0.check c (sentence 0 d) = true :=
  commonCertificate (zeroDerives d)

end Aperture.Graded.Port.Numerical.ObjectOrder
