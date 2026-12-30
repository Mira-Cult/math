import OriginalSeedRecoder.Arithmetic.PRAReturn

/-!
Numerical product of the private driver, public recognizer and annotation
updater. No semantic equality of projections is assumed. A local invariant
has to preserve a nonempty public stack on the literal product transition.
-/
namespace Aperture.PRA
open Bridge Code Graded.PrimitiveDescent.Encoded Graded

structure Joint where
  check : PR 1
  build : PR 1
  rows : PR 1
  revise : PR 3
  valid : PR 3

namespace Joint
variable (p : Joint)
variable {M : Type} [Ops M] [Model M]

def driver (c : M) := F (F c)
def view (c : M) := G (F c)
def packet (z q r : M) := pairN (pairN z q) r
def emitAt (z : M) := head (G (G (at1 next z)))
def forward (g d q a : M) := P (at1 Wide.Dynamic.machine (pairN (pairN (pairN g d) q) a))

def start (x : M) := packet (at1 init (at1 p.build x)) (lit Graded.Code.initial) (at1 p.rows x)
def tick (i x c : M) := packet (at1 next (driver c))
  (forward (F x) (F (at1 p.build x)) (view c) (emitAt (driver c))) (at3 p.revise i x c)

/-- The synchronization guard is added automatically, not supplied by
    the annotation checker. It is preserved by the literal private tick. -/
def driverAt : PR 3 :=
  two (iterate next) (.proj 0) (one init (one p.build (.proj 1)))

def synced : PR 3 := eqIf (one first (one first (.proj 2))) p.driverAt p.valid .zero

def initial : PR 1 :=
  pair (pair (one init p.build) (constant Graded.Code.initial)) p.rows

def visible : PR 3 := one second (one first (.proj 2))

def update : PR 3 :=
  let z := one first (one first (.proj 2 : PR 3))
  let z' := one next z
  let a := hd (one second (one second z'))
  let hdv := pair (one first (.proj 1)) (one first (one p.build (.proj 1)))
  let q' := one pred (one Wide.Dynamic.machine (pair (pair hdv visible) a))
  pair (pair z' q') p.revise

def system : System :=
  { check := p.check, build := p.build, initial := p.initial, valid := p.synced,
    update := p.update, view := visible }

theorem startAt (x : M) : at1 p.initial x = p.start x := by
  unfold at1 initial start packet
  simp only [pra_eval]; rfl

theorem visibleAt (i x c : M) : at3 visible i x c = view c := by
  unfold at3 visible view
  simp only [pra_eval]

theorem tickAt (i x c : M) : at3 p.update i x c = p.tick i x c := by
  unfold at3 update tick packet visible
  simp only [pra_eval]
  rfl

theorem driverAtEq (i x c : M) :
    at3 p.driverAt i x c = cursor (at1 p.build x) i := by
  unfold at3 driverAt cursor
  simp only [pra_eval]

theorem syncedAt (i x c : M) : at3 p.synced i x c = O ↔
    driver c = cursor (at1 p.build x) i ∧ at3 p.valid i x c = O := by
  by_cases h : driver c = cursor (at1 p.build x) i
  · rw [and_iff_right h]
    unfold at3 synced
    rw [eqIfSame]
    change _ = at3 p.driverAt i x c
    rw [driverAtEq,oneE,oneE,Equations.proj]; exact h
  · rw [iff_false_intro h,false_and]
    unfold at3 synced
    rw [eqIfDiff,Equations.zero]
    · exact iff_false_intro (fun e => Equations.nz _ e.symm)
    · change _ ≠ at3 p.driverAt i x c
      rw [driverAtEq,oneE,oneE,Equations.proj]; exact h

structure Local (x : M) : Prop where
  grade : at1 p.check x = O → F (G (at1 p.build x)) = F x
  start : at1 p.check x = O → at3 p.valid Z x (p.start x) = O
  step : ∀ i c, at1 p.check x = O → at3 p.valid i x c = O →
    at3 p.valid (S i) x (p.tick i x c) = O
  live : ∀ i c, at1 p.check x = O → at3 p.valid i x c = O → G (view c) ≠ Z

theorem localSystem {x : M} (l : p.Local x) : p.system.Local x where
  grade := l.grade
  start q := by
    change at3 p.synced Z x (at1 p.initial x) = O
    rw [syncedAt,startAt]
    refine ⟨?_,l.start q⟩
    rw [driver,start,packet,fstPair,fstPair,cursor,runZ]
  step i c q h := by
    obtain ⟨s,v⟩ := (p.syncedAt i x c).mp h
    change at3 p.synced (S i) x (at3 p.update i x c) = O
    rw [syncedAt,tickAt]
    refine ⟨?_,l.step i c q v⟩
    rw [tick,driver,packet,fstPair,fstPair,s,cursor,cursor,runS]
  root _ := by
    change at3 visible Z x (at1 p.initial x) = _
    rw [visibleAt,startAt,start,view,packet,fstPair,sndPair]
  move i c q h := by
    obtain ⟨s,v⟩ := (p.syncedAt i x c).mp h
    change at2 Wide.Dynamic.kernel
      (pairN (pairN (F x) (F (at1 p.build x))) (at3 visible i x c))
      (History.event (compose reverseDigits p.build) x i) =
      S (pairN (pairN (F x) (F (at1 p.build x))) (at3 visible (S i) x (at3 p.update i x c)))
    rw [visibleAt,visibleAt,tickAt,Returns.kernel _ (l.live i c q v)]
    rw [History.event,composed,reverseAt,cursor,runS]
    simp only [tick,view,packet,fstPair,sndPair,s]; rfl

theorem descent {x : M} (l : p.Local x) (n : M) : p.system.Descent x n :=
  p.system.descent (p.localSystem l) n

#print axioms localSystem
#print axioms descent
end Joint
end Aperture.PRA
