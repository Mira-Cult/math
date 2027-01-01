import GradedClockACAProof.ModelTypedPool
import GradedClockArithmetic.ClosedOpening.ModelBuildActions

/-! Common actual Build continuation calculations. The proof is
parameterized by the strictly smaller certified subplan claims,
never a whole-machine or halting assumption. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelBuildRules
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelControl ModelGuard ModelTypedPool
open scoped Aperture.PRA.Packed
variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

theorem goalCheck (q : Plan) (v : q.valid n d = true) : q.goal.check n d q.depth := by
  simp only [Plan.valid,Bool.and_eq_true] at v
  exact v.1.1.2

theorem goalSupport (q : Plan) (v : q.valid n d = true) : Supported d q.goal := by
  obtain ⟨fit,lev,height⟩ := Form.checked.mp (goalCheck q v)
  exact supportedCheck d n q.depth q.goal (Form.checked.mpr ⟨fit,lev,by omega⟩)

theorem poolCheck (q : Plan) (v : q.valid n d = true) {e : Entry} (h : e ∈ q.pool) :
    e.check n d q.depth q.base := by
  simp only [Plan.valid,Bool.and_eq_true,List.all_eq_true] at v
  exact v.2 _ h

theorem entrySupport (q : Plan) (v : q.valid n d = true) (a : Form) (h : .val a ∈ q.pool) :
    Supported d a := by
  have e := poolCheck q v h
  simp only [Entry.check,Bool.and_eq_true] at e
  obtain ⟨fit,lev,height⟩ := Form.checked.mp e.1
  exact supportedCheck d n q.depth a (Form.checked.mpr ⟨fit,lev,by omega⟩)

theorem arrRead (base : Bool) (a b : Form) (h : base=true→a.plain∧b.plain) :
    readForm base (.arr a b) = .arr (readForm base a) (readForm base b) := by
  cases base with
  | false => cases a <;> cases b <;> rfl
  | true => rw [plainRead true a (h rfl).1,plainRead true b (h rfl).2]; rfl

theorem arrMask (q : Plan) (v : q.valid n d = true) {a b : Form}
    (eq : q.goal=.arr a b) : q.base=true→a.plain∧b.plain := by
  intro h
  simp only [Plan.valid,Bool.and_eq_true] at v
  have mask := v.1.2
  rw [h,eq] at mask
  simpa [Form.plain,Form.flat] using mask

theorem protectSem (C : Physical.BoardClosed n d T) (base : Bool) (U : Nat → Nat)
    (r : M) (a : Form) (ok : Supported d a) (x : M)
    (h : Sem B T n d base U r a x) :
    Sem B T n d base U r a (protect (lit d) x) :=
  protectValue C _ (readSupported d base a ok) U r x h

def buildOp (q : Plan) (xs : List M) := pairN (lit 1) (pairN (lit (planEncode q)) (Physical.poolModel xs))
def closure (q : Plan) (xs : List M) := frame 4 (pairN (lit (planEncode q)) (Physical.poolModel xs))

def BuildGood (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat) (q : Plan)
    (U : Nat → Nat) (xs : List M) : Prop :=
  ∀ x, ModelValue.Good T (Sem B T n d q.base U (lit q.depth) q.goal) (buildOp q xs) x

theorem closureCall (C : Physical.BoardClosed n d T) (q : Plan) (xs : List M) (x k : M)
    (p : T x (consN (buildOp q (x::xs)) k)) : T x (put 3 (closure q xs) k) := by
  apply C
  intro a
  rw [callStep,call,closure,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true]
  rw [callClosure,fstPair,sndPair,Physical.prependPool]
  exact paysOut p

theorem closureOpen (C : Physical.BoardClosed n d T) (q : Plan) (xs : List M) (k : M)
    (p : T (closure q xs) (consN (buildOp q (xs.map (Physical.shiftedSlot d))) k)) :
    T (closure q xs) (put 4 Z k) := by
  apply C
  intro a
  rw [openingStep,ArrowFloor.Arithmetic.opening,closure,frameTag,frameArgs]
  simp (config:={decide:=true}) only [eqvLit,ite_false,ite_true,fstPair,sndPair]
  rw [Physical.movePoolModel]
  exact paysOut p

theorem secondBuild (C : Physical.BoardClosed n d T) (q : Plan) (xs : List M) (f k : M)
    (p : T f (consN (buildOp q xs) (put 3 (protect (lit d) f) k))) :
    T f (put 2 (pairN (lit (planEncode q)) (Physical.poolModel xs)) k) := by
  apply C
  intro a
  rw [secondStep,ArrowFloor.Arithmetic.second]
  exact paysOut p

theorem unpackOpen (C : Physical.BoardClosed n d T) (x k : M)
    (p : T (protect (lit d) x) (put 4 Z k)) : T x (put 5 Z k) := by
  apply C
  intro a
  rw [unpackStep,unpack]
  exact paysOut p

theorem pickRead (_C : Physical.BoardClosed n d T) (xs : List M) (i : Nat) {x k : M}
    (h : xs[i]?=some x) (p : T x k) :
    pays T (ArrowFloor.Arithmetic.read (Physical.poolModel xs) (lit i) k) := by
  unfold ArrowFloor.Arithmetic.read
  have lt : i < xs.length := List.getElem?_eq_some_iff.mp h |>.1
  rw [Physical.poolLength,small (ltLit lt)]
  have e := Physical.getPool xs i
  rw [h] at e
  rw [e]
  exact paysOut p

theorem arrowClosure (C : Physical.BoardClosed n d T) (q : Plan) (a b : Form) (xs : List M)
    (U : Nat → Nat) (mask : q.base=true→a.plain∧b.plain)
    (run : ∀ x,Sem B T n d q.base U (lit q.depth) a x →
      BuildGood B T n d (q.lambda a b) U (x::xs)) :
    Value B T n d U (readForm q.base (.arr a b)) (closure (q.lambda a b) xs) (lit q.depth) := by
  rw [arrRead _ _ _ mask]
  intro x hx k hk
  change T x (put 3 (closure (q.lambda a b) xs) k)
  apply closureCall C
  exact run x hx x k hk

omit [Aperture.PRA.Model M] in
theorem valueNames (a : Form) (z : Nat) (fit : a.fits z) (U V : Nat → Nat)
    (same : ∀ i<z,U i=V i) (x r : M) :
    Value B T n d U a x r ↔ Value B T n d V a x r := by
  induction a generalizing x r with
  | out | fold _ | closed _ => rfl
  | slot i =>
    have e : i<z := by simpa [Form.fits] using fit
    simp [Value,same i e]
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    rw [Value,Value]
    apply forall_congr'
    intro y
    exact imp_congr (ih fit.1 y r)
      (goodCongr _ _ (fun _ _=>Iff.rfl) (fun w=>jh fit.2 w r))

theorem falseRead (a : Form) : readForm false a = a := by cases a <;> rfl

theorem ordinaryClosure (C : Physical.BoardClosed n d T) (q : Plan) (a : Form) (xs : List M)
    (U : Nat → Nat) (fit : a.fits 1)
    (run : ∀ Y,BuildGood B T n d (q.enter a) (extendNames Y U) (xs.map (Physical.shiftedSlot d))) :
    Value B T n d U (.closed a) (closure (q.enter a) xs) (lit q.depth) := by
  intro Y k hk
  rw [openingCode]
  change T (closure (q.enter a) xs) (put 4 Z k)
  apply closureOpen C
  -- The newly stored body has the fresh payload as its only free slot.
  -- The body may be evaluated with a larger assignment, but due to
  -- its own closedness only the fresh zero can be used.
  exact run Y _ k (by
    intro y hy
    change Value B T n d (extendNames Y U) (readForm false a) y (S (lit q.depth)) at hy
    rw [falseRead] at hy
    exact hk _ ((valueNames a 1 fit (extendNames Y U) (fun _=>Y)
      (fun i hi=>by
        have e : i=0 := by omega
        subst i
        rfl) y (S (lit q.depth))).mp hy))

#print axioms closureCall
#print axioms arrowClosure
end Aperture.Graded.Port.Numerical.ModelBuildRules
