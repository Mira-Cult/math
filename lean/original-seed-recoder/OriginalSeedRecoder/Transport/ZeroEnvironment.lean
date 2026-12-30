import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroGate
import OriginalSeedRecoder.Transport.OmegaAge
import OriginalSeedRecoder.Arithmetic.PRASelected

/-! Context mobility, exact age transport and the actual selection gate
on the private ticket and corresponding public height. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

def ageRow : PR 2 := two ageRec.term (.proj 1) .zero
def lift (g : M) := at2 (Pool.mapped ageRow) Z g
def mobileRow : PR 2 := one
  (mobileN Z (slot (F sym) (G sym))) (pair (.proj 0) (.proj 1))
def movableN (g : M) := at2 (Rows.every mobileRow) (width g) g
def Movable (g : M) := movableN g = O
def neatN (g : M) := BoolCode.test (at2 (Pool.mapped shiftRow) Z g) g
def normalN (x : M) := BoolCode.test (machine.shift x Z Z) x

theorem ageRowE (x : M) : at2 ageRow Z x = ageShift Z x := by
  unfold at2 ageRow;rw [twoE,Equations.zero,Equations.proj];rfl

theorem liftLength (g : M) : width (lift g) = width g := Pool.mappedWidth ..
theorem liftCons (t g : M) : lift (consN t g) = consN (ageShift Z t) (lift g) := by
  unfold lift;rw [mapCons,ageRowE]
theorem liftNil : lift (Z:M) = Z := mapNil ..
theorem slotLift {g j : M} (h : j <ₚ width g) : slot j (lift g) = ageShift Z (slot j g) := by
  rw [lift,Pool.mappedSlot _ _ h,ageRowE]
theorem inLift {j g x : M} (h : At j g x) : At j (lift g) (ageShift Z x) := by
  have e := mapAt ageRow Z h
  rw [ageRowE] at e;exact e

theorem mobileRowE (j g : M) : at2 mobileRow j g = mobileN Z (slot j g) := by
  unfold at2 mobileRow;rw [oneE,pairE,Equations.proj,Equations.proj]
  change at1 (mobileN Z (slot (F sym) (G sym))) (pairN j g) = _
  simp only [sym,omega_quote,fstPair,sndPair]

theorem movableIff {g : M} : Movable g ↔ ∀ i, i <ₚ width g → mobile Z (slot i g) := by
  simp only [Movable,movableN,everyIff,mobileRowE,mobile]

theorem Movable.slotsOf {g : M} (m : Movable g) (i a : M) : Movable (slots g i a) := by
  apply movableIff.mpr;intro j h;rw [slotsLength] at h
  rw [slotPlug h];exact mobilePlug (movableIff.mp m _ h) i a

theorem Movable.weakOf {g : M} (m : Movable g) : Movable (weak g) := by
  apply movableIff.mpr;intro j h;rw [weakLength] at h
  rw [slotWeak h];exact mobileShift (movableIff.mp m _ h) Z O

theorem slotsLift {g : M} (m : Movable g) (i a : M) :
    slots (lift g) i a = lift (slots g i a) := by
  apply sameRows
  · rw [slotsLength,liftLength,liftLength,slotsLength]
  · intro j h;rw [slotsLength] at h
    have e := h;rw [liftLength] at e
    have q : j <ₚ width (slots g i a) := by rw [slotsLength];exact e
    rw [slotPlug h,slotLift e,agePlug (movableIff.mp m j e),slotLift q,slotPlug e]

theorem neatN_iff {g : M} : neatN g = O ↔ Neat g := BoolCode.test_iff
theorem normalN_iff {x : M} : normalN x = O ↔ machine.normal x := BoolCode.test_iff

def selCode : PR 1 :=
  let t := rightP (rightP sym)
  Exec.Select.test (leftP sym) (leftP (rightP sym)) (leftP t)
    (leftP (leftP t)) (rightP t)
def selectedN (d n p ins : M) := at1 selCode (pairN d (pairN n (pairN p ins)))

theorem selectedN_iff {d n p ins : M} :
    selectedN d n p ins = O ↔ Exec.Select d n p (F p) ins := by
  unfold selectedN at1 selCode
  rw [Exec.Select.testIff]
  simp only [sym,pra_eval,push,Fin.cases_zero]

declare_model_quote qZlift for lift [a]

declare_model_quote qZmovable for movableN [a]

declare_model_quote qZneat for neatN [a]

declare_model_quote qZnormal for normalN [a]

declare_model_quote qZselected for selectedN [a, b, c, d]

declare_model_quote qZpick for Exec.Action.pick [a]

declare_model_quote qZbinder for Exec.Action.bind [a, b]

declare_model_quote qZfeed for Exec.Action.feed [a, b, c, d]

declare_model_quote qZseal for Exec.Action.seal [a, b, c, d]

declare_model_quote qZreplay for Exec.Action.replay [a, b]

#print axioms slotsLift
end Aperture.PRA.Finite.Expr
