import StockModelCutRoles

/-! Ordinary typed calibration of the newly isolated role reifier.
The all-model recursion equations remain a separate theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockCutRolesTyped
open Bridge
open StockIndexedCutTree (Frame)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedFiniteWords (frameWord rowWord roleWord)
open StockIndexedUnifiedPRArithmetic (field fieldRun inspectNode inspectWord)
open StockIndexedUnifiedPRRawRoles (lenPR lenExact repeatPR repeatExact)
open StockLazyShellLocal (edgeRole frameMass)
open StockModelCutRoles (frameMassPR mass_zero mass_cons edgePR edge)

theorem natCons (a b : Nat) : consN a b = Aperture.Batch.encode a b + 1 := by
  let v : Fin 2 → Nat := push a (push b Fin.elim0)
  have m := pairE (.proj 0) (.proj 1) v
  have n := Aperture.Code.runPair (.proj 0) (.proj 1) v
  change eval (Aperture.Code.pair (.proj 0) (.proj 1)) v = pairN a b at m
  change eval (Aperture.Code.pair (.proj 0) (.proj 1)) v = Aperture.Batch.encode a b at n
  exact congrArg Nat.succ (m.symm.trans n)

theorem natPlus (a b : Nat) : a ⊕ₚ b = a+b := by
  induction b with
  | zero => exact addZ _
  | succ b ih =>
    change a ⊕ₚ S b = a+b+1
    rw [addS,ih]
    rfl

theorem nthNative (w i : Nat) : StockWordFields.nth w i = inspectWord w i := by
  let v : Fin 1 → Nat := push w Fin.elim0
  have h := StockWordFields.field_model (.proj 0) i v
  have q := fieldRun (.proj 0) i v
  change eval (field (.proj 0) i) v = StockWordFields.nth w i at h
  change eval (field (.proj 0) i) v = inspectWord w i at q
  exact h.symm.trans q

theorem nativeMass (F : Frame) : at1 frameMassPR (frameWord F) = frameMass F := by
  induction F with
  | nil => exact mass_zero
  | cons q F ih =>
    have e : frameWord (q::F) = consN (rowWord q) (frameWord F) := by
      rw [natCons]; rfl
    rw [e,mass_cons,ih,nthNative,nthNative]
    have p : inspectWord (inspectWord (rowWord q) 1) 2 = vec q.role.localPath := by
      simp [rowWord,roleWord,inspectNode]
    rw [p]
    have ql : at1 lenPR (vec q.role.localPath) = q.role.localPath.length := lenExact _
    rw [ql]
    change S (q.role.localPath.length ⊕ₚ frameMass F) = _
    rw [natPlus]
    rfl

theorem appendOne (p : List Nat) (arm : Nat) :
    StockRawAppend.app (vec p) (consN arm (Z : Nat)) = vec (p++[arm]) := by
  induction p with
  | nil => rw [show vec ([] : List Nat) = (Z : Nat) from rfl,StockRawAppend.app_zero,natCons]; rfl
  | cons a t ih =>
    have e : vec (a::t) = consN a (vec t) := by rw [natCons]; rfl
    rw [e,StockRawAppend.app_cons,ih,natCons]
    rfl

theorem nativeRole (F : Frame) (p : List Nat) (arm : Nat) :
    at3 edgePR (frameWord F) (vec p) arm = roleWord (edgeRole p F arm) := by
  rw [edge,nativeMass,appendOne]
  have q : at2 repeatPR (frameMass F) arm = vec (List.replicate (frameMass F) arm) := repeatExact _ _
  rw [q]
  unfold StockStackScore.withTwo
  rw [natCons,natCons,natCons]
  rfl

#print axioms nativeRole
end Aperture.PRA.StockCutRolesTyped

