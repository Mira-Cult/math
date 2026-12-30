import NativeTyShape
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def task8 (g : Nat) (a b s d δ e ε : X) := packN [lit g,a,b,s,d,δ,e,ε]

theorem field8_0 (g : Nat) (a b s d δ e ε : X) : slot (lit 0) (task8 g a b s d δ e ε) = lit g := by
  unfold task8
  exact packSlot _ 0 (by change 0 < 8; decide)
theorem field8_1 (g : Nat) (a b s d δ e ε : X) : slot (lit 1) (task8 g a b s d δ e ε) = a := by
  unfold task8
  exact packSlot _ 1 (by change 1 < 8; decide)
theorem field8_2 (g : Nat) (a b s d δ e ε : X) : slot (lit 2) (task8 g a b s d δ e ε) = b := by
  unfold task8
  exact packSlot _ 2 (by change 2 < 8; decide)
theorem field8_3 (g : Nat) (a b s d δ e ε : X) : slot (lit 3) (task8 g a b s d δ e ε) = s := by
  unfold task8
  exact packSlot _ 3 (by change 3 < 8; decide)
theorem field8_4 (g : Nat) (a b s d δ e ε : X) : slot (lit 4) (task8 g a b s d δ e ε) = d := by
  unfold task8
  exact packSlot _ 4 (by change 4 < 8; decide)
theorem field8_5 (g : Nat) (a b s d δ e ε : X) : slot (lit 5) (task8 g a b s d δ e ε) = δ := by
  unfold task8
  exact packSlot _ 5 (by change 5 < 8; decide)
theorem field8_6 (g : Nat) (a b s d δ e ε : X) : slot (lit 6) (task8 g a b s d δ e ε) = e := by
  unfold task8
  exact packSlot _ 6 (by change 6 < 8; decide)
theorem field8_7 (g : Nat) (a b s d δ e ε : X) : slot (lit 7) (task8 g a b s d δ e ε) = ε := by
  unfold task8
  exact packSlot _ 7 (by change 7 < 8; decide)

theorem evalShift (w : X) (d δ i : LX) :
    at1 (LX.shift d δ i).compile w = Exec.less (at1 i.compile w) (at1 d.compile w) (at1 i.compile w) (at1 i.compile w ⊕ₚ at1 δ.compile w) := by
  change Aperture.PRA.eval (ltIf i.compile d.compile i.compile (add i.compile δ.compile)) _ = _
  rw [Exec.lessE,addE]
  rfl

macro "task8_guards" : tactic =>
  `(tactic| simp only [LG.holdsModel,tagEq,opEq,atVar,aL,bL,sL,dL,deltaL,eL,epsL,v,n,zeroL,nextL,
    evalField,evalLeft,evalRight,evalTag,evalHalf,evalNum,evalPlus,evalPred,evalFork,evalShift,
    field8_0,field8_1,field8_2,field8_3,field8_4,field8_5,field8_6,field8_7] at *)
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem termTask8 {Y : Type} {a : Y → Assign.Map} {f g c d δ e ε : Y → Q B}
    (k : Nat) (rich : Rich a) (tf : Term a f) (tg : Term a g) (tc : Term a c) (td : Term a d)
    (tδ : Term a δ) (te : Term a e) (tε : Term a ε) :
    Term a (fun y => task8 k (f y) (g y) (c y) (d y) (δ y) (e y) (ε y)) := by
  apply termPack [fun _ => Aperture.PRA.lit k,f,g,c,d,δ,e,ε] rich
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Term.fixed rich _ | exact tf | exact tg | exact tc | exact td | exact tδ | exact te | exact tε

def TyShiftN (a b d δ : Q B) :=
  TaskValid (task8 0 a b Aperture.PRA.Z d δ Aperture.PRA.Z Aperture.PRA.Z)

theorem witnessTyShift {Y : Type} {a : Y → Assign.Map} {f g d δ : Y → Q B}
    (rich : Rich a) (tf : Term a f) (tg : Term a g) (td : Term a d) (tδ : Term a δ) :
    Form B.table a (fun y => TyShiftN (f y) (g y) (d y) (δ y)) :=
  witnessTaskValid rich (termTask8 0 rich tf tg (Term.fixed rich Aperture.PRA.Z) td tδ
    (Term.fixed rich Aperture.PRA.Z) (Term.fixed rich Aperture.PRA.Z))

end
end NativeLongAsk.FinitePlan.Numeric
