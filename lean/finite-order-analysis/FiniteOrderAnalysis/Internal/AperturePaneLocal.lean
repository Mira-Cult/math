import FiniteOrderAnalysis.Internal.AperturePaneDispatch

/-! Concrete implementation of the local interface at arbitrary
diagram width, including dependence on the input digit. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.BasalColours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Glazed

theorem close {M : Henkin (vmax+3)} {d : NumTm} {U : NumTm → NumTm → Prop}
    (h : Glazed.Binary M U)
    (t : Basal.Front (next M d) U) : Closed (testAt M U) (vmax) (BasalColours.val M d) := by
  constructor
  intro x k a
  apply t
  intro y l e
  obtain ⟨i,p⟩ := e
  rw [BasalColours.val_raw,BasalColours.val_raw] at p
  exact (testVal h _ _).mp (a i _ _ p)

structure Interface (M : Henkin (vmax+3)) (d : NumTm) where
  ops : Glazed.Ops vmax
  data : Glazed.Data vmax
  init : S (encode (BasalColours.val M data.dot) (BasalColours.val M (ops.push .launch data.nil))) =
    S (numeral (BasalColours.model M) Graded.Code.initial)
  localRules : ∀ U, Glazed.Binary M U → Basal.Front (next M d) U →
    Glazed.Local M {ops with run := U} data d

theorem localRules (M : Henkin (vmax+3)) (d : NumTm) (U : NumTm → NumTm → Prop)
    (t : Glazed.Binary M U) (f : Basal.Front (next M d) U) :
    Glazed.Local M (ops M U) (data M d) d := by
  have h := close t f
  exact ⟨visible t,guardLaws t h,wires t h,builders t h,iterators t h,outside t h⟩

def implementation (M : Henkin (vmax+3)) (d : NumTm) : Interface M d where
  ops := ops M (fun _ _ => True)
  data := data M d
  init := init M d _
  localRules := localRules M d

#print axioms localRules
#print axioms implementation

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
