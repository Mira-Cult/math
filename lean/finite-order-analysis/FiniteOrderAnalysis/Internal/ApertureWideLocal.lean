import FiniteOrderAnalysis.Internal.ApertureWideDispatch

/-! Concrete implementation of the local interface at arbitrary
diagram width, including dependence on the input digit. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.Colours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Telescopic

theorem close {M : Henkin (vmax+4)} {d : NumTm} {U : NumTm → NumTm → Prop}
    (h : Telescopic.Binary M U)
    (t : Height.Front (next M d) U) : Closed (testAt M U) (vmax+1) (Colours.val M d) := by
  constructor
  intro x k a
  apply t
  intro y l e
  obtain ⟨i,p⟩ := e
  rw [Colours.val_raw,Colours.val_raw] at p
  exact (testVal h _ _).mp (a i _ _ p)

structure Interface (M : Henkin (vmax+4)) (d : NumTm) where
  ops : Telescopic.Ops vmax
  data : Telescopic.Data vmax
  init : S (encode (Colours.val M data.dot) (Colours.val M (ops.push .launch data.nil))) =
    S (numeral (Colours.model M) Graded.Code.initial)
  localRules : ∀ U, Telescopic.Binary M U → Height.Front (next M d) U →
    Telescopic.Local M {ops with run := U} data d

theorem localRules (M : Henkin (vmax+4)) (d : NumTm) (U : NumTm → NumTm → Prop)
    (t : Telescopic.Binary M U) (f : Height.Front (next M d) U) :
    Telescopic.Local M (ops M U) (data M d) d := by
  have h := close t f
  exact ⟨visible t,guardLaws t h,wires t h,builders t h,iterators t h,outside t h⟩

def implementation (M : Henkin (vmax+4)) (d : NumTm) : Interface M d where
  ops := ops M (fun _ _ => True)
  data := data M d
  init := init M d _
  localRules := localRules M d

#print axioms localRules
#print axioms implementation

end
end Aperture.Names.Mixed.Numerics.Width.Machine
