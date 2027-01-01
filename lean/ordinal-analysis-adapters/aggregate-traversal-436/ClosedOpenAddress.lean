import OrdinalAnalysisAdaptersAggregate436.OpenAggregateAddress
import OrdinalAnalysisAdaptersAggregate436.CPSAskRuntime
import NumericBHLegal

/-! Closed numerical index positions are recoded as the odd structural
indices of the independent open trace grammar. The proof never inserts
an atom into an empty-support label. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open Aperture.Bridge Aperture.Code Aperture.Batch

def oddShift : Address→Address
  | .unit=>.unit
  | .left a=>.left (oddShift a)
  | .right a=>.right (oddShift a)
  | .product a b=>.product (oddShift a) (oddShift b)
  | .expNil=>.expNil
  | .expCons a b=>.expCons (oddShift a) (oddShift b)
  | .indexed i a=>.indexed (2*i+1) (oddShift a)

def unodd : Address→Address
  | .unit=>.unit
  | .left a=>.left (unodd a)
  | .right a=>.right (unodd a)
  | .product a b=>.product (unodd a) (unodd b)
  | .expNil=>.expNil
  | .expCons a b=>.expCons (unodd a) (unodd b)
  | .indexed i a=>.indexed (i/2) (unodd a)

theorem unoddShift (a : Address) : unodd (oddShift a)=a := by
  induction a <;> simp [oddShift,unodd, *]
  omega

theorem oddShiftInjective : Function.Injective oddShift := by
  intro a b h
  simpa only [unoddShift] using congrArg unodd h

theorem oddShiftEq (a b : Address) : oddShift a=oddShift b↔a=b :=
  ⟨fun h=>oddShiftInjective h,congrArg oddShift⟩

theorem oddShiftBefore (a b : Address) : Address.before (oddShift a) (oddShift b)=Address.before a b := by
  induction a generalizing b <;> cases b <;> simp [oddShift,Address.before,oddShiftEq, *]
  case indexed.indexed i a ih j b =>
    have e : 2*i=2*j↔i=j := by omega
    simp [e]
theorem oddShiftExponent (xs : List Address) :
    oddShift (Address.exponent xs)=Address.exponent (xs.map oddShift) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [oddShift,Address.exponent,ih]

theorem oddShiftAtoms (a : Address) : atoms (oddShift a)=[] := by
  induction a <;> simp [oddShift,atoms, *]

theorem oddShiftAdmits {a : Address} {v w : Value} (h : Admits v a) (r : ParamRel v w) :
    OpenAdmits 0 w (oddShift a) := by
  induction h generalizing w with
  | one=>cases r; exact .one
  | left h ih=>cases r with
    | refl=>exact .left (ih (.refl _))
    | add ra rb=>exact .left (ih ra)
  | right h ih=>cases r with
    | refl=>exact .right (ih (.refl _))
    | add ra rb=>exact .right (ih rb)
  | product h h' ih ih'=>cases r with
    | refl=>exact .product (ih (.refl _)) (ih' (.refl _))
    | product ra rb=>exact .product (ih rb) (ih' ra)
  | exponent h hs ih=>
    rw [oddShiftExponent]
    have pair : ((List.map oddShift _)).Pairwise (fun x y=>Address.before x y=false) :=
      List.pairwise_map.mpr (hs.imp (fun h=>by rwa [oddShiftBefore]))
    cases r with
    | refl=>exact .exponent (fun x hx=>by obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact ih y hy (.refl _)) pair
    | exp r=>exact .exponent (fun x hx=>by obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx;exact ih y hy r) pair
  | indexed hv ha ih=>
    cases r with
    | refl=>exact .indexed hv (ih (.refl _))
    | indexed r=>
      obtain ⟨w,hw,rw⟩ := Run.paramForward hv (.app r (.refl _))
      exact .indexed hw (ih rw)

#print axioms oddShiftAdmits
end NativeLongAsk.OrderSemantic.OpenAggregate
