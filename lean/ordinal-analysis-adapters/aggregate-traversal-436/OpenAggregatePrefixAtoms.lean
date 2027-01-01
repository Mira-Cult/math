import OpenTraversalAtomParity
import OpenTraversalRosterUnique

/-! Full-support canonical labels have precisely the actual roster
as their relabelled support, so equal decorated traces have equal rosters. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag
attribute [local irreducible] openStageTraversal arityM addressM receiptM

theorem prefixAtomParity {g n : Nat} {w a r : Q B}
    (h : PrefixReceiptData g n (Packed.Rows.width w) a r) : AtomParity w a := by
  obtain ⟨na,np,pt,odd,rest⟩:=h
  have ix : payload a=mkBinaryAddress (L 5) (child0 (payload a)) (child1 (payload a)) := by
    exact (pt ▸ mkBinaryRec (payload a) np).symm
  rcases rest with ⟨ta,zz,_⟩|⟨ta,_,nt,body⟩
  · have ea : a=mkAddress Z (payload a) := (ta ▸ mkAddressRec a na).symm
    have ht : AtomParity w (child1 (payload a)) := zz.symm ▸ atomUnit w
    have h := atomIndexed ht _ odd
    have hp : AtomParity w (payload a) := ix.symm ▸ h
    exact ea.symm ▸ atomSum hp Z (.inl rfl)
  · have ea : a=mkAddress O (payload a) := (ta ▸ mkAddressRec a na).symm
    have ht : AtomParity w (child1 (payload a)) := by
      rcases body with ⟨tt,b,hb,eb,hstage⟩|⟨tt,zz,_⟩
      · obtain ⟨t,ht,v⟩:=hstage
        have hv : Valid (Packed.Rows.width w) (L (TraversalPathHost.code t)) (payload (child1 (payload a))) :=
          ⟨r,((leastModel openValidReceipt _ _).mp v).1⟩
        have eq : child1 (payload a)=mkAddress Z (payload (child1 (payload a))) :=
          (tt ▸ mkAddressRec (child1 (payload a)) nt).symm
        exact eq.symm ▸ atomSum (atomParity hv) Z (.inl rfl)
      · have eq : child1 (payload a)=mkAddress O (payload (child1 (payload a))) :=
          (tt ▸ mkAddressRec (child1 (payload a)) nt).symm
        exact eq.symm ▸ atomSum (zz.symm ▸ atomUnit w) O (.inr rfl)
    have h := atomIndexed ht _ odd
    have hp : AtomParity w (payload a) := ix.symm ▸ h
    exact ea.symm ▸ atomSum hp O (.inr rfl)

theorem fullFlatAtoms {g n : Nat} {w a : Q B} (h : at1 (flatLabelPR g n) a=O)
    (hw:Packed.Rows.width w=arityM a) (x : Q B) :
    atomsM (relabelM (addressM a) w) x=O↔Occurs w x := by
  obtain ⟨hp,hf⟩:=flatLabelSound g n a h
  have e := prefixAtomParity (hw.symm ▸ hp)
  rw [e x]
  exact ⟨fun ⟨i,hi,_,eq⟩=>⟨i,hi,eq⟩,fun ⟨i,hi,eq⟩=>⟨i,hi,hf i (hw ▸ hi),eq⟩⟩

theorem traceValueRosterUnique {g n : Nat} {A : Q B→Prop} (lin : FiniteOrderAnalysis.HenkinBHLinearity.Linear (fun a b=>lessM a b=O) A)
    {a b : Q B} (ha : GoodRoot g n A a) (hb : GoodRoot g n A b) (eq:traceValue a=traceValue b) :
    argsM a=argsM b := by
  have aw := rootRoster ha
  have bz := rootRoster hb
  apply rosterUnique (rootLocalOrder lin aw bz) aw.1 bz.1
  intro x
  rw [←fullFlatAtoms (rootFlat ha).1 (rootFlat ha).2,←fullFlatAtoms (rootFlat hb).1 (rootFlat hb).2]
  exact iff_of_eq (congrArg (fun t=>atomsM t x=O) eq)

#print axioms traceValueRosterUnique
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
