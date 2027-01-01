import OpenAggregatePrefixAtoms
import OpenTraversalIndexRelabel

/-! Canonical full-support finite aggregate trace labels are
recoverable from their actual relabelled values and sorted support. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag
attribute [local irreducible] openStageTraversal arityM addressM receiptM

theorem prefixIndexRelabel {g n : Nat} {w a r : Q B}
    (h : PrefixReceiptData g n (Packed.Rows.width w) a r) : relabelM a (indexWord w)=a := by
  obtain ⟨na,np,pt,odd,rest⟩:=h
  rcases rest with ⟨ta,zz,_⟩|⟨ta,_,nt,body⟩
  · have ht : relabelM (child1 (payload a)) (indexWord w)=child1 (payload a) := by rw [zz,relabelUnit]
    rw [relabelLeft na ta,relabelIndexed np pt odd,ht,←pt,mkBinaryRec _ np,←ta,mkAddressRec a na]
  · have ht : relabelM (child1 (payload a)) (indexWord w)=child1 (payload a) := by
      rcases body with ⟨tt,b,hb,eb,hstage⟩|⟨tt,zz,_⟩
      · obtain ⟨t,ht,v⟩:=hstage
        have hv : Valid (Packed.Rows.width w) (L (TraversalPathHost.code t)) (payload (child1 (payload a))) :=
          ⟨r,((leastModel openValidReceipt _ _).mp v).1⟩
        rw [relabelLeft nt tt,indexRelabel hv,←tt,mkAddressRec _ nt]
      · have he : relabelM (payload (child1 (payload a))) (indexWord w)=payload (child1 (payload a)) := by rw [zz,relabelUnit]
        rw [relabelRight nt tt,he,←tt,mkAddressRec _ nt]
    rw [relabelRight na ta,relabelIndexed np pt odd,ht,←pt,mkBinaryRec _ np,←ta,mkAddressRec a na]

theorem stageFlatUnique {g b : Nat} {k a r s : Q B} (h : StageFlatM g b k a r) (hs : StageFlatM g b k a s) :
    r=s := by
  obtain ⟨t,ht,hr⟩:=h
  obtain ⟨u,hu,hs⟩:=hs
  rw [ht] at hu
  have e:=congrArg TraversalPathHost.code (Option.some.inj hu)
  rw [←e] at hs
  exact leastUnique hr hs

theorem prefixCanonicalReceipt {g n : Nat} {k a r s : Q B}
    (h : PrefixReceiptData g n k a r) (hs : PrefixReceiptData g n k a s) : r=s := by
  obtain ⟨_,_,_,_,ar⟩:=h
  obtain ⟨_,_,_,_,as⟩:=hs
  rcases ar with ⟨ta,_,rz⟩|⟨ta,_,_,br⟩ <;> rcases as with ⟨tb,_,sz⟩|⟨tb,_,_,bs⟩
  · exact rz.trans sz.symm
  · exact False.elim (Equations.nz _ (tb.symm.trans ta))
  · exact False.elim (Equations.nz _ (ta.symm.trans tb))
  · rcases br with ⟨tt,b,hb,eb,hr⟩|⟨tt,_,rz⟩ <;> rcases bs with ⟨ts,c,hc,ec,hs⟩|⟨ts,_,sz⟩
    · have e : b=c:=Packed.litInjective b c (eb.symm.trans ec)
      rw [←e] at hs
      exact stageFlatUnique hr hs
    · exact False.elim (Equations.nz _ (ts.symm.trans tt))
    · exact False.elim (Equations.nz _ (tt.symm.trans ts))
    · exact rz.trans sz.symm

theorem flatDecode (a : Q B) : pairN (arityM a) (pairN (addressM a) (receiptM a))=a := by
  unfold arityM addressM receiptM
  change Packed.pairN (Packed.F a) (Packed.pairN (Packed.F (Packed.G a)) (Packed.G (Packed.G a)))=a
  rw [Packed.decodePair,Packed.decodePair]

theorem flatCanonical {g n : Nat} {a b : Q B}
    (ha : at1 (flatLabelPR g n) a=O) (hb : at1 (flatLabelPR g n) b=O)
    (e1 : arityM a=arityM b) (e2 : addressM a=addressM b) : a=b := by
  have hp := (flatLabelSound g n a ha).1
  have hq := (flatLabelSound g n b hb).1
  rw [←e1,←e2] at hq
  have e3 := prefixCanonicalReceipt hp hq
  rw [←flatDecode a,←flatDecode b,e1,e2,e3]

theorem traceValueInject {g n : Nat} {A : Q B→Prop} (lin : Linear (fun a b=>lessM a b=O) A)
    {a b : Q B} (ha : GoodRoot g n A a) (hb : GoodRoot g n A b) (eq:traceValue a=traceValue b) : a=b := by
  have ew : argsM a=argsM b := traceValueRosterUnique lin ha hb eq
  have aw:=rootRoster ha
  have bz:=rootRoster hb
  have fa:=rootFlat ha
  have fb:=rootFlat hb
  have hw := rootLocalOrder lin aw aw
  have idx := indexPair hw aw.1
  have hwb : Packed.Rows.width (argsM a)=arityM (labelM b):=(congrArg Packed.Rows.width ew).trans fb.2
  have pair := flatPair idx fa.1 fb.1 fa.2 hwb
  have eq' : relabelM (addressM (labelM a)) (argsM a)=relabelM (addressM (labelM b)) (argsM a) :=
    by
      unfold traceValue at eq
      rw [←ew] at eq
      exact eq
  have e := pair.1.mpr eq'
  rw [prefixIndexRelabel (fa.2.symm ▸ (flatLabelSound g n _ fa.1).1),
    prefixIndexRelabel (hwb.symm ▸ (flatLabelSound g n _ fb.1).1)] at e
  have el := flatCanonical fa.1 fb.1 (fa.2.symm.trans hwb) e
  have dec (x : Q B) (nz:x≠Z) : Aperture.PRA.S (pairN (labelM x) (argsM x))=x := by
    unfold labelM argsM
    rw [show pairN (F (P x)) (G (P x))=P x from Packed.decodePair _,pos nz]
  calc
    a = Aperture.PRA.S (pairN (labelM a) (argsM a)) := (dec a ((legalLocalModel g n a).mp ha.1).1).symm
    _ = Aperture.PRA.S (pairN (labelM b) (argsM b)) := by rw [el,ew]
    _ = b := dec b ((legalLocalModel g n b).mp hb.1).1

#print axioms traceValueInject
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
