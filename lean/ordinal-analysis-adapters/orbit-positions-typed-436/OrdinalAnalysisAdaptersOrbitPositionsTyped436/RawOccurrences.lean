import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentations
set_option autoImplicit false
set_option warningAsError true
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeQuery.NativeSelectedSemantics (NumRep)

/-- Selected execution only requires actual raw packages. The pure
conversion development retains its stronger typed occurrence roster.
The two interfaces agree by the literal forgetful map below. -/
structure RawOccurrences (I : Type u) (lt : I→I→Prop) (g : Nat) where
  Occ : Type v
  tag : Occ→I
  label : I→Nat
  package : Occ→Term
  child : (o : Occ) → (b : I) → lt b (tag o) → (k : Term) → NumRep (label b) k → Occ
  childLess : ∀ o b (h : lt b (tag o)) k (hk : NumRep (label b) k),lt (tag (child o b h k hk)) (tag o)
  childContains : ∀ o b (h : lt b (tag o)) k (hk : NumRep (label b) k),tag (child o b h k hk)=b ∨ lt b (tag (child o b h k hk))

variable {I : Type u} {lt : I→I→Prop} {g : Nat}
def RawOccurrences.contains (sys : RawOccurrences.{u,v} I lt g) (o : sys.Occ) (b : I) : Prop := sys.tag o=b ∨ lt b (sys.tag o)
theorem rawOccurrenceWF (sys : RawOccurrences.{u,v} I lt g) (wf : WellFounded lt) :
    WellFounded (fun o p : sys.Occ=>lt (sys.tag o) (sys.tag p)) := InvImage.wf sys.tag wf

def Occurrences.toRaw (sys : Occurrences.{u,v} I lt g) : RawOccurrences.{u,v} I lt g where
  Occ:=sys.Occ
  tag:=sys.tag
  label:=sys.label
  package:=fun o=>(sys.package o).term
  child:=fun o b h _ _=>sys.child o b h
  childLess:=fun o b h _ _=>sys.childLess o b h
  childContains:=fun o b h _ _=>sys.childContains o b h

instance : Coe (Occurrences.{u,v} I lt g) (RawOccurrences.{u,v} I lt g) := ⟨Occurrences.toRaw⟩

#print axioms Occurrences.toRaw
end NativeLongAsk.IterativeCollapseTerms.Abstract
