import OrdinalAnalysisAdaptersAggregate436.Renaming
import OrdinalAnalysisAdaptersAggregate436.LogicalRelation
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

/-- A semantic datum is invariant under closure-environment relabelling
and under erased type annotations, on both source and target. -/
structure Stable (A : ProperDatum) : Prop where
  source : ∀ {a b}, RenVal a b → (A.sourceOK a ↔ A.sourceOK b)
  target : ∀ {p q}, RenVal p q → (A.targetOK p ↔ A.targetOK q)
  rel : ∀ {a b p q}, RenVal a b → RenVal p q → (A.rel a p ↔ A.rel b q)

theorem groundStable : Stable ground := by
  constructor
  · intro a b r
    constructor
    · rintro ⟨A,h⟩; exact ⟨A,h.forward r⟩
    · rintro ⟨A,h⟩; exact ⟨A,h.backward r⟩
  · intro a b r
    constructor
    · rintro ⟨A,h⟩; exact ⟨A,h.forward r⟩
    · rintro ⟨A,h⟩; exact ⟨A,h.backward r⟩
  · intro a b p q ra rp
    constructor
    · rintro ⟨A,P,ha,hp,e⟩; exact ⟨A,P,ha.forward ra,hp.forward rp,e⟩
    · rintro ⟨A,P,ha,hp,e⟩; exact ⟨A,P,ha.backward ra,hp.backward rp,e⟩

theorem arrowSourceStable {A B : ProperDatum} (sB : Stable B)
    {f g : Value} (r : RenVal f g) :
    arrowSource A B f ↔ arrowSource A B g := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.forward (.app r (.refl _))
    exact ⟨z,hz,(sB.source rz).mp ok⟩
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.backward (.app r (.refl _))
    exact ⟨z,hz,(sB.source rz).mpr ok⟩

theorem arrowTargetStable {A B : ProperDatum} (sB : Stable B)
    {f g : Value} (r : RenVal f g) :
    arrowTarget A B f ↔ arrowTarget A B g := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.forward (.app r (.refl _))
    exact ⟨z,hz,(sB.target rz).mp ok⟩
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.backward (.app r (.refl _))
    exact ⟨z,hz,(sB.target rz).mpr ok⟩

theorem arrowStable {A B : ProperDatum} (sB : Stable B) : Stable (arrow A B) := by
  constructor
  · intro _ _ r; exact arrowSourceStable sB r
  · intro _ _ r; exact arrowTargetStable sB r
  · intro a b p q ra rp
    change arrowRel A B a p ↔ arrowRel A B b q
    constructor
    · intro h
      refine ⟨(arrowSourceStable sB ra).mp h.1,(arrowTargetStable sB rp).mp h.2.1,?_⟩
      intro x y hxy
      obtain ⟨c,d,hc,hd,hr⟩ := h.2.2 x y hxy
      obtain ⟨c',hc',rc⟩ := hc.forward (.app ra (.refl _))
      obtain ⟨d',hd',rd⟩ := hd.forward (.app rp (.refl _))
      exact ⟨c',d',hc',hd',(sB.rel rc rd).mp hr⟩
    · intro h
      refine ⟨(arrowSourceStable sB ra).mpr h.1,(arrowTargetStable sB rp).mpr h.2.1,?_⟩
      intro x y hxy
      obtain ⟨c,d,hc,hd,hr⟩ := h.2.2 x y hxy
      obtain ⟨c',hc',rc⟩ := hc.backward (.app ra (.refl _))
      obtain ⟨d',hd',rd⟩ := hd.backward (.app rp (.refl _))
      exact ⟨c',d',hc',hd',(sB.rel rc rd).mpr hr⟩

section Universal
variable {D : Type} {admit : D → Prop} {payload : D → Value} {body : D → ProperDatum}
variable (stable : ∀ x, admit x → Stable (body x))

include stable in
theorem universalSourceStable {f g : Value} (r : RenVal f g) :
    universalSource admit body f ↔ universalSource admit body g := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.forward (.spec r)
    exact ⟨z,hz,((stable x hx).source rz).mp ok⟩
  · intro h x hx
    obtain ⟨y,hy,ok⟩ := h x hx
    obtain ⟨z,hz,rz⟩ := hy.backward (.spec r)
    exact ⟨z,hz,((stable x hx).source rz).mpr ok⟩

include stable in
theorem universalTargetStable {f g : Value} (r : RenVal f g) :
    universalTarget admit payload body f ↔ universalTarget admit payload body g := by
  constructor
  · intro h x hx
    obtain ⟨y,z,hy,hz,ok⟩ := h x hx
    obtain ⟨y',hy',ry⟩ := hy.forward (.spec r)
    obtain ⟨z',hz',rz⟩ := hz.forward (.app ry (.refl _))
    exact ⟨y',z',hy',hz',((stable x hx).target rz).mp ok⟩
  · intro h x hx
    obtain ⟨y,z,hy,hz,ok⟩ := h x hx
    obtain ⟨y',hy',ry⟩ := hy.backward (.spec r)
    obtain ⟨z',hz',rz⟩ := hz.backward (.app ry (.refl _))
    exact ⟨y',z',hy',hz',((stable x hx).target rz).mpr ok⟩

include stable in
theorem universalRelStable {a b p q : Value} (ra : RenVal a b) (rp : RenVal p q) :
    universalRel admit payload body a p ↔ universalRel admit payload body b q := by
  constructor
  · intro h
    refine ⟨(universalSourceStable stable ra).mp h.1,(universalTargetStable stable rp).mp h.2.1,?_⟩
    intro x hx
    obtain ⟨c,d,e,hc,hd,he,hr⟩ := h.2.2 x hx
    obtain ⟨c',hc',rc⟩ := hc.forward (.spec ra)
    obtain ⟨d',hd',rd⟩ := hd.forward (.spec rp)
    obtain ⟨e',he',re⟩ := he.forward (.app rd (.refl _))
    exact ⟨c',d',e',hc',hd',he',((stable x hx).rel rc re).mp hr⟩
  · intro h
    refine ⟨(universalSourceStable stable ra).mpr h.1,(universalTargetStable stable rp).mpr h.2.1,?_⟩
    intro x hx
    obtain ⟨c,d,e,hc,hd,he,hr⟩ := h.2.2 x hx
    obtain ⟨c',hc',rc⟩ := hc.backward (.spec ra)
    obtain ⟨d',hd',rd⟩ := hd.backward (.spec rp)
    obtain ⟨e',he',re⟩ := he.backward (.app rd (.refl _))
    exact ⟨c',d',e',hc',hd',he',((stable x hx).rel rc re).mpr hr⟩
end Universal
#print axioms groundStable
#print axioms arrowStable
#print axioms universalRelStable
end NativeLongAsk.OrderSemantic