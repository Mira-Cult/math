import OrdinalAnalysis.OrdinaryBH
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedHistoryHost
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open OrdinalAnalysis
open ClassicalBuchholz.DecoratedWordNumeric.Host (A1)
noncomputable section
attribute [local irreducible] admitted

variable (K : Codes) (G : Grammar K)
variable (F : OrderFunctor.{0}) (S : Capability.Operator.FiniteSupport F)

/-- The exact code dictionary between the raw recursive admission and
comparison and the independently specified finite-support argument functor. -/
structure RawArguments where
  encode : (F.obj (A1 K G)).Carrier→Nat
  validEncoded : ∀ l,valid K (encode l)
  supportExact : ∀ l a,support K a (encode l) ↔ ∃ x∈S.support (A1 K G) l,x.val=a
  beforeExact : ∀ l m,arg K (encode l) (encode m)↔(F.obj (A1 K G)).lt l m
  onto : ∀ t,valid K t→(∀ a,support K a t→admitted K a)→∃ l,encode l=t

namespace RawArguments
variable {K G F S} (D : RawArguments K G F S)
theorem encodeAdmitted (l : (F.obj (A1 K G)).Carrier) : admitted K (D.encode l) := by
  apply (G.formation _).mpr
  refine ⟨D.validEncoded l,?_⟩
  intro a h
  obtain ⟨x,_,rfl⟩:=(D.supportExact l a).mp h
  exact x.property

def code (l : (F.obj (A1 K G)).Carrier) : (A1 K G).Carrier := ⟨D.encode l,D.encodeAdmitted l⟩

theorem decodeExists (t : (A1 K G).Carrier) : ∃ l,D.encode l=t.val := by
  have h:valid K t.val ∧ ∀ a,support K a t.val→admitted K a := (G.formation _).mp t.property
  exact D.onto _ h.1 h.2

def decode (t : (A1 K G).Carrier) := Classical.choose (D.decodeExists t)
theorem decodeSpec (t : (A1 K G).Carrier) : D.encode (D.decode t)=t.val :=
  Classical.choose_spec (D.decodeExists t)

theorem encodeInjective : Function.Injective D.encode := by
  intro l m e
  let B := F.obj (A1 K G)
  rcases B.total l m with eq|lt|lt
  · exact eq
  · have h:arg K (D.encode l) (D.encode m):=(D.beforeExact _ _).mpr lt
    rw [e] at h
    exact (B.irrefl m ((D.beforeExact _ _).mp h)).elim
  · have h:arg K (D.encode m) (D.encode l):=(D.beforeExact _ _).mpr lt
    rw [e] at h
    exact (B.irrefl m ((D.beforeExact _ _).mp h)).elim

theorem decodeCode (l : (F.obj (A1 K G)).Carrier) : D.decode (D.code l)=l :=
  D.encodeInjective (D.decodeSpec (D.code l))

theorem decodeSurj : Function.Surjective D.decode := fun l=>⟨D.code l,D.decodeCode l⟩
theorem decodedSupport (t x : (A1 K G).Carrier) :
    x∈S.support (A1 K G) (D.decode t)↔support K x.val t.val := by
  have e:=D.supportExact (D.decode t) x.val
  rw [D.decodeSpec] at e
  constructor
  · intro h;exact e.mpr ⟨x,h,rfl⟩
  · intro h
    obtain ⟨y,hy,eq⟩:=e.mp h
    exact (Subtype.ext eq : y=x) ▸ hy

theorem decodedArg (t u : (A1 K G).Carrier) :
    (F.obj (A1 K G)).lt (D.decode t) (D.decode u)↔arg K t.val u.val := by
  have e:=D.beforeExact (D.decode t) (D.decode u)
  rw [D.decodeSpec,D.decodeSpec] at e
  exact e.symm

def asSyntax : OrdinaryBH.Syntax S (A1 K G) where
  label:=D.decode
  size:=Subtype.val
  smaller:=fun t x h=>G.supportBound _ _ ((D.decodedSupport t x).mp h)
  law:=by
    intro a b
    change before K a.val b.val↔_
    rw [G.comparison _ _ a.property b.property]
    constructor
    · rintro (⟨arg,sup⟩|⟨s,hs,eq|lt⟩)
      · exact .inl ⟨(D.decodedArg a b).mpr arg,fun x hx=>sup x.val ((D.decodedSupport a x).mp hx)⟩
      · have ha : admitted K s := ((G.formation b.val).mp b.property).2 _ hs
        let x : (A1 K G).Carrier := ⟨s,ha⟩
        exact .inr ⟨x,(D.decodedSupport b x).mpr hs,.inl (Subtype.ext eq)⟩
      · have ha : admitted K s := ((G.formation b.val).mp b.property).2 _ hs
        let x : (A1 K G).Carrier := ⟨s,ha⟩
        exact .inr ⟨x,(D.decodedSupport b x).mpr hs,.inr lt⟩
    · rintro (⟨arg,sup⟩|⟨x,hx,eq|lt⟩)
      · refine .inl ⟨(D.decodedArg a b).mp arg,?_⟩
        intro s hs
        let x : (A1 K G).Carrier := ⟨s,((G.formation a.val).mp a.property).2 _ hs⟩
        exact sup x ((D.decodedSupport a x).mpr hs)
      · exact .inr ⟨x.val,(D.decodedSupport b x).mp hx,.inl (congrArg Subtype.val eq)⟩
      · exact .inr ⟨x.val,(D.decodedSupport b x).mp hx,.inr lt⟩

#print axioms decodeSurj
#print axioms asSyntax
end RawArguments
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
