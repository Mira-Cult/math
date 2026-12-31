import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedHistoryHost
import ParameterFreeReaders.BuchholzUTransport
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.PRA
open OrdinalAnalysis
open FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open ClassicalBuchholz.DecoratedWordNumeric.Host (A0 A1 rbase rbaseExact)
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
noncomputable section
attribute [local irreducible] FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host.admitted
variable (K : Codes) (G : Host.Grammar K)

include G in
theorem incomingIrrefl : ∀ a,¬baseRel (rbase K) 0 a a :=
  fun a h=>G.irrefl _ ((rbaseExact K G 0 a a).mp h)

abbrev ULabel := Label (A1 K G).lt
def rawLabel (l : ULabel K G) : Option (Word Nat) :=
  match l.data with
  | none=>none
  | some w=>some (map Subtype.val w)
def encodeU (l : ULabel K G) := labelCode l.n (rawLabel K G l)

theorem rawLabelSome (l : ULabel K G) (a : Word Nat) (h : rawLabel K G l=some a) :
    ∃ w, l.data=some w∧map Subtype.val w=a := by
  rcases l with ⟨n,hn,d,hd⟩
  cases d with
  | none=>cases h
  | some w=>exact ⟨w,rfl,Option.some.inj h⟩

theorem rawLabelPositive (l : ULabel K G) : ∀ w,rawLabel K G l=some w→positive w := by
  intro w h
  obtain ⟨a,ha,e⟩:=rawLabelSome K G l w h
  apply positiveLegal (n:=l.n) (r:=baseRel (rbase K) 0)
  rw [←e]
  exact map_legal (f:=Subtype.val) (r:=(A1 K G).lt) (fun a b h=>(rbaseExact K G 0 a.val b.val).mpr h) a (l.valid a ha)

theorem uEncodeValid (l : ULabel K G) : at2 (validPR (rbase K)) 0 (encodeU K G l)=1 := by
  unfold encodeU
  cases e:rawLabel K G l with
  | none=>exact (validLabelNone _ _ _).mpr l.positive
  | some w=>
    obtain ⟨a,ha,eq⟩:=rawLabelSome K G l w e
    apply (validLabelSome _ _ _ _ (rawLabelPositive K G l w e) (incomingIrrefl K G)).mpr
    refine ⟨l.positive,?_⟩
    rw [←eq]
    exact map_legal (f:=Subtype.val) (r:=(A1 K G).lt) (fun a b h=>(rbaseExact K G 0 a.val b.val).mpr h) a (l.valid a ha)

theorem uEncodeSupport (l : ULabel K G) (a : Nat) : at2 supportPR a (encodeU K G l)=1↔
    ∃ x∈l.support,x.val=a := by
  rcases l with ⟨n,hn,d,hd⟩
  cases d with
  | none=>
    change at2 supportPR a (labelCode n none)=1↔_
    exact ⟨fun h=>(supportLabelNone _ _ h).elim,by simp [Label.support]⟩
  | some w=>
    change Word (Subtype (Host.admitted K)) at w
    change at2 supportPR a (labelCode n (some (map Subtype.val w)))=1↔∃ x∈Support w,x.val=a
    have hw:positive (map Subtype.val w) :=
      positiveLegal (n:=n) (r:=baseRel (rbase K) 0)
        (map_legal (f:=Subtype.val) (r:=(A1 K G).lt) (fun a b h=>(rbaseExact K G 0 a.val b.val).mpr h) w (hd w rfl))
    rw [supportLabelSome _ _ _ hw,map_support,List.mem_map]

theorem rawBeforeExact (a b : Word (A1 K G).Carrier) :
    Before (baseRel (rbase K) 0) (map Subtype.val a) (map Subtype.val b)↔Before (A1 K G).lt a b := by
  exact ⟨map_before_reflect Subtype.val Subtype.val_injective
    (fun a b h=>(rbaseExact K G 0 a.val b.val).mp h) a b,
    map_before Subtype.val (fun a b h=>(rbaseExact K G 0 a.val b.val).mpr h)⟩

theorem uEncodeBefore (l m : ULabel K G) :
    at3 (labelBeforePR (rbase K)) 0 (encodeU K G l) (encodeU K G m)=1↔l.before m := by
  unfold encodeU
  rw [labelCompare _ _ _ _ _ _ (rawLabelPositive K G l) (rawLabelPositive K G m) (incomingIrrefl K G)]
  rcases l with ⟨n,hn,l,hl⟩
  rcases m with ⟨m,hm,r,hr⟩
  cases l <;> cases r <;> simp [rawLabel,Label.before,Label.tag,rawBeforeExact]
  all_goals omega

theorem uEncodeSurj (t : Nat) (hv : at2 (validPR (rbase K)) 0 t=1)
    (hs : ∀ a,at2 supportPR a t=1→Host.admitted K a) :
    ∃ l : ULabel K G, encodeU K G l=t := by
  have e:=codeLabelDecode t
  generalize ep:decodeLabel t=pair at e
  rcases pair with ⟨n,data⟩
  have hp:∀ w,data=some w→positive w:=by have h:=decodeLabelPositive t;rw [ep] at h;exact h
  change labelCode n data=t at e
  rw [←e] at hv hs
  cases data with
  | none=>
    have hn:0<n :=(validLabelNone _ _ _).mp hv
    exact ⟨⟨n,hn,none,by intro a h;cases h⟩,e⟩
  | some w=>
    have hpos:=hp w rfl
    obtain ⟨hn,hlegal⟩:=(validLabelSome _ _ _ _ hpos (incomingIrrefl K G)).mp hv
    have support : ∀ a∈Support w,∃ x : (A1 K G).Carrier,x.val=a := by
      intro a ha
      exact ⟨⟨a,hs _ ((supportLabelSome _ _ _ hpos).mpr ha)⟩,rfl⟩
    obtain ⟨a,ha,he⟩:=map_legal_range (r:=(A1 K G).lt) Subtype.val Subtype.val_injective
      (fun a b h=>(rbaseExact K G 0 a.val b.val).mp h) w hlegal support
    refine ⟨⟨n,hn,some a,by intro b h;cases h;exact ha⟩,?_⟩
    change labelCode n (some (map Subtype.val a))=t
    exact (congrArg (fun w=>labelCode n (some w)) he).trans e

#print axioms uEncodeValid
#print axioms uEncodeSupport
#print axioms uEncodeBefore
#print axioms uEncodeSurj
end
end ClassicalBuchholz.RelativeWordHost
