import OpenTraversalRelativeExponent

/-! The actual relative open traversal's exponent constructor satisfies
the source word order by one-roster preservation of decreasing heads. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag

theorem relExpShape {A : Q B→Prop} {q o p : Q B} (T : OpenTag q o) (e : F o=L 4)
    (hp : Child q O Z p) {a : Q B} (h : RelPoint A q a) :
    a=expNil∨∃ i t,a=expCons i t∧RelPoint A (childTarget q p) i∧RelPoint A q t∧
      (t=expNil∨∃ j u,t=expCons j u∧RelPoint A (childTarget q p) j∧(j=i∨RelLess j i)) := by
  obtain ⟨w,v,hr,hv,ev⟩:=h
  rcases openExpView (positionViewAt hv T) e with ⟨nil,_⟩|⟨nz,ta,head,tail,ord⟩
  · exact .inl (ev.symm.trans (by rw [nil,relabelExpNilExact]))
  · obtain ⟨r,hrp,hhead⟩:=head
    rw [childUnique hrp hp] at hhead
    refine .inr ⟨relabelM (child0 v) w,relabelM (child1 v) w,ev.symm.trans (relabelExpCons nz ta),
      ⟨w,child0 v,hr,hhead,rfl⟩,⟨w,child1 v,hr,tail,rfl⟩,?_⟩
    rcases ord with nil|⟨nt,tt,order⟩
    · rw [nil,relabelExpNilExact]
      exact .inl rfl
    · rcases openExpView (positionViewAt tail T) e with ⟨nil,_⟩|⟨nz',ta',hc,ht,_⟩
      · rw [nil,expNilTag,litEq] at tt
        contradiction
      · obtain ⟨s,hs,hc⟩:=hc
        rw [childUnique hs hp] at hc
        refine .inr ⟨relabelM (child0 (child1 v)) w,relabelM (child1 (child1 v)) w,relabelExpCons nz' ta',
          ⟨w,child0 (child1 v),hr,hc,rfl⟩,?_⟩
        rcases order with eq|h
        · exact .inl (congrArg (fun x=>relabelM x w) eq)
        · exact .inr (preserveRename hr.1 hc hhead h)

theorem expRelNoBad {A : Q B→Prop} {q o : Q B} (av : UnaryVisible B A)
    (atr : AtomTrans A) (air : AtomIrrefl A) (T : OpenTag q o) (e : F o=L 4)
    (h : RelChildWF A q) : NoBad B (RelFamily A q) := by
  by_cases ex : ∃ p,Child q O Z p
  · obtain ⟨p,hp⟩:=ex
    let E : RelativeExponentFamily B :=
      { valid := RelPoint A q
        validSeen := fun hr tx=>relPointVisible av hr (Term.fixed hr q) tx
        headValid := RelPoint A (childTarget q p)
        headSeen := fun hr tx=>relPointVisible av hr (Term.fixed hr (childTarget q p)) tx
        shape := fun _ h=>relExpShape T e hp h }
    change NoBad B E.order
    exact E.noBad (h _ _ _ hp) (fun _ _ _=>relTrans av atr) (fun _ _=>relAsymm av atr air)
  · rintro ⟨C,⟨x,hx⟩,steps⟩
    obtain ⟨y,hy,hyx⟩:=steps x hx
    obtain ⟨w,v,hr,hv,_⟩:=hyx.2.1
    rcases openExpView (positionViewAt hv T) e with ⟨_,hp⟩|⟨_,_,⟨p,hp,_⟩,_,_⟩
    · exact ex hp
    · exact ex ⟨p,hp⟩

theorem localRelNoBad {A : Q B→Prop} (av : UnaryVisible B A)
    (atr : AtomTrans A) (air : AtomIrrefl A)
    (atomWF : NoBad B (fun a b=>A a∧A b∧lessM a b=O))
    (q : Q B) (h : RelChildWF A q) : NoBad B (RelFamily A q) := by
  by_cases ex : ∃ a,RelPoint A q a
  · obtain ⟨a,ha⟩:=ex
    obtain ⟨o,ho,v⟩:=relPointTag ha
    rcases relViewRange v with e|e|e|e|e|e
    · exact unitRelNoBad ho e
    · exact sumRelNoBad ho e h
    · exact productRelNoBad ho e h
    · exact expRelNoBad av atr air ho e h
    · exact indexedRelNoBad ho e h
    · exact atomRelNoBad ho e atomWF
  · rintro ⟨C,⟨x,hx⟩,steps⟩
    obtain ⟨y,hy,hyx⟩:=steps x hx
    exact ex ⟨x,hyx.2.1⟩

#print axioms relExpShape
#print axioms expRelNoBad
#print axioms localRelNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
