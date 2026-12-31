import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawShapeCollapse
import OrdinalAnalysisAdaptersOrbitPositions436.IterativeTop
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I)) (e : Encoding I) (G : GreatestTag I)

theorem classInc (e : Encoding I) {a b : Tags I} (h : a=b∨beforeTag a b) : ∀ x,beforeTag x a→beforeTag x b := by
  intro x hx
  rcases h with h|h
  · subst b; exact hx
  · exact tagLowerInc e h x hx

def OuterBound (b : Nat) : RawTerm→Prop
  | .zero=>True
  | .cons i _ t=>(i=b∨I.before i b=true) ∧ OuterBound b t

theorem labelsOuterTop (G : GreatestTag I) (t : RawTerm) (h : rawLabels I t) : OuterBound (I:=I) I.top t := by
  induction t with
  | zero=>trivial
  | cons i a t ia it=>exact ⟨G.max i h.1,it h.2.2⟩

noncomputable def interpRaw (b : Tags I) : RawTerm→ClassTree wf b
  | .zero=>ClassTree.zero wf b
  | .cons i a t=>
    if hi:I.valid i=true then
      let z:Tags I:=⟨i,hi⟩
      if h:z=b∨beforeTag z b then
        ClassTree.add wf (ClassTree.reclass wf (classInc e h)
          (collapse wf (seedFamily C wf e) (interpRaw ⟨I.top,G.valid⟩ a) z))
          (interpRaw b t)
      else ClassTree.zero wf b
    else ClassTree.zero wf b
  termination_by structural t => t

theorem interpShape (b : Tags I) (t : RawTerm) (h : rawLabels I t) (hb : OuterBound (I:=I) b.val t) :
    RawShape C wf b t (interpRaw C wf e G b t) := by
  induction t generalizing b with
  | zero=>exact (shapeZero C wf _ _).mpr rfl
  | cons i a t ia it=>
    have hz : (⟨i,h.1⟩:Tags I)=b∨beforeTag (⟨i,h.1⟩:Tags I) b:=by
      rcases hb.1 with eq|lt
      · exact .inl (Subtype.ext eq)
      · exact .inr lt
    rw [interpRaw,dite_eq_left h.1,dite_eq_left hz]
    have ha:=ia ⟨I.top,G.valid⟩ h.2.1 (labelsOuterTop G a h.2.1)
    have hc:=collapseShape C wf e _ _ ha (i:=⟨i,h.1⟩)
    have hr:RawShape C wf b (principal i a) _ :=(shapeReclass C wf (classInc e hz) _ _).mpr hc
    exact shapeAdd C wf hr (it b h.2.2 hb.2)

#print axioms interpRaw
#print axioms interpShape
end NativeLongAsk.IterativeCollapseTerms.Abstract
