import OrdinalAnalysisAdaptersBuchholzMathlib436.RelativePsiInterpretation
set_option autoImplicit false
universe u
namespace ClassicalBuchholz.RelativeInterpretation
open Ordinal Order ClassicalBuchholz ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal
variable {X : Type u} {r : X→X→Prop}
noncomputable section
variable (m : Nat) (L : LowEmbedding X r)

theorem relHeadNormal {t : Word X} (h : RelNormal m L t) :
    RelNormal m L (head t) := by
  cases t with
  | zero=>trivial
  | atom x t=>exact ⟨trivial,by simp [relValues]⟩
  | pos i a t=>exact ⟨h.1,h.2.1,trivial,h.2.2.2.1,by simp [relValues]⟩

theorem relHeadAtom (x : X) : relValue m L (.atom x .zero)=L.val x := by simp [relValue]
theorem relHeadPos (i : Nat) (a : Word X) : relValue m L (.pos i a .zero)=psi (L.shift+m) (L.shift+i) (relValue m L a) := by simp [relValue]

theorem relHeadBound {t : Word X} (h : RelNormal m L t) : ∀ p∈relValues m L t,p≤relValue m L (head t) := by
  cases t with
  | zero=>simp [relValues]
  | atom x t=>
    intro p hp
    rw [show head (.atom x t)=.atom x .zero from rfl,relHeadAtom]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact le_rfl
    · exact h.2 _ hp
  | pos i a t=>
    intro p hp
    rw [show head (.pos i a t)=.pos i a .zero from rfl,relHeadPos]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact le_rfl
    · exact h.2.2.2.2 _ hp

theorem relTailBound {w t : Word X} (hw : RelNormal m L w) (ht : RelNormal m L t)
    (h : tailBelow r w t) : ∀ p∈relValues m L t,p≤relValue m L w := by
  intro p hp
  rcases h with rfl|he|he
  · simp [relValues] at hp
  · rw [←he]
    exact relHeadBound m L ht p hp
  · exact (relHeadBound m L ht p hp).trans (relSemanticLT m L (relHeadNormal m L ht) hw he).le

theorem relNormalOfLegal {t : Word X} (ht : Legal m r t) : RelNormal m L t := by
  induction t with
  | zero=>trivial
  | atom x t it=>
    have htail:=it ht.1
    have hhead : RelNormal m L (.atom x .zero):=⟨trivial,by simp [relValues]⟩
    refine ⟨htail,?_⟩
    simpa [relHeadAtom] using relTailBound m L hhead htail ht.2
  | pos i a t ia it=>
    have harg:=ia ht.2.1
    have htail:=it ht.2.2.1
    have elig : relValue m L a∈C (L.shift+m) (relValue m L a) (L.shift+i) := by
      apply (relCValueIff m L harg i ht.1.1 _).mpr
      intro u hu
      exact relSemanticLT m L (relGenNormal m L harg i hu) harg (ht.2.2.2.1 _ hu)
    have hhead : RelNormal m L (.pos i a .zero):=⟨ht.1,harg,trivial,elig,by simp [relValues]⟩
    refine ⟨ht.1,harg,htail,elig,?_⟩
    simpa [relHeadPos] using relTailBound m L hhead htail ht.2.2.2.2

include L in
theorem relLegalWF : WellFounded (fun a b : {w : Word X // Legal m r w}=>Before r a.val b.val) :=
  Subrelation.wf (fun {a b} h=>relSemanticLT m L (relNormalOfLegal m L a.property) (relNormalOfLegal m L b.property) h)
    (InvImage.wf (fun w : {w : Word X // Legal m r w}=>relValue m L w.val) Ordinal.lt_wf)

#print axioms relNormalOfLegal
#print axioms relLegalWF
end
end ClassicalBuchholz.RelativeInterpretation
