import NativeArrowComp
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def ChurchTask (k a : Q B) := TaskValid (taskN 6 a Aperture.PRA.Z k Aperture.PRA.Z)

theorem askCaseGeneric {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X]
    (R : X → Prop) (t f u s d : X) (ht : AskShape t f)
    (c : LCase) (hc : c ∈ stepCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (taskN 7 t u s d) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u s d))))) :
    ((tagN f = Aperture.PRA.lit 1 ∨ tagN f = Aperture.PRA.lit 3) ∧
      ∃ a k, R (taskN 6 a Aperture.PRA.Z k Aperture.PRA.Z) ∧ AppShape u f a) ∨
    (∃ g s d, R (taskN 7 f g s d) ∧ AskShape u g) := by
  unfold AskShape at ht
  simp [stepCases] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
  all_goals task_guards
  all_goals try
    have ht' : tagN t = Aperture.PRA.lit 4 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ht.1] at ht'
    have eq := litInj ht'
    omega
  all_goals try
    have ht' : tagN t = Aperture.PRA.lit 2 := by first | exact hg.2.2.1 | exact hg.2.2.2.2.1
    rw [ht.1] at ht'
    have eq := litInj ht'
    omega
  · have hch := he _ List.mem_cons_self
    simp only [churchT,mk,List.map_cons,List.map_nil] at hch
    task_guards
    have hval := hg.2.2.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2] at hg hval
    exact .inl ⟨.inl hval,l (r u),half (l s),hch,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2.1.symm,rfl⟩
  · have hch := he _ List.mem_cons_self
    simp only [churchT,mk,List.map_cons,List.map_nil] at hch
    task_guards
    have hval := hg.2.2.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2] at hg hval
    exact .inl ⟨.inr hval,l (r u),half (l s),hch,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2.1.symm,rfl⟩
  · have hstep := he _ List.mem_cons_self
    simp only [stepT,mk,List.map_cons,List.map_nil] at hstep
    task_guards
    have hout := hg.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2] at hstep
    exact .inr ⟨l u,l s,d,hstep,hout,rfl⟩

theorem askTaskCases (t f u : Q B) (ht : AskShape t f) (h : TaskStep t u) :
    (ValueN f ∧ ∃ a k, ChurchTask k a ∧ AppShape u f a) ∨
    (∃ g, TaskStep f g ∧ AskShape u g) := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨c,hc,hg,he⟩ := taskStepInvert _ _ _ _ h
  rcases askCaseGeneric (TaskValid (B:=B)) t f u s d ht c hc hg he with h|⟨g,s,d,h,shape⟩
  · exact .inl h
  · exact .inr ⟨g,⟨s,d,h⟩,shape⟩

def askContextCase : LCase := RC
  [opEq 7,.ne sL zeroL,.ne sL (n 2),tagEq sL 6,tagEq aL 5,tagEq bL 5]
  [stepT (.left sL) (.left aL) (.left bL) dL]

def replyCase (k : Nat) : LCase := RC
  [opEq 7,.ne sL zeroL,.ne sL (n 2),tagEq sL 2,tagEq aL 5,tagEq bL 2,
    .eq (.left aL) (.left bL),.eq dL (.fork (.left sL) (n 2)),tagEq (.left aL) k]
  [churchT (.half (.left sL)) (.right bL)]
theorem askContextMem : askContextCase ∈ stepCases := by simp [askContextCase,stepCases,tagEq]
theorem replyMem (k : Nat) (hk : k=1 ∨ k=3) : replyCase k ∈ stepCases := by
  rcases hk with rfl|rfl <;> simp [replyCase,stepCases,tagEq]

theorem askContextGuard {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X] (t u f g s d : X)
    (ht : AskShape t f) (hu : AskShape u g) :
    (∀ h ∈ askContextCase.guards, LG.holdsModel (taskN 7 t u (wrapped s 6) d) h) ∧
    (∀ es ∈ askContextCase.children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u (wrapped s 6) d))) = taskN 7 f g s d) := by
  unfold AskShape at ht hu
  refine ⟨?_,?_⟩
  · intro h hh
    simp only [askContextCase,RC,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact wrapNonzero _ _ | exact wrapNotTwo _ _ | exact wrapTag _ _ | exact ht.1 | exact hu.1
  · intro es he
    simp [askContextCase,RC] at he
    subst es
    simp only [stepT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [wrapLeft,ht.2,hu.2]
    rfl

theorem replyGuard {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X] (t u f a k : X)
    (j : Nat) (hf : tagN f = Aperture.PRA.lit j) (ht : AskShape t f) (hu : AppShape u f a) :
    let s := wrapped (dbl k) 2
    let d := forkN (dbl k) (Aperture.PRA.lit 2)
    (∀ h ∈ (replyCase j).guards, LG.holdsModel (taskN 7 t u s d) h) ∧
    (∀ es ∈ (replyCase j).children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u s d))) =
      taskN 6 a Aperture.PRA.Z k Aperture.PRA.Z) := by
  dsimp only
  unfold AskShape at ht
  unfold AppShape at hu
  refine ⟨?_,?_⟩
  · intro h hh
    simp only [replyCase,RC,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact wrapNonzero _ _ | exact wrapNotTwo _ _ | exact wrapTag _ _ | exact ht.1 | exact hu.1 |
      exact ht.2.trans hu.2.1.symm | rw [wrapLeft] | rw [ht.2]; exact hf
  · intro es he
    simp [replyCase,RC] at he
    subst es
    simp only [churchT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [wrapLeft,halfEven,hu.2.2]
    rfl

theorem taskAskContext (t u f g : Q B) (ht : AskShape t f) (hu : AskShape u g) (h : TaskStep f g) :
    TaskStep t u := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨hg,hc⟩ := askContextGuard t u f g s d ht hu
  refine ⟨wrapped s 6,d,taskRule _ askContextCase (groupCase 7 (by simp) _ askContextMem) hg ?_⟩
  intro es he
  unfold childN
  rw [hc es he]
  exact h

theorem taskReply (t u f a k : Q B) (ht : AskShape t f) (hu : AppShape u f a) (hf : ValueN f)
    (h : ChurchTask k a) : TaskStep t u := by
  obtain ⟨j,hj,hf⟩ : ∃ j : Nat, (j=1 ∨ j=3) ∧ tagN f = Aperture.PRA.lit j :=
    hf.elim (fun h => ⟨1,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  obtain ⟨hg,hc⟩ := replyGuard t u f a k j hf ht hu
  refine ⟨wrapped (dbl k) 2,forkN (dbl k) (Aperture.PRA.lit 2),taskRule _ (replyCase j)
    (groupCase 7 (by simp) _ (replyMem j hj)) hg ?_⟩
  intro es he
  unfold childN
  rw [hc es he]
  exact h

#print axioms askTaskCases
#print axioms taskAskContext
#print axioms taskReply
end
end NativeLongAsk.FinitePlan.Numeric
