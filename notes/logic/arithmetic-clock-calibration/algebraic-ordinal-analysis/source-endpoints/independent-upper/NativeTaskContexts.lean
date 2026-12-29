import NativeInternalComp
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

section Shapes
variable {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X]
def AppShape (t f a : X) : Prop := tagN t = Aperture.PRA.lit 2 ∧ l t = f ∧ l (r t) = a
def AskShape (t f : X) : Prop := tagN t = Aperture.PRA.lit 5 ∧ l t = f
def appN (f a : X) := forkN f (forkN a (dbl (Aperture.PRA.lit 2)))
def askN (f : X) := forkN f (dbl (Aperture.PRA.lit 5))
def wrapped (c : X) (k : Nat) := forkN c (dbl (Aperture.PRA.lit k))

theorem appShape (f a : X) : AppShape (appN f a) f a := by
  unfold AppShape appN
  rw [binaryTag,leftFork,rightFork,leftFork]
  exact ⟨rfl,rfl,rfl⟩
theorem askShape (f : X) : AskShape (askN f) f := by
  unfold AskShape askN
  rw [unaryTag,leftFork]
  exact ⟨rfl,rfl⟩
theorem wrapTag (c : X) (k : Nat) : tagN (wrapped c k) = Aperture.PRA.lit k := by unfold wrapped; rw [unaryTag]
theorem wrapLeft (c : X) (k : Nat) : l (wrapped c k) = c := by unfold wrapped; rw [leftFork]
theorem wrapNonzero (c : X) (k : Nat) : wrapped c k ≠ Aperture.PRA.Z := by unfold wrapped; rw [forkN_eq]; exact Aperture.PRA.Equations.nz _
theorem wrapNotTwo (c : X) (k : Nat) : wrapped c k ≠ Aperture.PRA.lit 2 := by
  intro e
  have h : parity (wrapped c k) = Aperture.PRA.O := by unfold wrapped; rw [forkN_eq,parityOdd]
  have e₂ : parity (Aperture.PRA.lit 2 : X) = Aperture.PRA.Z := by
    rw [show (Aperture.PRA.lit 2 : X) = dbl (Aperture.PRA.S Aperture.PRA.Z) from by
      unfold dbl; rw [Aperture.PRA.addS,Aperture.PRA.addZ]; rfl,parityEven]
  rw [e,e₂] at h
  exact Aperture.PRA.Equations.nz _ h.symm

end Shapes

def SubTask (u b t : Q B) := TaskValid (taskN 3 b t u Aperture.PRA.Z)

theorem appCaseGeneric {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X]
    (R : X → Prop) (t f a u s d : X)
    (ht : tagN t = Aperture.PRA.lit 2 ∧ l t = f ∧ l (r t) = a)
    (c : LCase) (hc : c ∈ stepCases)
    (hg : ∀ g ∈ c.guards, LG.holdsModel (taskN 7 t u s d) g)
    (he : ∀ es ∈ c.children, R (packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u s d))))) :
    (tagN f = Aperture.PRA.lit 1 ∧ (tagN a = Aperture.PRA.lit 1 ∨ tagN a = Aperture.PRA.lit 3) ∧ R (taskN 3 (l (r f)) u a Aperture.PRA.Z)) ∨
    (∃ g s d, R (taskN 7 f g s d) ∧ (tagN u = Aperture.PRA.lit 2 ∧ l u = g ∧ l (r u) = a)) ∨
    ((tagN f = Aperture.PRA.lit 1 ∨ tagN f = Aperture.PRA.lit 3) ∧ ∃ b s d, R (taskN 7 a b s d) ∧ (tagN u = Aperture.PRA.lit 2 ∧ l u = f ∧ l (r u) = b)) := by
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
    have ht' : tagN t = Aperture.PRA.lit 5 := hg.2.2.2.2.1
    rw [ht.1] at ht'
    have eq := litInj ht'
    omega
  · have hsub := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at hsub
    task_guards
    have hval := hg.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.1,ht.2.2] at hsub
    rw [ht.2.1] at hg
    rw [ht.2.2] at hval
    exact .inl ⟨hg.2.2.2.1,.inl hval,hsub⟩
  · have hsub := he _ List.mem_cons_self
    simp only [tmSu,mk,List.map_cons,List.map_nil] at hsub
    task_guards
    have hval := hg.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.1,ht.2.2] at hsub
    rw [ht.2.1] at hg
    rw [ht.2.2] at hval
    exact .inl ⟨hg.2.2.2.1,.inr hval,hsub⟩
  · have hstep := he _ List.mem_cons_self
    simp only [stepT,mk,List.map_cons,List.map_nil] at hstep
    task_guards
    have harg := hg.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.1] at hstep
    rw [ht.2.2] at harg
    exact .inr (.inl ⟨l u,l s,d,hstep,hg.2.2.2.2.2.1,rfl,harg.symm⟩)
  · have hstep := he _ List.mem_cons_self
    simp only [stepT,mk,List.map_cons,List.map_nil] at hstep
    task_guards
    have hval := hg.2.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.2] at hstep
    rw [ht.2.1] at hval hg
    exact .inr (.inr ⟨.inl hval,l (r u),l s,d,hstep,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2.1.symm,rfl⟩)
  · have hstep := he _ List.mem_cons_self
    simp only [stepT,mk,List.map_cons,List.map_nil] at hstep
    task_guards
    have hval := hg.2.2.2.2.2.2.2 _ rfl
    task_guards
    rw [ht.2.2] at hstep
    rw [ht.2.1] at hval hg
    exact .inr (.inr ⟨.inr hval,l (r u),l s,d,hstep,hg.2.2.2.2.2.1,hg.2.2.2.2.2.2.1.symm,rfl⟩)

theorem appTaskCases (t f a u : Q B) (ht : AppShape t f a) (h : TaskStep t u) :
    (tagN f = Aperture.PRA.lit 1 ∧ ValueN a ∧ SubTask a (l (r f)) u) ∨
    (∃ g, TaskStep f g ∧ AppShape u g a) ∨
    (ValueN f ∧ ∃ b, TaskStep a b ∧ AppShape u f b) := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨c,hc,hg,he⟩ := taskStepInvert _ _ _ _ h
  rcases appCaseGeneric (TaskValid (B:=B)) t f a u s d ht c hc hg he with h|⟨g,s,d,h,shape⟩|⟨val,b,s,d,h,shape⟩
  · exact .inl h
  · exact .inr (.inl ⟨g,⟨s,d,h⟩,shape⟩)
  · exact .inr (.inr ⟨val,b,⟨s,d,h⟩,shape⟩)
#print axioms appCaseGeneric
#print axioms appTaskCases

def appLCase : LCase := RC
  [opEq 7,.ne sL zeroL,.ne sL (n 2),tagEq sL 3,tagEq aL 2,tagEq bL 2,.eq (.right aL) (.right bL)]
  [stepT (.left sL) (.left aL) (.left bL) dL]

def appRCase (k : Nat) : LCase := RC
  [opEq 7,.ne sL zeroL,.ne sL (n 2),tagEq sL 4,tagEq aL 2,tagEq bL 2,.eq (.left aL) (.left bL),tagEq (.left aL) k]
  [stepT (.left sL) (.right aL) (.right bL) dL]

theorem appLCaseMem : appLCase ∈ stepCases := by simp [appLCase,stepCases,tagEq]
theorem appRCaseMem (k : Nat) (hk : k=1 ∨ k=3) : appRCase k ∈ stepCases := by
  rcases hk with rfl|rfl <;> simp [appRCase,stepCases,tagEq]

theorem appLGuard {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X] (t u f g a s d : X)
    (ht : AppShape t f a) (hu : AppShape u g a) :
    (∀ h ∈ appLCase.guards, LG.holdsModel (taskN 7 t u (wrapped s 3) d) h) ∧
    (∀ es ∈ appLCase.children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u (wrapped s 3) d))) = taskN 7 f g s d) := by
  unfold AppShape at ht hu
  refine ⟨?_,?_⟩
  · intro h hh
    simp only [appLCase,RC,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact wrapNonzero _ _ | exact wrapNotTwo _ _ | exact wrapTag _ _ | exact ht.1 | exact hu.1 | exact ht.2.2.trans hu.2.2.symm
  · intro es he
    simp [appLCase,RC] at he
    subst es
    simp only [stepT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [wrapLeft,ht.2.1,hu.2.1]
    rfl

theorem appRGuard {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X] (t u f a b s d : X)
    (k : Nat) (hf : tagN f = Aperture.PRA.lit k) (ht : AppShape t f a) (hu : AppShape u f b) :
    (∀ h ∈ (appRCase k).guards, LG.holdsModel (taskN 7 t u (wrapped s 4) d) h) ∧
    (∀ es ∈ (appRCase k).children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 7 t u (wrapped s 4) d))) = taskN 7 a b s d) := by
  unfold AppShape at ht hu
  refine ⟨?_,?_⟩
  · intro h hh
    simp only [appRCase,RC,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact wrapNonzero _ _ | exact wrapNotTwo _ _ | exact wrapTag _ _ | exact ht.1 | exact hu.1 | exact ht.2.1.trans hu.2.1.symm | rw [ht.2.1]; exact hf
  · intro es he
    simp [appRCase,RC] at he
    subst es
    simp only [stepT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [wrapLeft,ht.2.2,hu.2.2]
    rfl

theorem taskAppL (t u f g a : Q B) (ht : AppShape t f a) (hu : AppShape u g a) (h : TaskStep f g) :
    TaskStep t u := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨hg,hc⟩ := appLGuard t u f g a s d ht hu
  refine ⟨wrapped s 3,d,taskRule _ appLCase (groupCase 7 (by simp) appLCase appLCaseMem) hg ?_⟩
  intro es he
  unfold childN
  rw [hc es he]
  exact h

theorem taskAppR (t u f a b : Q B) (hf : ValueN f) (ht : AppShape t f a) (hu : AppShape u f b) (h : TaskStep a b) :
    TaskStep t u := by
  obtain ⟨s,d,h⟩ := h
  obtain ⟨k,hk,hf⟩ : ∃ k : Nat, (k=1 ∨ k=3) ∧ tagN f = Aperture.PRA.lit k :=
    hf.elim (fun h => ⟨1,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  obtain ⟨hg,hc⟩ := appRGuard t u f a b s d k hf ht hu
  refine ⟨wrapped s 4,d,taskRule _ (appRCase k) (groupCase 7 (by simp) _ (appRCaseMem k hk)) hg ?_⟩
  intro es he
  unfold childN
  rw [hc es he]
  exact h

#print axioms taskAppL
#print axioms taskAppR
end
end NativeLongAsk.FinitePlan.Numeric
