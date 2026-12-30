import NativeAskComp
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def IterTask (k a : Q B) := TaskValid (taskN 5 a Aperture.PRA.Z k Aperture.PRA.Z)

section Generic
variable {X : Type} [Aperture.PRA.Ops X] [Aperture.PRA.Model X]

def varN (i : X) := forkN (dbl i) Aperture.PRA.Z
theorem varTag (i : X) : tagN (varN i) = Aperture.PRA.Z := by
  unfold varN
  have e : (Aperture.PRA.Z : X) = dbl Aperture.PRA.Z := by unfold dbl; rw [Aperture.PRA.addZ]
  rw [congrArg (forkN (dbl i)) e,unaryTag]
theorem varIndex (i : X) : half (l (varN i)) = i := by
  unfold varN
  rw [leftFork,halfEven]

def iterBaseCase : LCase := RC ([opEq 5,.eq sL zeroL]++ atVar aL zeroL) []
def iterNextCase : LCase := RC ([opEq 5,.ne sL zeroL,tagEq aL 2]++atVar (.left aL) (n 1)) [iterT (.pred sL) (.right aL)]
def churchTopCase : LCase := RC [opEq 6,tagEq aL 3,.eq (.left aL) (n 0),tagEq (.right aL) 1,
      .eq (.left (.right aL)) (n 275),tagEq (.right (.right aL)) 1,
      .eq (.left (.right (.right aL))) (n 1)] [iterT sL (.right (.right (.right aL)))]

theorem iterBaseGuard (a : X) (ht : tagN a = Aperture.PRA.Z) (hi : half (l a) = Aperture.PRA.Z) :
    ∀ g ∈ iterBaseCase.guards, LG.holdsModel (taskN 5 a Aperture.PRA.Z Aperture.PRA.Z Aperture.PRA.Z) g := by
  intro g hg
  simp [iterBaseCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl
  all_goals task_guards
  all_goals first | rfl | exact ht | exact hi

theorem iterNextGuard (k a u : X) (ht : tagN a = Aperture.PRA.lit 2)
    (hv : tagN (l a) = Aperture.PRA.Z) (hi : half (l (l a)) = Aperture.PRA.lit 1)
    (hu : l (r a) = u) :
    (∀ g ∈ iterNextCase.guards, LG.holdsModel (taskN 5 a Aperture.PRA.Z (Aperture.PRA.S k) Aperture.PRA.Z) g) ∧
    (∀ es ∈ iterNextCase.children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 5 a Aperture.PRA.Z (Aperture.PRA.S k) Aperture.PRA.Z))) =
      taskN 5 u Aperture.PRA.Z k Aperture.PRA.Z) := by
  refine ⟨?_,?_⟩
  · intro g hg
    simp [iterNextCase,RC,atVar] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | exact Aperture.PRA.Equations.nz _ | exact ht | exact hv | exact hi
  · intro es he
    simp [iterNextCase,RC] at he
    subst es
    simp only [iterT,mk,List.map_cons,List.map_nil]
    task_guards
    rw [Aperture.PRA.predS,hu]
    rfl

def numBody (u : X) :=
  forkN (Aperture.PRA.lit 275) (forkN (forkN (Aperture.PRA.lit 1) (forkN u (dbl (Aperture.PRA.lit 1)))) (dbl (Aperture.PRA.lit 1)))
def numN (u : X) := forkN Aperture.PRA.Z (forkN (numBody u) (dbl (Aperture.PRA.lit 3)))

theorem churchTopGuard (k u : X) :
    (∀ g ∈ churchTopCase.guards, LG.holdsModel (taskN 6 (numN u) Aperture.PRA.Z k Aperture.PRA.Z) g) ∧
    (∀ es ∈ churchTopCase.children, packN (es.map (fun e => Aperture.PRA.at1 e.compile (taskN 6 (numN u) Aperture.PRA.Z k Aperture.PRA.Z))) =
      taskN 5 u Aperture.PRA.Z k Aperture.PRA.Z) := by
  refine ⟨?_,?_⟩
  · intro g hg
    simp [churchTopCase,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals task_guards
    all_goals first | rfl | (simp only [numN,numBody,binaryTag,leftFork,rightFork] <;> rfl)
  · intro es he
    simp [churchTopCase,RC] at he
    subst es
    simp only [iterT,mk,List.map_cons,List.map_nil]
    task_guards
    simp only [numN,numBody,leftFork,rightFork]
    rfl

def iterBuildPR : PR 1 :=
  .recN (two forkPR .zero .zero)
    (two forkPR (two forkPR (numeralPR 2) .zero)
      (two forkPR (.proj 0) (numeralPR 4)))
def iterBuild (k : X) := Aperture.PRA.at1 iterBuildPR k

theorem iterBuildZero : iterBuild (Aperture.PRA.Z : X) = varN Aperture.PRA.Z := by
  unfold iterBuild Aperture.PRA.at1 iterBuildPR
  rw [Aperture.PRA.Equations.recZ,Aperture.PRA.twoE,Aperture.PRA.Equations.zero]
  unfold varN dbl forkN Aperture.PRA.at2
  rw [Aperture.PRA.addZ]

theorem iterBuildNext (k : X) : iterBuild (Aperture.PRA.S k) =
    appN (varN (Aperture.PRA.lit 1)) (iterBuild k) := by
  unfold iterBuild Aperture.PRA.at1 iterBuildPR
  rw [Aperture.PRA.Equations.recS,Aperture.PRA.twoE,Aperture.PRA.twoE,Aperture.PRA.twoE]
  simp only [numeralModel,Aperture.PRA.Equations.zero,Aperture.PRA.Equations.proj]
  unfold appN varN forkN Aperture.PRA.at2
  have e1 : dbl (Aperture.PRA.lit 1 : X) = Aperture.PRA.lit 2 := by
    unfold dbl; change Aperture.PRA.S Aperture.PRA.Z ⊕ₚ Aperture.PRA.S Aperture.PRA.Z = _
    rw [Aperture.PRA.addS,Aperture.PRA.addZ]; rfl
  have e2 : dbl (Aperture.PRA.lit 2 : X) = Aperture.PRA.lit 4 := by
    unfold dbl
    change Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z) ⊕ₚ Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z) = _
    rw [Aperture.PRA.addS,Aperture.PRA.addS,Aperture.PRA.addZ]; rfl
  rw [e1,e2]
  rfl

end Generic

theorem iterExists (k : Q B) : IterTask k (iterBuild k) := by
  let P (k : Q B) := IterTask k (iterBuild k)
  have hp : Predicate B P := by
    apply witnessTaskValid (root.next _)
    exact termTask 5 (root.next _) (termPRA1 iterBuildPR (Term.here B _))
      (Term.fixed (root.next _) Aperture.PRA.Z) (Term.here B _) (Term.fixed (root.next _) Aperture.PRA.Z)
  apply inductionQ hp
  · change IterTask 0 (iterBuild 0)
    rw [← praZero,iterBuildZero]
    refine taskRule _ iterBaseCase (groupCase 5 (by simp) _ (by simp [iterBaseCase,relGroup,churchCases,atVar])) (iterBaseGuard _ (varTag _) (varIndex _)) ?_
    intro es he
    simp [iterBaseCase,RC] at he
  · intro k ih
    change IterTask k (iterBuild k) at ih
    change IterTask (Numerics.S k) (iterBuild (Numerics.S k))
    rw [← praSucc,iterBuildNext]
    have shape := appShape (varN (Aperture.PRA.lit 1 : Q B)) (iterBuild k)
    have hv : tagN (l (appN (varN (Aperture.PRA.lit 1 : Q B)) (iterBuild k))) = Aperture.PRA.Z := by rw [shape.2.1,varTag]
    have hi : half (l (l (appN (varN (Aperture.PRA.lit 1 : Q B)) (iterBuild k)))) = Aperture.PRA.lit 1 := by rw [shape.2.1,varIndex]
    obtain ⟨hg,hc⟩ := iterNextGuard k _ _ shape.1 hv hi shape.2.2
    refine taskRule _ iterNextCase (groupCase 5 (by simp) _ (by simp [iterNextCase,relGroup,churchCases,atVar])) hg ?_
    intro es he
    unfold childN
    rw [hc es he]
    exact ih

/-- Every internal number, not just a standard Lean natural, supplies
a valid Church numeral relational task. -/
theorem churchExists (k : Q B) : ChurchTask k (numN (iterBuild k)) := by
  obtain ⟨hg,hc⟩ := churchTopGuard k (iterBuild k)
  refine taskRule _ churchTopCase (groupCase 6 (by simp) _ (by simp [churchTopCase,relGroup,churchCases])) hg ?_
  intro es he
  unfold childN
  rw [hc es he]
  exact iterExists k

#print axioms iterExists
#print axioms churchExists

theorem nonChurchTop (c : LCase) (hc : c ∈ relCases) :
    c = churchTopCase ∨ ∃ k ∈ [0,1,2,3,4,5,7], opEq k ∈ c.guards := by
  rcases nonstepOp c hc with hs|⟨k,hk,hg⟩
  · right
    simp [stepCases] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨7,by simp,by simp [RC]⟩
  · rcases (List.mem_cons.mp hk) with e|hm
    · exact .inr ⟨k,by simp [e],hg⟩
    · by_cases e : k = 6
      · subst k
        simp only [relCases,List.mem_append] at hc
        rcases hc with ((((((hc|hc)|hc)|hc)|hc)|hc)|hc)
        · exact .inr ⟨0,by simp,by
            simp [tyShiftCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]⟩
        · exact .inr ⟨1,by simp,by
            simp [tySubCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]⟩
        · exact .inr ⟨2,by simp,by
            simp [tmShiftCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]⟩
        · exact .inr ⟨3,by simp,by
            simp [tmSubCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]⟩
        · exact .inr ⟨4,by simp,by
            simp [tmTySubCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC,matching]⟩
        · simp [churchCases] at hc
          rcases hc with rfl|rfl|rfl
          · exact .inr ⟨5,by simp,by simp [RC]⟩
          · exact .inr ⟨5,by simp,by simp [RC]⟩
          · exact .inl rfl
        · exact .inr ⟨7,by simp,by
            simp [stepCases] at hc
            rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RC]⟩
      · exact .inr ⟨k,by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all, hg⟩

theorem churchValue (k a : Q B) (h : ChurchTask k a) : ValueN a := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  rcases nonChurchTop c hc with e|⟨j,hj,h⟩
  · subst c
    have e := hg (tagEq aL 3) (by simp [churchTopCase,RC])
    task_guards
    exact .inr e
  · have e := hg _ h
    task_guards
    have eq := litInj e
    subst j
    simp at hj

theorem witnessAskShape {Y : Type} {a : Y → Assign.Map} {t f : Y → Q B}
    (rich : Rich a) (tt : Term a t) (tf : Term a f) :
    Form B.table a (fun y => AskShape (t y) (f y)) :=
  Form.conj (same (termPRA1 (tagPR (.proj 0)) tt) (Term.fixed rich (Aperture.PRA.lit 5)))
    (same (termPRA1 leftPR tt) tf)

def AskedN (D : Nat) (f : Q B) := ∀ t, AskShape t f → CompN D t

theorem witnessAsked {Y : Type} {a : Y → Assign.Map} {D : Y → Nat} {f : Y → Q B}
    (rich : Rich a) (d : Atom a (.set .nat) D) (tf : Term a f) :
    Form B.table a (fun y => AskedN (D y) (f y)) := by
  apply allQ
  apply Form.arr
  · exact witnessAskShape (fun t n => (rich t n).old) (Term.here B _) tf.old
  · exact witnessComp (fun t n => (rich t n).old) d.old (Term.here B _)

/-- Internal ask rule: the only remaining hypothesis is the logical
candidate property for every Church numeral task, not a termination
premise for the ask, its receipts, or its reply stream. -/
theorem compAskInternal (C D E : Nat)
    (hE : ∀ f : Q B, setMem B E f ↔ ArrN C D f)
    (hC : ∀ k a : Q B, ChurchTask k a → setMem B C a)
    (f : Q B) (hf : CompN E f) : AskedN D f := by
  apply compInductN E (fun f : Q B => AskedN D f) _ _ _ f hf
  · exact witnessAsked (root.next _) (Atom.fixed (.set .nat) D).old (Term.here B _)
  · intro f hv hm t ht
    have ha := (hE f).mp hm
    apply compStepN D t
    · let k : Q B := Aperture.PRA.Z
      let a := numN (iterBuild k)
      exact ⟨appN f a,taskReply t _ f a k ht (appShape _ _) hv (churchExists k)⟩
    · intro u hu
      rcases askTaskCases t f u ht hu with ⟨_,a,k,hch,hshape⟩|⟨g,hg,_⟩
      · exact ha.2 a (churchValue k a hch) (hC k a hch) u hshape
      · exact False.elim (valueNoTaskStep f hv g hg)
  · intro f hs ih t ht
    obtain ⟨g,hg⟩ := hs
    have hnv : ¬ ValueN f := fun he => valueNoTaskStep f he g hg
    apply compStepN D t
    · exact ⟨askN g,taskAskContext t _ f g ht (askShape g) hg⟩
    · intro u hu
      rcases askTaskCases t f u ht hu with ⟨hv,_⟩|⟨g,hg,hshape⟩
      · exact False.elim (hnv hv)
      · exact ih g hg u hshape

#print axioms churchValue
#print axioms compAskInternal
end
end NativeLongAsk.FinitePlan.Numeric
