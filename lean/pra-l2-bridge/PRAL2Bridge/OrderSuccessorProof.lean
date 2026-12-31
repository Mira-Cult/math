import PRAL2Bridge.OrderSuccessor
import L2Logic.CodedACA0

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation LogicCommon.Hilbert
open scoped Classical
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def firstVar : Nat := bound (Fin.elim0 : Fin 0→Term) .zero
def nextVar (a : Term) : Nat := bound (Fin.cases a Fin.elim0) .zero

theorem wAppend {p q : L2.Form} (d : D T Γ p) : D T (Γ++[q]) p :=
  weaken d (fun _ h=>List.mem_append_left _ h)

theorem earlierIntro (p : PR 2) (X : Nat) (a : Term)
    (fresh : ∀ f∈Γ,nextVar a∉f.freeNumVars)
    (d : D T (Γ++[rel p (.var (nextVar a)) a]) (.mem (.var (nextVar a)) X)) :
    D T Γ (earlierF p X a) := by
  apply allCompileIntro
  · exact fresh
  · apply introImp
    exact (memCompileValue (.proj 0) (pairTerms (.var (nextVar a)) a) X (.var (nextVar a)) (eqRefl _)).mpr d

theorem progressIntro (p : PR 2) (X : Nat)
    (fresh : ∀ f∈Γ,firstVar∉f.freeNumVars)
    (d : D T (Γ++[earlierF p X (.var firstVar)]) (.mem (.var firstVar) X)) :
    D T Γ (progF p X) := by
  apply allCompileIntro
  · exact fresh
  · apply introImp
    exact (memRelRead X _).mpr d

theorem universalMemIntro (X : Nat)
    (fresh : ∀ f∈Γ,firstVar∉f.freeNumVars)
    (d : D T Γ (.mem (.var firstVar) X)) : D T Γ (allMemF X) :=
  allCompileIntro _ _ fresh ((memRelRead X _).mpr d)

theorem earlierScope (p : PR 2) (X : Nat) (a : Term) :
    ∀ x∈(earlierF p X a).freeNumVars,x∈a.vars := by
  intro x h
  let ts : Fin 1→Term := Fin.cases a Fin.elim0
  change x∈((earlier p X).compile ts).freeNumVars at h
  obtain ⟨i,hi⟩:=compile_numScope (earlier p X) ts x h
  have e : i=0 := Subsingleton.elim _ _
  subst i
  exact hi

theorem relScope (p : PR 2) (a b : Term) :
    ∀ x∈(rel p a b).freeNumVars,x∈a.vars ∨ x∈b.vars := by
  intro x h
  rcases compileScope p (pairTerms a b) (.num 1) x h with h|⟨i,hi⟩
  · simp [Term.num,Term.vars] at h
  · revert hi
    refine Fin.cases (fun h=>Or.inl h) (fun j=>?_ ) i
    exact Fin.cases (fun h=>Or.inr h) (fun z=>Fin.elim0 z) j

theorem relEqFirst (p : PR 2) {a b c : Term} (eq : D T Γ (.eq a b))
    (d : D T Γ (rel p a c)) : D T Γ (rel p b c) := by
  have h := graphEqAt p (pairTerms a c) (.num 1) 0 eq d
  have e : replaceAt (pairTerms a c) 0 b=pairTerms b c := by
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
  rwa [e] at h

def compF : L2.Form :=
  .all0 firstVar (.iff (.mem (.var firstVar) 1) (.mem (.succ (.var firstVar)) 0))

theorem compClosed : compF.freeNumVars=[] := by
  simp [compF,L2.Form.iff,L2.Form.and,L2.Form.freeNumVars,Term.vars]

theorem compElim (d : D T Γ compF) (a : Term) :
    D T Γ (.iff (.mem a 1) (.mem (.succ a) 0)) := by
  have h:=all0Elim d a (by trivial)
  simpa [L2.Form.iff,L2.Form.and,L2.Form.subst0,Term.subst] using h

theorem shiftedMem (comp : D T Γ compF) (a : Term) (d : D T Γ (.mem a 1)) :
    D T Γ (.mem (.succ a) 0) :=
  mp ((under T Γ).iff_mp (compElim comp a)) d

theorem unshiftedMem (comp : D T Γ compF) (a : Term) (d : D T Γ (.mem (.succ a) 0)) :
    D T Γ (.mem a 1) :=
  mp ((under T Γ).iff_mpr (compElim comp a)) d

theorem fromImpossibleEdge (p : PR 2) (a : Term) (q : L2.Form)
    (d : D T Γ (rel (addTop p) .zero a)) : D T Γ q := by
  have neg : D T Γ (.neg (.eq (.num 1) .zero)):=lift (.ax (.pa1 .zero))
  exact mp (mp ((under T Γ).ex_falso _ _) neg) (eqSymm (addTopRelZero p a d))

/-- Given the positive-part induction hypothesis, every predecessor of
x+1 in the extended order belongs to the original set. All witnesses
are ordinary arithmetic variables. -/
theorem shiftedEarlier (p : PR 2) (closed : ∀ f∈Γ,f.freeNumVars=[])
    (comp : D T Γ compF) (x : Nat) :
    D T (Γ++[earlierF p 1 (.var x)]) (earlierF (addTop p) 0 (.succ (.var x))) := by
  let A:=earlierF p 1 (.var x)
  let a:=Term.succ (.var x)
  let y:=nextVar a
  let E:=rel (addTop p) (.var y) a
  let Δ:=Γ++[A,E]
  have xy : x<y := by
    change x < bound (Fin.cases a Fin.elim0 : Fin 1→Term) .zero
    apply boundArg _ _ (0 : Fin 1)
    exact by simp [a,Term.vars]
  apply earlierIntro
  · intro f hf
    rcases List.mem_append.mp hf with hΓ|hA
    · simp [closed f hΓ]
    · have eq : f=A:=by simpa using hA
      subst f
      intro hy
      have :=earlierScope p 1 (.var x) y hy
      simp [Term.vars] at this
      omega
  · suffices goal : D T Δ (.mem (.var y) 0) by
      simpa only [Δ,A,E,y,a,List.append_assoc,List.singleton_append] using goal
    let z:=y+1
    let M:=L2.Form.mem (.var y) 0
    let Z:=L2.Form.eq (.var y) .zero
    let W:=L2.Form.eq (.var y) (.succ (.var z))
    have d : D T Δ E:=hyp (by simp [Δ])
    have ext : ∀ f∈Γ,f∈Δ:=fun _ h=>List.mem_append_left _ h
    have c : D T Δ compF:=weaken comp ext
    have e : D T Δ A:=hyp (by simp [Δ])
    have zFresh : ∀ f∈Δ,z∉f.freeNumVars := by
      intro f hf hz
      rcases List.mem_append.mp hf with hΓ|hRest
      · rw [closed f hΓ] at hz; contradiction
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hRest
        rcases hRest with rfl|rfl
        · have :=earlierScope p 1 (.var x) z hz
          simp [Term.vars] at this
          omega
        · have :=relScope (addTop p) (.var y) a z hz
          simp [a,Term.vars] at this
          omega
    have branch0 : D T (Δ++[Z]) M := by
      have eq : D T (Δ++[Z]) Z:=hyp (by simp)
      exact fromImpossibleEdge p a M (relEqFirst _ eq (wAppend d))
    have branchS : D T (Δ++[W]) M := by
      have eq : D T (Δ++[W]) W:=hyp (by simp)
      have ee := relEqFirst (addTop p) eq (wAppend d)
      have rr := (addTopRelSucc p (.var z) (.var x)).mp ee
      have m := earlierElim (wAppend e) rr
      exact memEq 0 (eqSymm eq) (shiftedMem (wAppend c) (.var z) m)
    have branch1 : D T (Δ++[.ex0 z W]) M := by
      apply ex0Elim (x:=z) (p:=W) (hyp (p:=.ex0 z W) (by simp))
      · exact weaken branchS (by intro f hf; rcases List.mem_append.mp hf with h|h; exact List.mem_append_left _ (List.mem_append_left _ h); exact List.mem_append_right _ h)
      · intro f hf
        rcases List.mem_append.mp hf with h|h
        · exact zFresh f h
        · have eq:f=.ex0 z W:=by simpa using h
          subst f
          simp [W,L2.Form.ex0,L2.Form.freeNumVars,Term.vars]
      · simp [M,Term.vars,L2.Form.freeNumVars,z]
    have cases := natCases (T:=T) (Γ:=Δ) (.var y) z (by simp [z,Term.vars])
    exact mp ((under T Δ).or_elim (introImp branch0) (introImp branch1)) cases

#print axioms shiftedEarlier
theorem shiftedProgress (p : PR 2) (closed : ∀ f∈Γ,f.freeNumVars=[])
    (comp : D T Γ compF) (given : D T Γ (progF (addTop p) 0)) :
    D T Γ (progF p 1) := by
  apply progressIntro
  · intro f hf; simp [closed f hf]
  · exact unshiftedMem (wAppend comp) (.var firstVar)
      (progressElim (wAppend given) (shiftedEarlier p closed comp firstVar))

theorem numericCasesElim (a : Term) (z : Nat) (hz : z∉a.vars) (M : L2.Form)
    (fresh : ∀ f∈Γ,z∉f.freeNumVars) (freshM : z∉M.freeNumVars)
    (base : D T (Γ++[.eq a .zero]) M)
    (step : D T (Γ++[.eq a (.succ (.var z))]) M) :
    D T Γ M := by
  let W:=L2.Form.eq a (.succ (.var z))
  have next : D T (Γ++[.ex0 z W]) M := by
    apply ex0Elim (x:=z) (p:=W) (hyp (p:=.ex0 z W) (by simp))
    · exact weaken step (by
        intro f hf
        rcases List.mem_append.mp hf with h|h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h)
    · intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fresh f h
      · have e:f=.ex0 z W:=by simpa using h
        subst f
        simp [W,L2.Form.ex0,L2.Form.freeNumVars,Term.vars]
    · exact freshM
  exact mp ((under T Γ).or_elim (introImp base) (introImp next)) (natCases a z hz)

/-- The new greatest point belongs to a progressive set once all
positive codes belong to it. -/
theorem greatestMember (p : PR 2) (closed : ∀ f∈Γ,f.freeNumVars=[])
    (comp : D T Γ compF) (given : D T Γ (progF (addTop p) 0))
    (allSmall : D T Γ (allMemF 1)) : D T Γ (.mem .zero 0) := by
  apply progressElim given
  apply earlierIntro
  · intro f hf; simp [closed f hf]
  · let y:=nextVar .zero
    let z:=y+1
    let E:=rel (addTop p) (.var y) .zero
    let Δ:=Γ++[E]
    change D T Δ (.mem (.var y) 0)
    apply numericCasesElim (.var y) z (by simp [z,Term.vars])
    · intro f hf h
      rcases List.mem_append.mp hf with hh|hh
      · rw [closed f hh] at h; contradiction
      · have e:f=E:=by simpa using hh
        subst f
        have q:=relScope (addTop p) (.var y) .zero z h
        simp [z,Term.vars] at q
    · simp [z,Term.vars,L2.Form.freeNumVars]
    · have eq : D T (Δ++[.eq (.var y) .zero]) (.eq (.var y) .zero):=hyp (by simp)
      have d : D T Δ E:=hyp (by simp [Δ])
      exact fromImpossibleEdge p .zero _ (relEqFirst _ eq (wAppend d))
    · have eq : D T (Δ++[.eq (.var y) (.succ (.var z))]) (.eq (.var y) (.succ (.var z))) := hyp (by simp)
      exact memEq 0 (eqSymm eq) (shiftedMem (wAppend (wAppend comp)) (.var z)
        (universalMemElim (wAppend (wAppend allSmall)) (.var z)))

theorem allExtended (p : PR 2) (closed : ∀ f∈Γ,f.freeNumVars=[])
    (comp : D T Γ compF) (given : D T Γ (progF (addTop p) 0))
    (allSmall : D T Γ (allMemF 1)) : D T Γ (allMemF 0) := by
  apply universalMemIntro
  · intro f hf; simp [closed f hf]
  · let x:=firstVar
    let z:=x+1
    apply numericCasesElim (.var x) z (by simp [z,Term.vars])
    · intro f hf; simp [closed f hf]
    · simp [z,x,L2.Form.freeNumVars,Term.vars]
    · have eq : D T (Γ++[.eq (.var x) .zero]) (.eq (.var x) .zero):=hyp (by simp)
      exact memEq 0 (eqSymm eq) (wAppend (greatestMember p closed comp given allSmall))
    · have eq : D T (Γ++[.eq (.var x) (.succ (.var z))]) (.eq (.var x) (.succ (.var z))):=hyp (by simp)
      exact memEq 0 (eqSymm eq) (shiftedMem (wAppend comp) (.var z) (universalMemElim (wAppend allSmall) (.var z)))

theorem shiftComprehension : D T Γ (.ex1 1 compF) := by
  let a:=L2.Form.mem (.succ (.var firstVar)) 0
  exact lift (.ax (.arithComp firstVar 1 a trivial (by simp [a,L2.Form.freeSetVars])))

theorem progSetVars (p : PR 2) (X : Nat) : ∀ Y∈(progF p X).freeSetVars,Y=X := by
  intro Y h
  simpa [progF,progressive,earlier,memRel,Relation.compile,L2.Form.ex0,L2.Form.and,L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil] using h

theorem allMemSetVars (X : Nat) : ∀ Y∈(allMemF X).freeSetVars,Y=X := by
  intro Y h
  simpa [allMemF,universalMem,memRel,Relation.compile,L2.Form.ex0,L2.Form.and,L2.Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil] using h

theorem wfSetClosed (p : PR 2) : (wfF p).freeSetVars=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Y h
  simp only [wfF,L2.Form.freeSetVars,List.mem_filter,List.mem_append,bne_iff_ne] at h
  exact h.2 (h.1.elim (progSetVars p 0 Y) (allMemSetVars 0 Y))

/-- Actual ACA0 proof of preservation of the explicit successor
comparison. The formula is the usual transfinite-induction schema
quantified over all sets, with the existing PA PR-graph compiler. -/
theorem addTopPreservesWF (p : PR 2) : L2Logic.ACA0.Derives T (.imp (wfF p) (wfF (addTop p))) := by
  change D T [] (.imp (wfF p) (wfF (addTop p)))
  apply introImp
  apply gen1
  · apply introImp
    let Γ : List L2.Form := [wfF p,progF (addTop p) 0]
    let Δ := Γ++[compF]
    have close : ∀ f∈Δ,f.freeNumVars=[] := by
      intro f hf
      simp only [Δ,Γ,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl
      · exact wfClosed _
      · exact progressClosed _ _
      · exact compClosed
    have wp : D T Δ (wfF p) := hyp (by simp [Δ,Γ])
    have hp : D T Δ (progF (addTop p) 0) := hyp (by simp [Δ,Γ])
    have cp : D T Δ compF := hyp (by simp [Δ])
    have w := wfElim p 1 wp
    have allSmall := mp w (shiftedProgress p close cp hp)
    have d : D T Δ (allMemF 0):=allExtended p close cp hp allSmall
    apply ex1Elim (shiftComprehension (T:=T) (Γ:=Γ)) d
    · intro f hf
      simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl
      · simp [wfSetClosed]
      · intro h; exact Nat.one_ne_zero (progSetVars _ _ _ h)
    · intro h; exact Nat.one_ne_zero (allMemSetVars _ _ h)
  · intro f hf
    have e:f=wfF p:=by simpa using hf
    subst f
    simp [wfSetClosed]

#print axioms shiftedProgress
#print axioms greatestMember
#print axioms allExtended
#print axioms addTopPreservesWF

end L2Logic.ACA0.PRWellFoundedness
