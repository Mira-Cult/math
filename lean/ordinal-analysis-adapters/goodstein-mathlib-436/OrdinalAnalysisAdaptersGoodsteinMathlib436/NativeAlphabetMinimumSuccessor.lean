import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinContradiction
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetDescending
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetSetRename
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetScope

/-! Actual object-ACA0 successor well-ordering argument for the
original alphabet domain and raw comparison. No external well-order
or semantic soundness assumption enters the proof. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem badBoundExistsFromNoLeast (j:Term)(j0:0∉j.vars)(j1:1∉j.vars)
    (fresh1:∀ f∈Γ,1∉f.freeNumVars)
    (ne:D T Γ (alphabetNonempty 1 (.succ j)))(no:D T Γ (.neg (alphabetLeast 1 (.succ j)))):
    D T Γ (badBoundExists 1 j):=by
  have desc:=noLeastDescends 1 (.succ j) j0 j1 fresh1 no
  change D T Γ (.ex0 0 (alphabetMember 1 (.succ j) (.var 0))) at ne
  apply withExistsFreshShadow ne []
  intro a _ _ _ ha
  let Δ:=Γ++[(alphabetMember 1 (.succ j) (.var 0)).subst0 0 (.var a)]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have p:D T Δ ((alphabetMember 1 (.succ j) (.var 0)).subst0 0 (.var a)):=hyp (by simp [Δ])
  have mem:=(alphabetMemberSubst 1 0 a (.succ j) j0 (safeVarOfNoBind _ _ _ ha)).mp p
  exact initialBadBoundFromDescent 1 j (.var a) mem
    (fun Ξ b ex2 mb=>descendingRead 1 b (.succ j) (weaken desc (fun f h=>ex2 f (ext f h))) mb)

theorem badBoundContradiction (j:Term)(goal:L2Logic.L2.Form)
    (j0:0∉j.vars)(j1:1∉j.vars)
    (fresh1:∀ f∈Γ,1∉f.freeNumVars)(freshSet:∀ f∈Γ,0∉f.freeSetVars)
    (goalSet:0∉goal.freeSetVars)
    (min:D T Γ (alphabetMinimum j))(ne:D T Γ (badBoundExists 1 j)):D T Γ goal:=by
  apply withLeastBadBound j goal j0 j1 fresh1 freshSet goalSet min ne
  intro Δ x y xj y1 ext bd pref spec
  let e:=Term.var y
  have d:=((badBoundRead 1 e j).mp bd).2
  apply existsCompileElimFresh (Relation.ex (badRel 1)) (v2 e j) goal d []
  intro k _ _ _ _
  let Ξ:=Δ++[(Relation.ex (badRel 1)).compile (args3 (.var k) e j)]
  have ex2:∀ h∈Δ,h∈Ξ:=fun h hh=>List.mem_append_left _ hh
  have ek:D T Ξ ((Relation.ex (badRel 1)).compile (args3 (.var k) e j)):=hyp (by simp [Ξ])
  apply existsCompileElimFresh (badRel 1) (args3 (.var k) e j) goal ek []
  intro p _ _ _ _
  let Ω:=Ξ++[badFormula 1 (.var p) (.var k) e j]
  have ex3:∀ h∈Ξ,h∈Ω:=fun h hh=>List.mem_append_left _ hh
  have ex4:∀ h∈Δ,h∈Ω:=fun h hh=>ex3 h (ex2 h hh)
  have bad:D T Ω (badFormula 1 (.var p) (.var k) e j):=hyp (by simp [Ω])
  let mc:MinimalClassFrame T Ω j (.var p) (.var k) x y:=
    ⟨xj,j1,y1,weaken spec ex4,weaken pref ex4,bad⟩
  exact minimalBadClassContradiction j (.var p) (.var k) x y mc goal

theorem alphabetMinimumSuccessorAt (j:Term)(j0:0∉j.vars)(j1:1∉j.vars):
    D T [] (.imp (alphabetMinimum j) (alphabetMinimum (.succ j))):=by
  apply introImp
  let Γ0:List L2Logic.L2.Form:=[alphabetMinimum j]
  have min:D T Γ0 (alphabetMinimum j):=hyp (by simp [Γ0])
  apply alphabetMinimumFromSet 1 (.succ j)
  · apply gen1 _ (by
      intro f h;have e:f=alphabetMinimum j:=by simpa [Γ0] using h
      subst f;rw [alphabetMinimumSetClosed];simp)
    apply introImp
    let Γ1:=Γ0++[alphabetNonempty 1 (.succ j)]
    have ne:D T Γ1 (alphabetNonempty 1 (.succ j)):=hyp (by simp [Γ1])
    let goal:=alphabetLeast 1 (.succ j)
    apply mp ((under T Γ1).clavius goal)
    apply introImp
    let Γ2:=Γ1++[.neg goal]
    have ex1:∀ f∈Γ0,f∈Γ1:=fun f h=>List.mem_append_left _ h
    have ex2:∀ f∈Γ1,f∈Γ2:=fun f h=>List.mem_append_left _ h
    have fr1:∀ f∈Γ2,1∉f.freeNumVars:=by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · rcases List.mem_append.mp hf with hf|hf
        · have e:f=alphabetMinimum j:=by simpa [Γ0] using hf
          subst f;exact alphabetMinimumFresh1 j j1
        · have e:f=alphabetNonempty 1 (.succ j):=by simpa using hf
          subst f;exact alphabetNonemptyFresh1 1 (.succ j) j1
      · have e:f=.neg goal:=by simpa using hf
        subst f;exact alphabetLeastFresh1 1 (.succ j) j1
    have fr0:∀ f∈Γ2,0∉f.freeSetVars:=by
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · rcases List.mem_append.mp hf with hf|hf
        · have e:f=alphabetMinimum j:=by simpa [Γ0] using hf
          subst f;rw [alphabetMinimumSetClosed];simp
        · have e:f=alphabetNonempty 1 (.succ j):=by simpa using hf
          subst f;rw [alphabetNonemptySetScope];decide
      · have e:f=.neg goal:=by simpa using hf
        subst f;change 0∉goal.freeSetVars
        change 0∉(alphabetLeast 1 (.succ j)).freeSetVars
        rw [alphabetLeastSetScope];decide
    have fg:0∉goal.freeSetVars:=by
      change 0∉(alphabetLeast 1 (.succ j)).freeSetVars
      rw [alphabetLeastSetScope];decide
    have no:D T Γ2 (.neg goal):=hyp (by simp [Γ2])
    have bad:=badBoundExistsFromNoLeast j j0 j1 fr1 (weaken ne ex2) no
    exact badBoundContradiction j goal j0 j1 fr1 fr0 fg
      (weaken min (fun f h=>ex2 f (ex1 f h))) bad
  · intro f h
    have e:f=alphabetMinimum j:=by simpa [Γ0] using h
    subst f;rw [alphabetMinimumSetClosed];simp

theorem alphabetMinimumSuccessor : L2Logic.ACA0.Derives T
    (.all0 2 (.imp (alphabetMinimum (.var 2)) (alphabetMinimum (.succ (.var 2))))):=
  gen0 (alphabetMinimumSuccessorAt (.var 2) (by decide) (by decide)) (by simp)

#print axioms alphabetMinimumSuccessorAt
#print axioms alphabetMinimumSuccessor
end OrdinalProperties.Goodstein.Coded
