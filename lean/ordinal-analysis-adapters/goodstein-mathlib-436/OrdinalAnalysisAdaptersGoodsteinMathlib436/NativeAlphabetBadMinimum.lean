import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadBoundSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastEliminate
import L2LogicMathlib436.ModelOpening
import L2Logic.RelationFiberScope

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def badBoundArgs (j:Term):Fin 1→Term:=fun _=>j
theorem badBoundArgsCons (a j:Term):Fin.cases a (badBoundArgs j)=v2 a j:=by
  funext i;exact Fin.cases rfl (fun k=>Fin.cases rfl (fun t=>Fin.elim0 t) k) i

theorem badBoundFiberFresh (j:Term)(x:Nat):
    0∉((badBoundRel 1).compile (Fin.cases (.var x) (badBoundArgs j))).freeSetVars:=by
  rw [Relation.compile_setVars]
  simp [badBoundRel,badRel,belowRel,classRel,Relation.and,Relation.ex,Relation.setVars]

def badBoundFiberBody (j:Term)(x:Nat):L2Logic.L2.Form:=
  .iff (.mem (.var x) 0) ((badBoundRel 1).compile (Fin.cases (.var x) (badBoundArgs j)))

theorem badBoundFiberNumFresh1 (j:Term)(x:Nat)(j1:1∉j.vars):
    1∉(relationFiberSpec (badBoundRel 1) (badBoundArgs j) 0 x).freeNumVars:=
  relationFiberFreshNumber (badBoundRel 1) (badBoundArgs j) 0 x 1 (fun _=>j1)

theorem withLeastRelationInAlphabet (r:Relation 2)(j:Term)(goal:L2Logic.L2.Form)
    (j0:0∉j.vars)(j1:1∉j.vars)
    (fresh1:∀ f∈Γ,1∉f.freeNumVars)(freshSet:∀ f∈Γ,0∉f.freeSetVars)
    (goalSet:0∉goal.freeSetVars)
    (fiberFresh:∀ x,0∉(r.compile (Fin.cases (.var x) (badBoundArgs j))).freeSetVars)
    (domainRead:∀ Δ z,D T Δ (r.compile (Fin.cases (.var z) (badBoundArgs j)))→
      D T Δ (graph domainCode (v2 j (.var z)) (.num 1)))
    (min:D T Γ (alphabetMinimum j))
    (ne:D T Γ ((Relation.ex r).compile (badBoundArgs j)))
    (branch:∀ Δ x y,
      x∉j.vars→y≠1→(∀ f∈Γ,f∈Δ)→
      D T Δ (r.compile (Fin.cases (.var y) (badBoundArgs j)))→
      D T Δ (alphabetPrefix 0 j (.var y) 1)→
      D T Δ (relationFiberSpec r (badBoundArgs j) 0 x)→D T Δ goal):
    D T Γ goal:=by
  let ts:=badBoundArgs j
  let fiberBody (x:Nat):L2Logic.L2.Form:=.iff (.mem (.var x) 0) (r.compile (Fin.cases (.var x) ts))
  let x:=freshVar j.vars
  have xj:x∉j.vars:=freshVar_not_mem _
  let B:=relationFiberSpec r ts 0 x
  have d:D T Γ (.ex1 0 B):=relationFiberDerives r ts 0 x (fiberFresh x)
  refine ex1Elim (p:=B) d ?_ freshSet goalSet
  let Δ:=Γ++[B]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have spec:D T Δ B:=hyp (by simp [Δ])
  have fr:∀ f∈Δ,1∉f.freeNumVars:=by
    intro f h
    rcases List.mem_append.mp h with h|h
    · exact fresh1 f h
    · have eq:f=B:=by simpa using h
      subst f
      exact relationFiberFreshNumber r ts 0 x 1 (fun _=>j1)
  let avoid:=boundNums (fiberBody x)++boundNums (alphabetMember 0 j (.var 0))
  have nonempty:D T Δ (alphabetNonempty 0 j):=by
    apply existsCompileElimFresh r ts _ (weaken ne ext) avoid
    intro z hz _ _ _
    let Ξ:=Δ++[r.compile (Fin.cases (.var z) ts)]
    have ex2:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
    have a:D T Ξ (r.compile (Fin.cases (.var z) ts)):=hyp (by simp [Ξ])
    have zs:z∉boundNums (fiberBody x):=fun h=>hz (by simp [avoid,h])
    have mem: D T Ξ (.mem (.var z) 0):=(relationFiberAtVar r ts 0 x z (weaken spec ex2) (fun _=>xj) zs).mpr a
    exact alphabetNonemptyIntro 0 j z j0
      (safeVarOfNoBind 0 z (alphabetMember 0 j (.var 0)) (fun h=>hz (by simp [avoid,h])))
      ((under T Ξ).and_intro mem (domainRead Ξ z a))
  apply withLeastAlphabet j goal (boundNums (fiberBody x)) j0 j1 fr (weaken min ext) nonempty
  intro Θ y ay y1 ex3 member pref
  have spec':D T Θ B:=weaken spec ex3
  have m:D T Θ (.mem (.var y) 0):=mp ((under T Θ).and_left _ _) member
  have bd: D T Θ (r.compile (Fin.cases (.var y) ts)):=(relationFiberAtVar r ts 0 x y spec' (fun _=>xj) ay).mp m
  exact branch Θ x y xj y1 (fun p h=>ex3 p (ext p h)) bd pref spec'

theorem withLeastBadBound (j:Term)(goal:L2Logic.L2.Form)
    (j0:0∉j.vars)(j1:1∉j.vars)
    (fresh1:∀ f∈Γ,1∉f.freeNumVars)(freshSet:∀ f∈Γ,0∉f.freeSetVars)
    (goalSet:0∉goal.freeSetVars)
    (min:D T Γ (alphabetMinimum j))
    (ne:D T Γ ((Relation.ex (badBoundRel 1)).compile (badBoundArgs j)))
    (branch:∀ Δ x y,
      x∉j.vars→y≠1→(∀ f∈Γ,f∈Δ)→
      D T Δ (badBoundFormula 1 (.var y) j)→
      D T Δ (alphabetPrefix 0 j (.var y) 1)→
      D T Δ (relationFiberSpec (badBoundRel 1) (badBoundArgs j) 0 x)→D T Δ goal):
    D T Γ goal:=by
  refine withLeastRelationInAlphabet (badBoundRel 1) j goal j0 j1 fresh1 freshSet goalSet
    (badBoundFiberFresh j) ?_ min ne ?_
  · intro Δ x h
    rw [badBoundArgsCons] at h
    exact ((badBoundRead 1 (.var x) j).mp h).1
  · intro Δ x y xj y1 ext bd pref spec
    rw [badBoundArgsCons] at bd
    exact branch Δ x y xj y1 ext bd pref spec

#print axioms withLeastRelationInAlphabet
#print axioms withLeastBadBound
end OrdinalProperties.Goodstein.Coded
