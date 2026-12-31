import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeMarkerRange
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetFixedSubstitution
import L2Logic.ArithmeticLeastWitness

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def noZeroAt (n:Term):L2Logic.L2.Form:=.all0 0 (.neg (graph sourceRunProgram (v2 n (.var 0)) .zero))

theorem noZeroReadAtVar (n:Term)(i:Nat)(n0:0∉n.vars)
    (safe:i∉boundNums (graph sourceRunProgram (v2 n (.var 0)) .zero))
    (h:D T Γ (noZeroAt n)):D T Γ (.neg (graph sourceRunProgram (v2 n (.var i)) .zero)):=by
  let P:=graph sourceRunProgram (v2 n (.var 0)) .zero
  have d:=all0Elim h (.var i) (safeVarOfNoBind 0 i (.neg P) safe)
  have eq:(fun k=>(v2 n (.var 0) k).subst 0 (.var i))=v2 n (.var i):=by
    funext k;exact Fin.cases (term_subst_of_not_mem _ _ _ n0) (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) k
  let Q:=graph sourceRunProgram (v2 n (.var i)) .zero
  have imp:D T Γ (.imp Q (P.subst0 0 (.var i))):=by
    apply introImp
    let Δ:=Γ++[Q]
    have g:=graphSubstDerives (T:=T) (Γ:=Δ) sourceRunProgram (v2 n (.var 0)) .zero 0 (.var i)
      (safeVarOfNoBind 0 i P safe)
    have ez:(Term.zero).subst 0 (.var i)=Term.zero:=rfl
    rw [eq,ez] at g
    exact g.mpr (hyp (by simp [Δ,Q]))
  exact mp ((under T Γ).contrapos imp) d

theorem markerRangeFreshSet (j:Term)(x:Nat):
    0∉(markerRangeRel.compile (Fin.cases (.var x) (badBoundArgs j))).freeSetVars:=by
  rw [Relation.compile_setVars]
  simp [markerRangeRel,Relation.ex,Relation.setVars]

theorem markerRangeInDomain (n:Term)(z:Nat)
    (d:D T Γ (markerRangeRel.compile (Fin.cases (.var z) (badBoundArgs (.succ (.succ n)))))):
    D T Γ (graph domainCode (v2 (.succ (.succ n)) (.var z)) (.num 1)):=by
  rw [badBoundArgsCons] at d
  apply withMarkerRangeWitness n (.var z) _ [] d
  intro Δ i _ _ g
  let ρ:Nat→Term:=fun k=>if k=0 then n else if k=1 then .var i else .var z
  exact sourceGraphAlphabet ρ g

theorem markerRangeNonempty (n:Term):
    D T Γ ((Relation.ex markerRangeRel).compile (badBoundArgs (.succ (.succ n)))):=by
  apply withGraphValue markerProgram (v2 n .zero) _ []
  intro a _ g
  have d:=markerRangeIntro n .zero (.var a) g
  apply existsCompileIntro markerRangeRel (badBoundArgs (.succ (.succ n))) (.var a)
  rw [badBoundArgsCons];exact d

theorem minimumMarkerRangeContradiction (n:Term)(goal:L2Logic.L2.Form)
    (n0:0∉n.vars)(n1:1∉n.vars)
    (fresh1:∀ f∈Γ,1∉f.freeNumVars)(freshSet:∀ f∈Γ,0∉f.freeSetVars)(goalSet:0∉goal.freeSetVars)
    (min:D T Γ (alphabetMinimum (.succ (.succ n))))(no:D T Γ (noZeroAt n)):
    D T Γ goal:=by
  let j:=Term.succ (Term.succ n)
  refine withLeastRelationInAlphabet markerRangeRel j goal n0 n1 fresh1 freshSet goalSet
    (markerRangeFreshSet j) ?_ min (markerRangeNonempty n) ?_
  · intro Δ z d
    exact markerRangeInDomain n z d
  · intro Δ x y xj y1 ext member pref spec
    rw [badBoundArgsCons] at member
    let F:=L2Logic.L2.Form.iff (.mem (.var x) 0) (markerRangeRel.compile (Fin.cases (.var x) (badBoundArgs j)))
    let P:=L2Logic.L2.Form.imp (alphabetMember 0 j (.var 1))
      (.neg (graph rawLess (v2 (.var 1) (.var y)) (.num 1)))
    let N:=boundNums (graph sourceRunProgram (v2 n (.var 0)) .zero)
    apply withMarkerRangeWitness n (.var y) goal N member
    intro Ξ i hi ex2 cur
    have ex3:∀ f∈Γ,f∈Ξ:=fun f h=>ex2 f (ext f h)
    have nz:=noZeroReadAtVar n i n0 hi (weaken no ex3)
    apply withGraphValue markerProgram (v2 n (.succ (.var i))) goal (boundNums F++boundNums P)
    intro z hz next
    let Ω:=Ξ++[graph markerProgram (v2 n (.succ (.var i))) (.var z)]
    have ex4:∀ f∈Ξ,f∈Ω:=fun f h=>List.mem_append_left _ h
    have ex5:∀ f∈Δ,f∈Ω:=fun f h=>ex4 f (ex2 f h)
    let ρ:Nat→Term:=fun k=>if k=0 then n else if k=1 then .var i else if k=2 then .var y else .var z
    have lt:=sourceGraphDescent ρ (weaken nz ex4) (weaken cur ex4) next
    let ρ':Nat→Term:=fun k=>if k=0 then n else if k=1 then .succ (.var i) else .var z
    have domain:=sourceGraphAlphabet ρ' next
    have wr:=markerRangeIntro n (.succ (.var i)) (.var z) next
    have wr':D T Ω (markerRangeRel.compile (Fin.cases (.var z) (badBoundArgs j))):=by
      rw [badBoundArgsCons];exact wr
    have mem:D T Ω (.mem (.var z) 0):=(relationFiberAtVar markerRangeRel (badBoundArgs j) 0 x z
      (weaken spec ex5) (fun _=>xj) (fun h=>hz (List.mem_append_left _ h))).mpr wr'
    exact alphabetPrefixReject 0 1 z j (.var y) goal n1
      (by simp [Term.vars,Ne.symm y1]) (fun h=>hz (List.mem_append_right _ h)) (weaken pref ex5)
      ((under T Ω).and_intro mem domain) lt

#print axioms noZeroReadAtVar
#print axioms markerRangeInDomain
#print axioms markerRangeNonempty
#print axioms minimumMarkerRangeContradiction
end OrdinalProperties.Goodstein.Coded
