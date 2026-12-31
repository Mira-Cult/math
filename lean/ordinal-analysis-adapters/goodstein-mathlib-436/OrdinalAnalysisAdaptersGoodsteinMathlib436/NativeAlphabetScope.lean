import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetLeastEliminate

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding

theorem alphabetNonemptyFresh1 (X:Nat)(j:Term)(j1:1∉j.vars):1∉(alphabetNonempty X j).freeNumVars:=by
  intro h
  have p:1∈(alphabetMember X j (.var 0)).freeNumVars:=by
    exact (List.mem_filter.mp h).1
  have hs:(1∈(L2Logic.L2.Form.mem (.var 0) X).freeNumVars)∨
      1∈(graph domainCode (v2 j (.var 0)) (.num 1)).freeNumVars:=by
    simpa only [alphabetMember,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append] using p
  rcases hs with h|h
  · simp [L2Logic.L2.Form.freeNumVars,Term.vars] at h
  · exact graphFreshNumber domainCode (v2 j (.var 0)) (.num 1) 1
      (by intro i;exact Fin.cases j1 (fun k=>Fin.cases (by simp [Term.vars]) (fun t=>Fin.elim0 t) k) i)
      (by simp [Term.num,Term.vars]) h

theorem alphabetLeastFresh1 (X:Nat)(j:Term)(j1:1∉j.vars):1∉(alphabetLeast X j).freeNumVars:=by
  intro h
  exact alphabetLeastBodyFresh1 X j j1 (List.mem_filter.mp h).1

theorem alphabetMinimumFresh1 (j:Term)(j1:1∉j.vars):1∉(alphabetMinimum j).freeNumVars:=by
  intro h
  have q:=List.mem_append.mp h
  exact q.elim (alphabetNonemptyFresh1 0 j j1) (alphabetLeastFresh1 0 j j1)

theorem graphSetEmpty {k:Nat}(p:PR k)(ts:Fin k→Term)(o:Term):
    (graph p ts o).freeSetVars=[]:=by unfold graph;exact L2Logic.ofPA_freeSetVars_nil _

theorem alphabetMemberSetScope (X:Nat)(j a:Term):(alphabetMember X j a).freeSetVars=[X]:=by
  simp only [alphabetMember,L2Logic.L2.Form.and,L2Logic.L2.Form.freeSetVars,graphSetEmpty,List.append_nil]

theorem alphabetNonemptySetScope (X:Nat)(j:Term):(alphabetNonempty X j).freeSetVars=[X]:=
  alphabetMemberSetScope X j (.var 0)

theorem alphabetLeastSetScope (X:Nat)(j:Term):(alphabetLeast X j).freeSetVars=[X,X]:=by
  change (L2Logic.L2.Form.ex0 0 (alphabetLeastBody X j)).freeSetVars=_
  simp only [alphabetLeastBody,alphabetPrefix,L2Logic.L2.Form.ex0,L2Logic.L2.Form.and,
    L2Logic.L2.Form.freeSetVars,alphabetMemberSetScope,graphSetEmpty,List.append_nil,List.cons_append,List.nil_append]

theorem alphabetMinimumSetClosed (j:Term):(alphabetMinimum j).freeSetVars=[]:=by
  change (List.filter (fun x=>x != 0) ((alphabetNonempty 0 j).freeSetVars++(alphabetLeast 0 j).freeSetVars))=[]
  rw [alphabetNonemptySetScope,alphabetLeastSetScope]
  rfl

#print axioms alphabetMinimumFresh1
#print axioms alphabetMinimumSetClosed
end OrdinalProperties.Goodstein.Coded
