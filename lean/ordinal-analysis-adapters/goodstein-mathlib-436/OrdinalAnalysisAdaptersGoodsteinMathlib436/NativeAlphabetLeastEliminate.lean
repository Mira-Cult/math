import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetPrefixRename
import L2Logic.PRRecScope

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open BeeperPA.Ordinal.Coding
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem alphabetLeastBodyFresh1 (X:Nat)(j:Term)(j1:1∉j.vars):
    1∉(alphabetLeastBody X j).freeNumVars:=by
  intro h
  have hs:(1∈(alphabetMember X j (.var 0)).freeNumVars)∨
      1∈(alphabetPrefix X j (.var 0) 1).freeNumVars:=by
    simpa only [alphabetLeastBody,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append] using h
  rcases hs with h|h
  · have hs:(1∈(L2Logic.L2.Form.mem (.var 0) X).freeNumVars)∨
      1∈(graph domainCode (v2 j (.var 0)) (.num 1)).freeNumVars:=by
      simpa only [alphabetMember,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append] using h
    rcases hs with h|h
    · simp [L2Logic.L2.Form.freeNumVars,Term.vars] at h
    · exact graphFreshNumber domainCode (v2 j (.var 0)) (.num 1) 1
        (by intro i;exact Fin.cases j1 (fun k=>Fin.cases (by simp [Term.vars]) (fun t=>Fin.elim0 t) k) i)
        (by simp [Term.num,Term.vars]) h
  · change 1∈(List.filter (fun x=>x != 1) _) at h
    exact (by simpa using (List.mem_filter.mp h).2 : False)

theorem withLeastAlphabet (j:Term)(goal:L2Logic.L2.Form)(avoid:List Nat)
    (j0:0∉j.vars)(j1:1∉j.vars)(fresh1:∀ f∈Γ,1∉f.freeNumVars)
    (min:D T Γ (alphabetMinimum j))(ne:D T Γ (alphabetNonempty 0 j))
    (branch:∀ Δ y,y∉avoid→y≠1→(∀ f∈Γ,f∈Δ)→
      D T Δ (alphabetMember 0 j (.var y))→D T Δ (alphabetPrefix 0 j (.var y) 1)→D T Δ goal):
    D T Γ goal:=by
  have least:D T Γ (alphabetLeast 0 j):=mp (all1Self min) ne
  change D T Γ (.ex0 0 (alphabetLeastBody 0 j)) at least
  apply withExistsFreshShadow least (1::avoid)
  intro y _ ay _ by'
  let Δ:=Γ++[(alphabetLeastBody 0 j).subst0 0 (.var y)]
  have y1:y≠1:=fun e=>ay (by simp [e])
  have hd:D T Δ ((alphabetLeastBody 0 j).subst0 0 (.var y)):=hyp (by simp [Δ])
  have safe:=safeVarOfNoBind 0 y (alphabetLeastBody 0 j) by'
  have fr:∀ f∈Δ,1∉f.freeNumVars:=by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact fresh1 f h
    · have e:f=(alphabetLeastBody 0 j).subst0 0 (.var y):=by simpa using h
      subst f
      intro bad
      rcases formSubstFree bad with old|new
      · exact alphabetLeastBodyFresh1 0 j j1 old.1
      · exact y1 ((by simpa [Term.vars] using new : 1=y).symm)
  exact branch Δ y (fun h=>ay (by simp [h])) y1 (fun f h=>List.mem_append_left _ h)
    (alphabetLeastBodyMember 0 y j j0 safe hd) (renamedLeastPrefix 0 y j j0 y1 fr safe hd)

#print axioms alphabetLeastBodyFresh1
#print axioms withLeastAlphabet
end OrdinalProperties.Goodstein.Coded
