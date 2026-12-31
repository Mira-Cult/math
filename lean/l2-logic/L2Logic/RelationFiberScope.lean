import L2Logic.RelationComprehension

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA Aperture.Bridge

theorem relationFiberFreshNumber {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(X x v:Nat)
    (fresh:∀ i,v∉(ts i).vars):
    v∉(relationFiberSpec r ts X x).freeNumVars:=by
  intro h
  let P:=r.compile (Fin.cases (.var x) ts)
  change v∈(.all0 x (.iff (.mem (.var x) X) P) : L2Logic.L2.Form).freeNumVars at h
  simp only [L2Logic.L2.Form.freeNumVars,List.mem_filter,bne_iff_ne] at h
  have disj:v=x∨v∈P.freeNumVars:=by
    have q:=h.1
    simp only [L2Logic.L2.Form.iff,L2Logic.L2.Form.and,L2Logic.L2.Form.freeNumVars,List.mem_append,Term.vars,List.mem_singleton] at q
    rcases q with (e|e)|(e|e)
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inr e
    · exact Or.inl e
  rcases disj with e|p
  · exact h.2 e
  · obtain ⟨i,hi⟩:=compile_numScope r (Fin.cases (.var x) ts) v p
    revert hi
    refine Fin.cases ?_ (fun i=>fresh i) i
    intro a;exact h.2 (by simpa [Term.vars] using a)

#print axioms relationFiberFreshNumber
end L2Logic.Arithmetized.Relation
