import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseAtoms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Finite static occurrence table of the effective graph falsifier.
Rows reference actual subformula plans by contiguous numeric labels;
the runtime valuation remains an independent packed number. -/
def Plan.count : {s:Bool}→{p:Form}→Plan s p→Nat
  | _,_,.eqPos ..=>1
  | _,_,.eqNeg ..=>1
  | _,_,.ltPos ..=>1
  | _,_,.ltNeg ..=>1
  | _,_,.flip Q=>Q.count+1
  | _,_,.impPos Q R=>Q.count+R.count+1
  | _,_,.impNeg Q R=>Q.count+R.count+1
  | _,_,.allPos _ Q=>Q.count+1
  | _,_,.allNeg _ Q=>Q.count+1

structure Row where
  label:Nat
  sign:Bool
  form:Form
  plan:Plan sign form

def row {s:Bool}{p:Form}(P:Plan s p)(i:Nat):Row:=⟨i,s,p,P⟩
def rows : {s:Bool}→{p:Form}→(P:Plan s p)→Nat→List Row
  | _,_,P@(.eqPos ..),i=>[row P i]
  | _,_,P@(.eqNeg ..),i=>[row P i]
  | _,_,P@(.ltPos ..),i=>[row P i]
  | _,_,P@(.ltNeg ..),i=>[row P i]
  | _,_,P@(.flip Q),i=>row P i::rows Q (i+1)
  | _,_,P@(.impPos Q R),i=>row P i::(rows Q (i+1)++rows R (i+1+Q.count))
  | _,_,P@(.impNeg Q R),i=>row P i::(rows Q (i+1)++rows R (i+1+Q.count))
  | _,_,P@(.allPos _ Q),i=>row P i::rows Q (i+1)
  | _,_,P@(.allNeg _ Q),i=>row P i::rows Q (i+1)
theorem rootMem {s:Bool}{p:Form}(P:Plan s p)(i:Nat):row P i∈rows P i:=by cases P <;> simp [rows]
theorem rowLabels {s:Bool}{p:Form}(P:Plan s p)(i:Nat):(rows P i).map Row.label=List.range' i P.count:=by
  induction P generalizing i <;> simp [rows,Plan.count,row, *]
  all_goals rfl
def directChildren : {s:Bool}→{p:Form}→(P:Plan s p)→Nat→List Row
  | _,_,.eqPos ..,_=>[]
  | _,_,.eqNeg ..,_=>[]
  | _,_,.ltPos ..,_=>[]
  | _,_,.ltNeg ..,_=>[]
  | _,_,.flip Q,i=>[row Q (i+1)]
  | _,_,.impPos Q R,i=>[row Q (i+1),row R (i+1+Q.count)]
  | _,_,.impNeg Q R,i=>[row Q (i+1),row R (i+1+Q.count)]
  | _,_,.allPos _ Q,i=>[row Q (i+1)]
  | _,_,.allNeg _ Q,i=>[row Q (i+1)]
def Row.children (r:Row):List Row:=directChildren r.plan r.label
theorem rootChildren {s:Bool}{p:Form}(P:Plan s p)(i:Nat):∀r∈(row P i).children,r∈rows P i:=by
  cases P with
  |eqPos t u=>intro r h;contradiction
  |eqNeg t u=>intro r h;contradiction
  |ltPos t u=>intro r h;contradiction
  |ltNeg t u=>intro r h;contradiction
  |flip Q=>
    intro r h
    change r∈[row Q (i+1)] at h
    have e:r=row Q (i+1):=List.mem_singleton.mp h
    subst r;exact List.mem_cons_of_mem _ (rootMem Q _)
  |impPos Q R=>
    intro r h
    change r∈[row Q (i+1),row R (i+1+Q.count)] at h
    rcases List.mem_cons.mp h with e|e
    · subst r;exact List.mem_cons_of_mem _ (List.mem_append_left _ (rootMem Q _))
    · have he:r=row R (i+1+Q.count):=List.mem_singleton.mp e
      subst r;exact List.mem_cons_of_mem _ (List.mem_append_right _ (rootMem R _))
  |impNeg Q R=>
    intro r h
    change r∈[row Q (i+1),row R (i+1+Q.count)] at h
    rcases List.mem_cons.mp h with e|e
    · subst r;exact List.mem_cons_of_mem _ (List.mem_append_left _ (rootMem Q _))
    · have he:r=row R (i+1+Q.count):=List.mem_singleton.mp e
      subst r;exact List.mem_cons_of_mem _ (List.mem_append_right _ (rootMem R _))
  |allPos v Q=>
    intro r h
    change r∈[row Q (i+1)] at h
    have e:r=row Q (i+1):=List.mem_singleton.mp h
    subst r;exact List.mem_cons_of_mem _ (rootMem Q _)
  |allNeg v Q=>
    intro r h
    change r∈[row Q (i+1)] at h
    have e:r=row Q (i+1):=List.mem_singleton.mp h
    subst r;exact List.mem_cons_of_mem _ (rootMem Q _)
theorem allChildren {s:Bool}{p:Form}(P:Plan s p)(i:Nat):
    ∀r∈rows P i,∀q∈r.children,q∈rows P i:=by
  induction P generalizing i <;> intro r hr q hq
  all_goals
    simp only [rows,List.mem_cons,List.mem_nil_iff,List.mem_append,or_false] at hr
    first
    | subst r; exact rootChildren _ _ _ hq
    | rcases hr with e|e
      · subst r; exact rootChildren _ _ _ hq
      · first
        | exact List.mem_cons_of_mem _ (‹∀ i,∀ r∈rows _ i,∀ q∈r.children,q∈rows _ i› _ _ e _ hq)
        | rcases e with el|er
          · apply List.mem_cons_of_mem
            apply List.mem_append_left
            exact ‹∀ i,∀ r∈rows _ i,∀ q∈r.children,q∈rows _ i› _ _ el _ hq
          · apply List.mem_cons_of_mem
            apply List.mem_append_right
            exact ‹∀ i,∀ r∈rows _ i,∀ q∈r.children,q∈rows _ i› _ _ er _ hq
theorem allCorrect {s:Bool}{p:Form}(P:Plan s p)(i:Nat)(h:P.Correct):
    ∀r∈rows P i,r.plan.Correct:=by
  induction P generalizing i <;> intro r hr
  all_goals
    simp only [rows,List.mem_cons,List.mem_nil_iff,List.mem_append,or_false] at hr
    first
    | subst r;exact h
    | rcases hr with e|e
      · subst r;exact h
      · first
        | exact ‹∀ i, _ → ∀ r∈rows _ i,r.plan.Correct› _ h _ e
        | exact ‹∀ i, _ → ∀ r∈rows _ i,r.plan.Correct› _ h.1 _ e
        | rcases e with el|er
          · exact ‹∀ i, _ → ∀ r∈rows _ i,r.plan.Correct› _ h.1 _ el
          · exact ‹∀ i, _ → ∀ r∈rows _ i,r.plan.Correct› _ h.2 _ er
#print axioms rowLabels
#print axioms allChildren
#print axioms allCorrect
end PALogic.Spec.PA.Signed.FalsePlan
