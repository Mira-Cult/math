import OrdinalAnalysisAdaptersPASchematic436.GraphRuleCertificates
import PALogic.PRScope
import L2Logic.PAEmbedding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA Aperture.Bridge PALogic.Spec.TraceEncoding
open L2Logic.L2

theorem closeFree (xs:List Nat)(p:PALogic.Spec.PA.Form)(i:Nat)
    (h:i∈((xs.foldr PALogic.Spec.PA.Form.all p)).freeVars):
    i∈p.freeVars ∧ i∉xs := by
  induction xs with
  | nil=>exact ⟨h,by simp⟩
  | cons x xs ih=>
    simp only [List.foldr_cons,PALogic.Spec.PA.Form.freeVars,List.mem_filter] at h
    obtain ⟨hp,he⟩:=h
    have hx:i≠x:=by simpa using he
    obtain ⟨hp',hxs⟩:=ih hp
    exact ⟨hp',by simp [hx,hxs]⟩

theorem finiteCloseClosed (n:Nat)(p:PALogic.Spec.PA.Form)(h:∀i∈p.freeVars,i<n):
    (ofPA (graphClose n p)).freeNumVars=[] := by
  rw [L2Logic.ofPA_freeNumVars]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨hp,hxs⟩:=closeFree (List.range n) p i hi
  exact hxs (List.mem_range.mpr (h i hp))

theorem graphScopeBelow {m:Nat}(p:PR m)(ts:Fin m→Term)(u:Term)(n:Nat)
    (ht:∀ j i,i∈(ts j).vars→i<n)(hu:∀i∈u.vars,i<n):
    ∀ i∈(compile p ts u).freeVars,i<n := by
  intro i hi
  rcases compile_scope p ts u i hi with h|⟨j,h⟩
  · exact hu i h
  · exact ht j i h

theorem conjScopeBelow (ps:List PALogic.Spec.PA.Form)(n:Nat)
    (h:∀ p∈ps,∀ i∈p.freeVars,i<n):
    ∀ i∈(conjList ps).freeVars,i<n := by
  induction ps with
  | nil=>intro i hi;simp [conjList,PALogic.Spec.PA.Form.top,PALogic.Spec.PA.Form.bot,PALogic.Spec.PA.Form.freeVars,PALogic.Spec.PA.Term.vars] at hi
  | cons p ps ih=>
    cases ps with
    | nil=>exact h p (by simp)
    | cons q rest=>
      intro i hi
      simp only [conjList,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
      rcases hi with hp|hr
      · exact h p (by simp) i hp
      · apply ih (fun a ha=>h a (by simp [ha])) i
        exact hr

theorem graphCompLawClosed {m n:Nat}(f:PR n)(gs:Fin n→PR m):
    (ofPA (graphCompLaw f gs)).freeNumVars=[] := by
  unfold graphCompLaw
  apply finiteCloseClosed
  intro i hi
  unfold graphCompBody at hi
  simp only [PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
  rcases hi with h|h|h
  · apply conjScopeBelow _ _ _ i h
    intro p hp
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
    apply graphScopeBelow
    · intro j i hi
      simp [Term.vars] at hi;omega
    · intro i hi
      simp [Term.vars] at hi;omega
  · exact graphScopeBelow _ _ _ _ (by intro j i hi;simp [Term.vars] at hi;omega) (by intro i hi;simp [Term.vars] at hi;omega) i h
  · exact graphScopeBelow _ _ _ _ (by intro j i hi;simp [Term.vars] at hi;omega) (by intro i hi;simp [Term.vars] at hi;omega) i h

theorem graphZeroLawClosed {m:Nat}(b:PR m)(s:PR (m+2)):
    (ofPA (graphZeroLaw b s)).freeNumVars=[] := by
  unfold graphZeroLaw
  apply finiteCloseClosed
  intro i hi
  unfold graphZeroBody at hi
  simp only [PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
  rcases hi with h|h
  · exact graphScopeBelow _ _ _ _ (by intro j i hi;simp [Term.vars] at hi;omega) (by intro i hi;simp [Term.vars] at hi;omega) i h
  · apply graphScopeBelow _ _ _ _ _ _ i h
    · intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · intro i hi;simp [Term.vars] at hi
      · intro i hi;simp [Term.vars] at hi;omega
    · intro i hi;simp [Term.vars] at hi;omega

theorem graphSuccLawClosed {m:Nat}(b:PR m)(s:PR (m+2)):
    (ofPA (graphSuccLaw b s)).freeNumVars=[] := by
  unfold graphSuccLaw
  apply finiteCloseClosed
  intro i hi
  unfold graphSuccBody at hi
  simp only [PALogic.Spec.PA.Form.freeVars,List.mem_append] at hi
  rcases hi with h|h|h
  · apply graphScopeBelow _ _ _ _ _ _ i h
    · intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · intro i hi;simp [Term.vars] at hi;omega
      · intro i hi;simp [Term.vars] at hi;omega
    · intro i hi;simp [Term.vars] at hi;omega
  · apply graphScopeBelow _ _ _ _ _ _ i h
    · intro j
      refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun l=>?_) k) j
      · intro i hi;change i∈(Term.var (m+1)).vars at hi;simp [Term.vars] at hi;omega
      · intro i hi;change i∈(Term.var m).vars at hi;simp [Term.vars] at hi;omega
      · intro i hi;change i∈(Term.var l.val).vars at hi;simp [Term.vars] at hi;omega
    · intro i hi;simp [Term.vars,Fin.cases_succ,Fin.cases_zero] at hi;omega
  · apply graphScopeBelow _ _ _ _ _ _ i h
    · intro j
      refine Fin.cases ?_ (fun k=>?_) j
      all_goals intro i hi;simp [Term.vars] at hi;omega
    · intro i hi;simp [Term.vars] at hi;omega
#print axioms graphCompLawClosed
#print axioms graphZeroLawClosed
#print axioms graphSuccLawClosed
end PALogic.PRRepresentation
