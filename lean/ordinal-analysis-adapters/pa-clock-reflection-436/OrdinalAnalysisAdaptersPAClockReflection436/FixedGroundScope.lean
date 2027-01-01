import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseReady
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem fixedVarAbsent (t:Term)(j:M)(h:∀x∈t.vars,j≠lit x):
    at2 varPR (lit (termCode t)) j=Z:=by
  induction t with
  |var x=>
    rw [termCode,literalPair]
    change at2 varPR (pairN Z (lit x)) j=Z
    rw [varVar,ite_eq_right (h x (by simp [Term.vars]))]
  |zero=>rw [termCode,literalPair];exact varZero _
  |succ t ih=>rw [termCode,literalPair,varSucc];exact ih (by simpa [Term.vars] using h)
  |add t u ih jh=>
    rw [termCode,literalPair,literalPair,varBinary 3 _ _ _ (.inl rfl)]
    rw [ih (fun x hx=>h x (by simp [Term.vars,hx])),jh (fun x hx=>h x (by simp [Term.vars,hx])),condZ]
  |mul t u ih jh=>
    rw [termCode,literalPair,literalPair,varBinary 4 _ _ _ (.inr rfl)]
    rw [ih (fun x hx=>h x (by simp [Term.vars,hx])),jh (fun x hx=>h x (by simp [Term.vars,hx])),condZ]
theorem fixedFreeAbsent (p:Form)(j:M)(h:∀x∈p.freeVars,j≠lit x):
    at2 freePR (lit (formCode p)) j=Z:=by
  induction p with
  |eq t u=>
    rw [formCode,literalPair,literalPair,freeAtom 0 _ _ _ (.inl rfl)]
    rw [fixedVarAbsent t j (fun x hx=>h x (by simp [Form.freeVars,hx])),
        fixedVarAbsent u j (fun x hx=>h x (by simp [Form.freeVars,hx])),condZ]
  |lt t u=>
    rw [formCode,literalPair,literalPair,freeAtom 1 _ _ _ (.inr rfl)]
    rw [fixedVarAbsent t j (fun x hx=>h x (by simp [Form.freeVars,hx])),
        fixedVarAbsent u j (fun x hx=>h x (by simp [Form.freeVars,hx])),condZ]
  |imp p q ih jh=>
    rw [fixedImp,freeImp,ih (fun x hx=>h x (by simp [Form.freeVars,hx])),
      jh (fun x hx=>h x (by simp [Form.freeVars,hx])),condZ]
  |neg p ih=>rw [fixedNeg,freeNeg];exact ih (by simpa [Form.freeVars] using h)
  |all x p ih=>
    rw [fixedAll,freeAll]
    split
    · rfl
    · apply ih
      intro y hy
      by_cases e:y=x
      · subst y;assumption
      · exact h y (by simp [Form.freeVars,hy,e])

theorem groundRangeAbsent (a e:M)(ha:at1 formHeightPR a≠Z)(h:∀j:M,at2 freePR a j=Z):
    ∀ k:M,groundRange k a e=a:=by
  apply Model.induction (fun k:M=>groundRange k a e=a) (by pra_matrix)
  · exact groundRangeZero _ _
  · intro k ih;rw [groundRangeSucc,ih]
    exact formSubAbsent _ _ _ ha (h k)
theorem groundClosedIdentity (a e:M)(ha:at1 formHeightPR a≠Z)(h:∀j:M,at2 freePR a j=Z):
    ground a e=a:=groundRangeAbsent a e ha h _
theorem groundOneFree (a e v:M)(ha:at1 formHeightPR a≠Z)
    (hn:∀j:M,j≠Z→at2 freePR a j=Z)(hv:at2 wordGetDPR Z e=v):
    ground a e=groundSub Z v a:=by
  let b:=groundSub Z v a
  have hb:at1 formHeightPR b≠Z:=groundSubValid Z v a ha
  have closed:∀j:M,at2 freePR b j=Z:=by
    intro j
    by_cases h:j=Z
    · subst j;exact formFreeRemoved _ _ (numeralNoVar _ _) _ ha
    · exact formFreePreserved _ _ _ (numeralNoVar _ _) _ ha (hn _ h)
  have hh:∀k:M,groundRange (S k) a e=b:=by
    apply Model.induction (fun k:M=>groundRange (S k) a e=b) (by unfold b;pra_matrix)
    · rw [groundRangeSucc,groundRangeZero,hv]
    · intro k ih;rw [groundRangeSucc,ih]
      exact formSubAbsent _ _ _ hb (closed _)
  exact hh a

#print axioms fixedFreeAbsent
#print axioms groundOneFree
end PALogic.Spec.PA.Signed.FalsePlan
