import L2Logic.RelationFreshQuantifier
import L2Logic.RelationMembership

/-! Arithmetic-comprehension sets for arbitrary compiled numerical
relations, with literal capture-safe readback at a fresh variable. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def relationFiberSpec {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(X x:Nat):L2.Form:=
  .all0 x (.iff (.mem (.var x) X) (r.compile (Fin.cases (.var x) ts)))

theorem relationFiberDerives {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(X x:Nat)
    (fresh:X∉(r.compile (Fin.cases (.var x) ts)).freeSetVars):
    D T Γ (.ex1 X (relationFiberSpec r ts X x)):=by
  let P:=r.compile (Fin.cases (Term.var x) ts)
  change D T Γ (L2Logic.CodedOmega.arithCA x X P)
  exact lift (.ax (.arithComp x X P (compile_arith r _) fresh))

theorem relationFiberAtVar {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(X x z:Nat)
    (h:D T Γ (relationFiberSpec r ts X x))(fresh:∀ i,x∉(ts i).vars)
    (safe:z∉boundNums (.iff (.mem (.var x) X) (r.compile (Fin.cases (.var x) ts)))):
    D T Γ (.mem (.var z) X) ↔ D T Γ (r.compile (Fin.cases (.var z) ts)):=by
  let A:=L2.Form.mem (.var x) X
  let B:=r.compile (Fin.cases (.var x) ts)
  have hsafe:=safeVarOfNoBind x z (.iff A B) safe
  have h' := all0Elim h (.var z) hsafe
  have hB:SafeSubst0 x (.var z) B:=by
    simpa [L2.Form.iff,L2.Form.and,SafeSubst0] using hsafe.1.2
  have g:=compileSubstDerives (T:=T) (Γ:=Γ) r (Fin.cases (.var x) ts) x (.var z) hB
  have eq:(fun i=>Term.subst (Fin.cases (.var x) ts i) x (.var z))=Fin.cases (.var z) ts:=by
    funext i
    exact Fin.cases (by simp [Term.subst]) (fun j=>term_subst_of_not_mem _ _ _ (fresh j)) i
  rw [eq] at g
  change D T Γ (.iff (A.subst0 x (.var z)) (B.subst0 x (.var z))) at h'
  simp only [A,L2.Form.subst0,Term.subst,ite_true] at h'
  exact ⟨fun d=>g.mp (mp ((under T Γ).iff_mp h') d),fun d=>mp ((under T Γ).iff_mpr h') (g.mpr d)⟩

#print axioms relationFiberDerives
#print axioms relationFiberAtVar
end L2Logic.Arithmetized.Relation
