import L2Logic.RelationLeastEliminate

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem leastRelationRejectAtVar {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(x y z:Nat)
    (xy:x≠y)(hx:∀ i,x∉(ts i).vars)
    (safe:z∉boundNums (L2Logic.L2.Form.imp (.lt (.var x) (.var y)) (.neg (r.compile (Fin.cases (.var x) ts)))))
    (h:D T Γ (indPrefix x y (.neg (r.compile (Fin.cases (.var x) ts)))))
    (lt:D T Γ (.lt (.var z) (.var y))):
    D T Γ (.neg (r.compile (Fin.cases (.var z) ts))):=by
  let P:=r.compile (Fin.cases (.var x) ts)
  let B:=L2Logic.L2.Form.imp (.lt (.var x) (.var y)) (.neg P)
  have sy:=safeVarOfNoBind x z B safe
  have d:=all0Elim h (.var z) sy
  have sP:SafeSubst0 x (.var z) P:=sy.2
  have sn:SafeSubst0 x (.var z) ((Relation.neg r).compile (Fin.cases (.var x) ts)):=by
    change SafeSubst0 x (.var z) (.neg P);exact sP
  have q:=compileSubstDerives (T:=T) (Γ:=Γ) (.neg r) (Fin.cases (.var x) ts) x (.var z) sn
  have eq:(fun i=>Term.subst (Fin.cases (.var x) ts i) x (.var z))=Fin.cases (.var z) ts:=by
    funext i
    exact Fin.cases (by simp [Term.subst]) (fun j=>term_subst_of_not_mem _ _ _ (hx j)) i
  rw [eq] at q
  change D T Γ (B.subst0 x (.var z)) at d
  have yx:y≠x:=Ne.symm xy
  change D T Γ ((L2Logic.L2.Form.imp (.lt (.var x) (.var y)) (.neg P)).subst0 x (.var z)) at d
  simp only [L2Logic.L2.Form.subst0,Term.subst,ite_true,ite_eq_right yx] at d
  exact q.mp (mp d lt)

#print axioms leastRelationRejectAtVar
end L2Logic.Arithmetized.Relation
