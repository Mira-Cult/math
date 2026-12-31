import ParameterFreeReaders.ObjectIDCompiler

namespace ParameterFreeReaders.ObjectID

theorem Argument.substRename (a : Argument) (r : Nat → Nat) (s : Nat → Argument) :
    (a.rename r).subst s=a.subst (s ∘ r) := by cases a <;> rfl

theorem Formula.substRename (p : Formula) (r : Nat → Nat) (s : Nat → Argument) :
    (p.rename r).subst s=p.subst (s ∘ r) := by
  induction p generalizing r s with
  | atom => simp [Formula.rename,Formula.subst,List.map_map,Function.comp_def,Argument.substRename]
  | bot => rfl
  | imp p q ip iq => simp [Formula.rename,Formula.subst,ip,iq]
  | all p ih =>
    simp only [Formula.rename,Formula.subst,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem Argument.substVar (a : Argument) (r : Nat → Nat) :
    a.subst (fun i => .var (r i))=a.rename r := by cases a <;> rfl

theorem Formula.substVar (p : Formula) (r : Nat → Nat) :
    p.subst (fun i => .var (r i))=p.rename r := by
  induction p generalizing r with
  | atom => simp [Formula.rename,Formula.subst,Argument.substVar]
  | bot => rfl
  | imp p q ip iq => simp [Formula.rename,Formula.subst,ip,iq]
  | all p ih =>
    simp only [Formula.rename,Formula.subst]
    have e : liftArgSub (fun i => .var (r i))=fun i => .var (liftRen r i) := by
      funext i; cases i <;> rfl
    rw [e,ih]

theorem underYAtNumeral (Q : Formula) (n : Nat) :
    (underY Q).subst (liftArgSub (numeralSub n))=Q := by
  unfold underY
  rw [Formula.substRename]
  have he : liftArgSub (numeralSub n) ∘ liftRen Nat.succ=(fun i => Argument.var i) := by
    funext i; cases i <;> rfl
  rw [he,Formula.substVar]
  exact Q.rename_id

end ParameterFreeReaders.ObjectID
