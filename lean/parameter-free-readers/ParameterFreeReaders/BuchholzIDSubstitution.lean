import ParameterFreeReaders.BuchholzIDProof

namespace ParameterFreeReaders.Buchholz.ID

theorem NTerm.add_zero (t : NTerm) : t.add 0=t := by cases t <;> rfl

theorem NTerm.add_assoc (t : NTerm) (m n : Nat) :
    (t.add m).add n=t.add (m+n) := by
  cases t <;> cases m <;> cases n <;> simp [NTerm.add] <;> omega

theorem NTerm.rename_add (t : NTerm) (f : Nat → Nat) (n : Nat) :
    (t.add n).rename f=(t.rename f).add n := by
  cases t <;> cases n <;> rfl

theorem NTerm.subst_add (t : NTerm) (f : Nat → NTerm) (n : Nat) :
    (t.add n).subst f=(t.subst f).add n := by
  cases t with
  | var i =>
    cases n <;> rfl
  | shifted i k =>
    cases n with
    | zero => rfl
    | succ n =>
      change (f i).add (k+n+1+1)=((f i).add (k+1)).add (n+1)
      rw [NTerm.add_assoc]
      congr 1
      omega
  | num k => cases n <;> rfl

theorem NTerm.rename_subst (t : NTerm) (f : Nat → Nat) (s : Nat → NTerm) :
    (t.rename f).subst s=t.subst (s ∘ f) := by cases t <;> rfl

theorem NTerm.subst_rename (t : NTerm) (s : Nat → NTerm) (f : Nat → Nat) :
    (t.subst s).rename f=t.subst (fun n=>(s n).rename f) := by
  cases t with
  | var | num => rfl
  | shifted n k => exact NTerm.rename_add (s n) f (k+1)

theorem NTerm.subst_comp (t : NTerm) (s r : Nat → NTerm) :
    (t.subst s).subst r=t.subst (fun n=>(s n).subst r) := by
  cases t with
  | var | num => rfl
  | shifted n k => exact NTerm.subst_add (s n) r (k+1)

theorem NTerm.rename_comp (t : NTerm) (f g : Nat → Nat) :
    (t.rename f).rename g=t.rename (g ∘ f) := by cases t <;> rfl

theorem NTerm.rename_id (t : NTerm) : t.rename id=t := by cases t <;> rfl

theorem NTerm.subst_var (t : NTerm) : t.subst NTerm.var=t := by
  cases t <;> rfl

theorem NTerm.rename_as_subst (t : NTerm) (f : Nat → Nat) :
    t.rename f=t.subst (NTerm.var ∘ f) := by cases t <;> rfl

theorem NTerm.eval_add (t : NTerm) (s : Nat → Nat) (n : Nat) :
    (t.add n).eval s=t.eval s+n := by
  cases t <;> cases n <;> simp [NTerm.add,NTerm.eval] <;> omega

theorem NTerm.eval_subst (t : NTerm) (s : Nat → NTerm) (e : Nat → Nat) :
    (t.subst s).eval e=t.eval (fun n=>(s n).eval e) := by
  cases t with
  | var | num => rfl
  | shifted n k =>
    change ((s n).add (k+1)).eval e=(s n).eval e+k+1
    rw [NTerm.eval_add]; omega

theorem renameShiftSub (t : NTerm) (f : Nat → NTerm) :
    (t.rename Nat.succ).subst (subLift f)=(t.subst f).rename Nat.succ := by
  rw [NTerm.rename_subst,NTerm.subst_rename]
  rfl

theorem subLiftComp (s r : Nat → NTerm) :
    subLift (fun n=>(s n).subst r) =
      fun n=>(subLift s n).subst (subLift r) := by
  funext n; cases n with
  | zero => rfl
  | succ n => exact (renameShiftSub (s n) r).symm

theorem renLiftComp (f g : Nat → Nat) :
    renLift (g ∘ f)=renLift g ∘ renLift f := by
  funext n; cases n <;> rfl

theorem renLiftId : renLift id=id := by funext n; cases n <;> rfl

theorem subLiftVar : subLift NTerm.var=NTerm.var := by funext n; cases n <;> rfl

theorem renSubLift (f : Nat → Nat) :
    subLift (NTerm.var ∘ f)=NTerm.var ∘ renLift f := by funext n; cases n <;> rfl

theorem Formula.subst_comp (p : Formula) (s r : Nat → NTerm) :
    (p.subst s).subst r=p.subst (fun n=>(s n).subst r) := by
  induction p generalizing s r <;> simp [Formula.subst,NTerm.subst_comp,List.map_map,Function.comp_def, *]
  all_goals rw [← subLiftComp]

theorem Formula.rename_comp (p : Formula) (f g : Nat → Nat) :
    (p.rename f).rename g=p.rename (g ∘ f) := by
  induction p generalizing f g <;> simp [Formula.rename,NTerm.rename_comp,List.map_map,Function.comp_def, *]
  all_goals congr 1; exact (renLiftComp f g).symm

theorem Formula.rename_id (p : Formula) : p.rename id=p := by
  induction p <;> simp [Formula.rename,show NTerm.rename id=id from funext NTerm.rename_id,renLiftId, *]

theorem Formula.subst_var (p : Formula) : p.subst NTerm.var=p := by
  induction p <;> simp [Formula.subst,show NTerm.subst NTerm.var=id from funext NTerm.subst_var,subLiftVar, *]

theorem Formula.rename_as_subst (p : Formula) (f : Nat → Nat) :
    p.rename f=p.subst (NTerm.var ∘ f) := by
  induction p generalizing f <;> simp [Formula.rename,Formula.subst,NTerm.rename_as_subst,renSubLift, *]

theorem Formula.rename_subst (p : Formula) (f : Nat → Nat) (s : Nat → NTerm) :
    (p.rename f).subst s=p.subst (s ∘ f) := by
  rw [Formula.rename_as_subst,Formula.subst_comp]
  rfl

theorem Formula.subst_rename (p : Formula) (s : Nat → NTerm) (f : Nat → Nat) :
    (p.subst s).rename f=p.subst (fun n=>(s n).rename f) := by
  rw [Formula.rename_as_subst,Formula.subst_comp]
  congr 1

theorem Formula.neg_rename (p : Formula) (f : Nat → Nat) :
    p.neg.rename f=(p.rename f).neg := by
  rw [Formula.rename_as_subst,Formula.rename_as_subst,Formula.neg_subst]

theorem Formula.at_subst (p : Formula) (t : NTerm) (f : Nat → NTerm) :
    (p.at t).subst f=(p.subst (subLift f)).at (t.subst f) := by
  simp only [Formula.at,Formula.subst_comp]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp [argSub,subLift,NTerm.rename_subst]
    have he : argSub (t.subst f) ∘ Nat.succ=NTerm.var := by funext k; rfl
    rw [he,NTerm.subst_var]
    rfl

theorem Formula.shiftParams_at_var (p : Formula) :
    p.shiftParams.at (.var 0)=p := by
  simp only [Formula.shiftParams,Formula.at,Formula.rename_subst]
  have he : argSub (.var 0) ∘ renLift Nat.succ=NTerm.var := by
    funext n; cases n <;> rfl
  -- The actual result retains x=0 and shifts the other parameters into
  -- the ambient context of the newly introduced eigenvariable.
  rw [he,Formula.subst_var]

#print axioms Formula.at_subst
#print axioms Formula.shiftParams_at_var

end ParameterFreeReaders.Buchholz.ID
