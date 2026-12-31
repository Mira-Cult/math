import PALogic.PRScope

/-! Numeralwise positive derivability of the exact primitive-recursive
graph formula. Uses the existing constructive proof of positive
Sigma-1 completeness, not general standard-model completeness. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.PRRepresentation
open Spec.PA Spec.TraceEncoding PATrace PAControls Aperture.Bridge

def posQuantify (lo : Nat) : Nat→PosForm→PosForm
  | 0,p=>p
  | m+1,p=>.ex lo (posQuantify (lo+1) m p)

theorem posQuantify_toForm (lo m : Nat) (p : PosForm) :
    (posQuantify lo m p).toForm=quantify lo m p.toForm := by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>simp [posQuantify,quantify,PosForm.toForm,ih]

theorem posQuantify_scoped (lo m : Nat) (p : PosForm) (h : p.WellScoped) :
    (posQuantify lo m p).WellScoped := by
  induction m generalizing lo with
  | zero=>exact h
  | succ m ih=>exact ih (lo+1)

def compilePos : {n : Nat}→PR n→(Fin n→Term)→Term→PosForm
  | _,.zero,_,out=>.eq .zero out
  | _,.succ,ts,out=>.eq (.succ (ts 0)) out
  | _,.proj i,ts,out=>.eq (ts i) out
  | _,@PR.comp n m f args,ts,out=>
    let lo:=bound ts out
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    posQuantify lo m (.and (posConjList (List.ofFn fun i=>compilePos (args i) ts (zs i)))
      (compilePos f zs out))
  | _,@PR.recN n base step,ts,out=>
    let lo:=bound ts out
    let B:=lo+0
    let C:=lo+1
    let I:=lo+2
    let U:=lo+3
    let V:=lo+4
    let rest : Fin n→Term := fun i=>ts i.succ
    let stepArgs : Fin (n+2)→Term := Fin.cases (.var U) (Fin.cases (.var I) rest)
    let pb:=compilePos base rest (.var U)
    let ps:=compilePos step stepArgs (.var V)
    let beta0:=posBetaForm (.var B) (.var C) .zero (.var U)
    let betaI:=posBetaForm (.var B) (.var C) (.var I) (.var U)
    let betaNext:=posBetaForm (.var B) (.var C) (.succ (.var I)) (.var V)
    let init:=PosForm.ex U (.and beta0 pb)
    let move:=PosForm.bAll I (ts 0) (.ex U (.ex V (.and betaI (.and betaNext ps))))
    let last:=PosForm.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
    .ex B (.ex C (.and init (.and move last)))

theorem compilePos_toForm {n : Nat} (p : PR n) : ∀ ts out,
    (compilePos p ts out).toForm=compile p ts out := by
  induction p with
  | zero=>intros; rfl
  | succ=>intros; rfl
  | proj=>intros; rfl
  | @comp n m f args ih jh =>
    intro ts out
    simp [compilePos,compile,compSyntax,posQuantify_toForm,PosForm.toForm,
      posConjList_toForm,List.map_ofFn,ih]
    have h : (PosForm.toForm ∘ fun i : Fin m=>compilePos (args i) ts (.var (bound ts out+i.val))) =
      (fun i : Fin m=>compile (args i) ts (.var (bound ts out+i.val))) := funext fun i=>jh i _ _
    rw [h]
  | recN base step ih jh =>
    intro ts out
    simp [compilePos,compile,recSyntax,PosForm.toForm,posBetaForm,betaForm,ih,jh]

theorem compilePos_scoped {n : Nat} (p : PR n) : ∀ ts out,
    (compilePos p ts out).WellScoped := by
  induction p with
  | zero=>intros; trivial
  | succ=>intros; trivial
  | proj=>intros; trivial
  | comp f args ih jh =>
    intro ts out
    apply posQuantify_scoped
    constructor
    · apply posConjList_wellScoped
      intro q h
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
      exact jh i _ _
    · exact ih _ _
  | recN base step ih jh =>
    intro ts out
    have hb : 11<bound ts out := boundEleven ts out
    have hi : bound ts out+2∉(ts 0).vars := by
      intro h
      have a:=boundArg ts out 0 _ h
      omega
    simp only [compilePos,PosForm.WellScoped,posBetaForm,Term.vars,List.mem_cons,List.not_mem_nil,or_false,
      true_and,and_true,ih,jh]
    simp [show (11 : Nat) ≠ bound ts out by omega,hi]

theorem numeralDerives {n : Nat} (p : PR n) (xs : Fin n→Nat) :
    Derives (compile p (fun i=>.num (xs i)) (.num (p.eval xs))) := by
  let Q:=compilePos p (fun i=>.num (xs i)) (.num (p.eval xs))
  have eq : Q.toForm=compile p (fun i=>.num (xs i)) (.num (p.eval xs)) := compilePos_toForm _ _ _
  rw [← eq]
  apply PosForm.sigma1_complete
  · rw [eq]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    rcases compile_scope p _ _ v h with h|⟨i,h⟩ <;> simp [vars_num] at h
  · exact compilePos_scoped _ _ _
  · rw [eq,compileCorrect]
    simp [eval_num]

#print axioms compilePos_toForm
#print axioms compilePos_scoped
#print axioms numeralDerives
end PALogic.PRRepresentation
