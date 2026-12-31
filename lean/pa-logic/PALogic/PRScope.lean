import PALogic.PRRepresentation
import PALogic.PAControls

/-! Exact syntactic free-variable scope of the existing primitive
recursive graph compiler. The theorem is purely syntactic. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.PRRepresentation
open Spec.PA Spec.TraceEncoding PATrace PAControls Aperture.Bridge

theorem quantify_free {m lo v : Nat} {p : Form}
    (h : v∈(quantify lo m p).freeVars) :
    v∈p.freeVars ∧ (v<lo ∨ lo+m≤v) := by
  induction m generalizing lo with
  | zero=>exact ⟨h,by omega⟩
  | succ m ih=>
    simp only [quantify,Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne] at h
    obtain ⟨hv,hne⟩:=h
    obtain ⟨hp,hr⟩:=ih hv
    exact ⟨hp,by omega⟩

def InTerms {n : Nat} (ts : Fin n→Term) (out : Term) (v : Nat) : Prop :=
  v∈out.vars ∨ ∃ i, v∈(ts i).vars

theorem compile_scope {n : Nat} (p : PR n) :
    ∀ ts out v, v∈(compile p ts out).freeVars → InTerms ts out v := by
  induction p with
  | zero =>
    intro ts out v h
    exact .inl (by simpa [compile,Form.freeVars,Term.vars] using h)
  | succ =>
    intro ts out v h
    simp only [compile,Form.freeVars,Term.vars,List.mem_append] at h
    exact h.elim (fun h=>.inr ⟨0,h⟩) Or.inl
  | proj i =>
    intro ts out v h
    simp only [compile,Form.freeVars,List.mem_append] at h
    exact h.elim (fun h=>.inr ⟨i,h⟩) Or.inl
  | @comp n m f args ih jh =>
    intro ts out v h
    let lo:=bound ts out
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    change v∈(quantify lo m (.and (conjList (List.ofFn fun i=>compile (args i) ts (zs i)))
      (compile f zs out))).freeVars at h
    obtain ⟨h,range⟩:=quantify_free h
    have nz (i : Fin m) : v∉(zs i).vars := by
      simp [zs,Term.vars]; have := i.isLt; omega
    simp only [Form.and,Form.freeVars,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨g,hg,hv⟩:=freeVars_conjList_subset h
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
      rcases jh i ts (zs i) v hv with h|h
      · exact False.elim (nz i h)
      · exact .inr h
    · rcases ih zs out v h with h|⟨i,h⟩
      · exact .inl h
      · exact False.elim (nz i h)
  | @recN n base step ih jh =>
    intro ts out v h
    let lo:=bound ts out
    let B:=lo+0
    let C:=lo+1
    let I:=lo+2
    let U:=lo+3
    let V:=lo+4
    let rest : Fin n→Term := fun i=>ts i.succ
    let stepArgs : Fin (n+2)→Term := Fin.cases (.var U) (Fin.cases (.var I) rest)
    let pb := compile base rest (.var U)
    let ps := compile step stepArgs (.var V)
    let beta0 := betaForm (.var B) (.var C) .zero (.var U)
    let betaI := betaForm (.var B) (.var C) (.var I) (.var U)
    let betaNext := betaForm (.var B) (.var C) (.succ (.var I)) (.var V)
    let init := Form.ex U (.and beta0 pb)
    let move := Form.bAll I (ts 0) (.ex U (.ex V (.and betaI (.and betaNext ps))))
    let last := Form.ex I (.ex U (.and (.eq (.var I) (ts 0)) (.and betaI (.eq (.var U) out))))
    change v∈(Form.ex B (.ex C (.and init (.and move last)))).freeVars at h
    simp only [Form.ex,Form.and,Form.freeVars,List.mem_filter,List.mem_append,bne_iff_ne] at h
    obtain ⟨⟨h,hc⟩,hb⟩:=h
    rcases h with h|h|h
    · simp only [init,Form.ex,Form.and,Form.freeVars,List.mem_filter,List.mem_append,bne_iff_ne] at h
      obtain ⟨h,hu⟩:=h
      rcases h with h|h
      · have e := freeVars_betaForm_subset h
        simp [Term.vars] at e
        omega
      · rcases ih rest (.var U) v h with h|⟨i,h⟩
        · simp [Term.vars] at h
          contradiction
        · exact .inr ⟨i.succ,h⟩
    · obtain ⟨hi,h⟩:=freeVars_bAll_subset h
      rcases h with h|h
      · exact .inr ⟨0,h⟩
      · simp only [Form.ex,Form.and,Form.freeVars,List.mem_filter,List.mem_append,bne_iff_ne] at h
        obtain ⟨⟨h,hv⟩,hu⟩:=h
        rcases h with h|h|h
        · have e:=freeVars_betaForm_subset h
          simp [Term.vars] at e
          omega
        · have e:=freeVars_betaForm_subset h
          simp [Term.vars] at e
          omega
        · rcases jh stepArgs (.var V) v h with h|⟨i,h⟩
          · simp [Term.vars] at h
            contradiction
          · revert h
            refine Fin.cases ?_ (fun j=>?_) i
            · intro h
              have a : v∈(Term.var U).vars := h
              simp [Term.vars] at a
              contradiction
            · refine Fin.cases ?_ (fun k=>?_) j
              · intro h
                have a : v∈(Term.var I).vars := h
                simp [Term.vars] at a
                contradiction
              · intro h; exact .inr ⟨k.succ,h⟩
    · simp only [last,Form.ex,Form.and,Form.freeVars,List.mem_filter,List.mem_append,bne_iff_ne,Term.vars,List.mem_cons,List.not_mem_nil,or_false] at h
      obtain ⟨⟨h,hu⟩,hi⟩:=h
      rcases h with ((h|h)|h|h|h)
      · contradiction
      · exact .inr ⟨0,h⟩
      · have e:=freeVars_betaForm_subset h
        simp [Term.vars] at e
        omega
      · contradiction
      · exact .inl h

#print axioms compile_scope
end PALogic.PRRepresentation
