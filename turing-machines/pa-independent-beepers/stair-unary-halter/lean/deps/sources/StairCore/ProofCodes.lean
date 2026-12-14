
import StairCore.ObjectCon

namespace StairCore.ObjectCon
open BeeperPA.Spec.PA

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def pairN (a b : Nat) : Nat := (a+b)*(a+b)+a+1

theorem pairN_inj {a b c d : Nat} : pairN a b = pairN c d ↔ a=c ∧ b=d := by
  constructor
  · intro h
    have gap (a b c d : Nat) (h : a+b<c+d) : pairN a b < pairN c d := by
      unfold pairN
      have ha : a ≤ a+b := Nat.le_add_right _ _
      generalize hsa : a+b = s at *
      generalize htc : c+d = t at *
      have hm := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hm
      omega
    have he : a+b=c+d := by
      rcases Nat.lt_trichotomy (a+b) (c+d) with hl|he|hg
      · exact False.elim (Nat.ne_of_lt (gap a b c d hl) h)
      · exact he
      · exact False.elim (Nat.ne_of_lt (gap c d a b hg) h.symm)
    unfold pairN at h
    rw [he] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

theorem pairN_lt (a b : Nat) : a < pairN a b ∧ b < pairN a b := by
  have h : b*(a+b) ≤ (a+b)*(a+b) :=
    Nat.mul_le_mul_right (a+b) (Nat.le_add_left b a)
  cases h0 : a+b with
  | zero =>
    unfold pairN
    rw [h0]
    omega
  | succ k =>
    rw [h0,Nat.mul_succ] at h
    unfold pairN
    rw [h0]
    omega

def termCode : Term → Nat
  | .var i => pairN 0 i
  | .zero => pairN 1 0
  | .succ a => pairN 2 (termCode a)
  | .add a b => pairN 3 (pairN (termCode a) (termCode b))
  | .mul a b => pairN 4 (pairN (termCode a) (termCode b))

def formCode : Form → Nat
  | .eq a b => pairN 0 (pairN (termCode a) (termCode b))
  | .lt a b => pairN 1 (pairN (termCode a) (termCode b))
  | .imp a b => pairN 2 (pairN (formCode a) (formCode b))
  | .neg a => pairN 3 (formCode a)
  | .all i a => pairN 4 (pairN i (formCode a))

theorem termCode_inj {a b : Term} : termCode a = termCode b → a=b := by
  intro h
  induction a generalizing b with
  | var i => cases b <;> simp [termCode,pairN_inj] at h ⊢; exact h
  | zero => cases b <;> simp [termCode,pairN_inj] at h ⊢
  | succ t ih => cases b <;> simp [termCode,pairN_inj] at h ⊢; exact ih h
  | add u v iu iv => cases b <;> simp [termCode,pairN_inj] at h ⊢; exact ⟨iu h.1,iv h.2⟩
  | mul u v iu iv => cases b <;> simp [termCode,pairN_inj] at h ⊢; exact ⟨iu h.1,iv h.2⟩

theorem formCode_inj {a b : Form} : formCode a = formCode b → a=b := by
  intro h
  induction a generalizing b with
  | eq u v => cases b <;> simp [formCode,pairN_inj] at h ⊢; exact ⟨termCode_inj h.1,termCode_inj h.2⟩
  | lt u v => cases b <;> simp [formCode,pairN_inj] at h ⊢; exact ⟨termCode_inj h.1,termCode_inj h.2⟩
  | imp u v iu iv => cases b <;> simp [formCode,pairN_inj] at h ⊢; exact ⟨iu h.1,iv h.2⟩
  | neg u iu => cases b <;> simp [formCode,pairN_inj] at h ⊢; exact iu h
  | all i u iu => cases b <;> simp [formCode,pairN_inj] at h ⊢; exact ⟨h.1,iu h.2⟩

theorem eval_num_small (env : Env) (n : Nat) : (Term.num n).eval env = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Term.num,Term.eval,ih]

theorem eval_pair (env : Env) (a b : Term) :
    (pair a b).eval env = pairN (a.eval env) (b.eval env) := rfl

theorem eval_tagged (env : Env) (k n : Nat) (a : CExpr) :
    ((tagged n a).term k).eval env = pairN n ((a.term k).eval env) := by
  simp [tagged,CExpr.term,eval_pair,eval_num_small]

theorem bottom_code (env : Env) : (bottom.term 0).eval env = formCode Form.bot := by
  simp only [bottom,neg,eqn,tz,tagged,CExpr.term,eval_num_small,eval_pair,Term.eval,
    formCode,termCode,Form.bot]

#print axioms pairN_inj
#print axioms termCode_inj
#print axioms formCode_inj
#print axioms bottom_code

end StairCore.ObjectCon
