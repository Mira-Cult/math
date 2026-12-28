import PRALogic.Model
import PRALogic.Syntax

/-! Formula and term valuation, substitution and quantifier-free matrix recognition. -/
namespace Aperture.PRA.Object
open Bridge

variable {M : Type} [Ops M] {k : Nat}

def Tm.val (ν : Nat → M) : Tm → M
  | .var i => ν i
  | .op f v => eval f (fun i => (v i).val ν)

def Fm.holds (ν : Nat → M) : Fm → Prop
  | .eq t u => t.val ν = u.val ν
  | .bot => False
  | .imp p q => p.holds ν → q.holds ν

theorem valPush (ν : Nat → M) (x : Tm) (v : Fin k → Tm) :
    (fun i => (push x v i).val ν) = push (x.val ν) (fun i => (v i).val ν) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem valNil (ν : Nat → M) :
    (fun i : Fin 0 => Tm.val ν (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i

theorem Tm.valZero (ν : Nat → M) : Tm.zero.val ν = Z := by
  rw [zero,val,valNil]; rfl

theorem Tm.valOne (ν : Nat → M) (f : PR 1) (t : Tm) :
    (one f t).val ν = at1 f (t.val ν) := by
  rw [one,val,valPush,valNil]; rfl

theorem Tm.valTwo (ν : Nat → M) (f : PR 2) (t u : Tm) :
    (two f t u).val ν = at2 f (t.val ν) (u.val ν) := by
  rw [two,val,valPush,valPush,valNil]; rfl

theorem Tm.valThree (ν : Nat → M) (f : PR 3) (t u v : Tm) :
    (three f t u v).val ν = at3 f (t.val ν) (u.val ν) (v.val ν) := by
  rw [three,val,valPush,valPush,valPush,valNil]; rfl

theorem Tm.valSucc (ν : Nat → M) (t : Tm) : t.succ.val ν = S (t.val ν) := valOne _ _ _

theorem Fm.holdsNeg (ν : Nat → M) (p : Fm) : p.neg.holds ν ↔ ¬ p.holds ν := Iff.rfl

theorem Fm.holdsConj (ν : Nat → M) (p q : Fm) :
    (p.conj q).holds ν ↔ p.holds ν ∧ q.holds ν := by
  classical
  change (¬ (p.holds ν → ¬ q.holds ν)) ↔ _
  exact ⟨fun h => ⟨Classical.byContradiction (fun a => h (fun p => False.elim (a p))),
    Classical.byContradiction (fun b => h (fun _ => b))⟩,fun h t => t h.1 h.2⟩

theorem Fm.holdsDisj (ν : Nat → M) (p q : Fm) :
    (p.disj q).holds ν ↔ p.holds ν ∨ q.holds ν := by
  change (¬ p.holds ν → q.holds ν) ↔ _
  exact ⟨fun h => (Classical.em (p.holds ν)).imp_right h,
    fun a b => a.elim (fun c => False.elim (b c)) id⟩

theorem Tm.valSub (ν : Nat → M) (σ : Nat → Tm) (t : Tm) :
    (t.sub σ).val ν = t.val (fun i => (σ i).val ν) := by
  induction t with
  | var => rfl
  | op f v ih =>
    rw [sub,val,val]
    exact congrArg (eval f) (funext ih)

theorem Fm.holdsSub (ν : Nat → M) (σ : Nat → Tm) (p : Fm) :
    (p.sub σ).holds ν ↔ p.holds (fun i => (σ i).val ν) := by
  induction p with
  | eq => simp only [sub,holds,Tm.valSub]
  | bot => rfl
  | imp p q hp hq => simp only [sub,holds,hp,hq]

theorem Fm.holdsPlug (ν : Nat → M) (t : Tm) (p : Fm) :
    (p.plug t).holds ν ↔ p.holds (extend (t.val ν) ν) := by
  rw [plug,holdsSub]
  have h : (fun i => (extend t Tm.var i).val ν) = extend (t.val ν) ν := by
    funext i; cases i <;> rfl
  rw [h]

def Agree (ν μ : Nat → M) (k : Nat) := ∀ i, i < k → ν i = μ i

omit [Ops M] in
theorem Agree.mono {ν μ : Nat → M} {n m : Nat} (h : Agree ν μ n)
    (e : m ≤ n) : Agree ν μ m := fun i a => h i (Nat.lt_of_lt_of_le a e)

theorem Tm.valAgree (ν μ : Nat → M) (t : Tm) (h : Agree ν μ t.bound) :
    t.val ν = t.val μ := by
  induction t with
  | var i => exact h i (Nat.lt_succ_self _)
  | op f v ih =>
    rw [val,val]
    exact congrArg (eval f) (funext fun i => ih i
      (h.mono (leSup (fun j => (v j).bound) i)))

theorem Fm.holdsAgree (ν μ : Nat → M) (p : Fm) (h : Agree ν μ p.bound) :
    p.holds ν ↔ p.holds μ := by
  induction p with
  | eq t u =>
    rw [holds,holds,t.valAgree ν μ (h.mono (Nat.le_max_left _ _)),
      u.valAgree ν μ (h.mono (Nat.le_max_right _ _))]
  | bot => rfl
  | imp p q hp hq =>
    rw [holds,holds,hp (h.mono (Nat.le_max_left _ _)),hq (h.mono (Nat.le_max_right _ _))]

theorem Tm.isTerm (ν : Nat → M) (t : Tm) : Term (fun x => t.val (extend x ν)) := by
  induction t with
  | var i =>
    cases i
    · exact .arg
    · exact .par _
  | op f v ih => exact Term.call f ih

theorem Fm.isQF (ν : Nat → M) (p : Fm) : QF (fun x => p.holds (extend x ν)) := by
  induction p with
  | eq t u => exact .eq (t.isTerm ν) (u.isTerm ν)
  | bot => exact .bot
  | imp _ _ hp hq => exact .imp hp hq


end Aperture.PRA.Object
