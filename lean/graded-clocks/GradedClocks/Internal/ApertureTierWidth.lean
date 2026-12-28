import GradedClocks.Internal.ApertureTierScan

/-! Wire admission for the literal finite-grade emitter. The width of every
erased wire follows from the source-side request scan; successful execution is
a separate obligation. -/
namespace Aperture.Tier.Factor
open Aperture.Pure Aperture.Tier.Scan

def Cut.depth : Cut → Nat
  | .blank | .hit _ => 0
  | .arr a b => max a.depth b.depth + 1
  | .all a => a.depth + 1

def P.guards : P → Nat
  | .var _ | .z => 0
  | .lam p | .q p | .gen _ p | .replay p | .skip p => p.guards
  | .app a b => max a.guards b.guards
  | .seal p w => max p.guards w.depth

theorem cut_depth {g} (x : Cut) (h : x.color ≤ g) : (cut x h).height = x.depth := by
  induction x <;> simp_all [cut,Graded.Raw.Wire.height,Cut.depth]
  case all _ ih => exact ih h

theorem erase_guards {g} (r : Nat → Nat) (o : Nat) (p : P) (h : p.color ≤ g) :
    (erase r o p h).width = p.guards := by
  induction p generalizing r o <;>
    simp_all [erase,Graded.Raw.Prog.width,P.guards,cut_depth]
  all_goals rename_i ih; exact ih _ _ h

theorem map_depth (k : Nat) (u v : Cut) :
    (Cut.map k u v).depth ≤ max u.depth v.depth + 2 := by
  unfold Cut.map; split <;> simp only [Cut.depth] <;> omega

theorem mark_depth (j c : Nat) (u : Ty) : (mark j c u).depth ≤ ht u := by
  induction u generalizing c with
  | ground => exact Nat.le_refl _
  | var i => rw [mark]; split <;> exact Nat.le_refl _
  | arr a b i l =>
    have := i c; have := l c; simp only [mark,Cut.depth,ht]; omega
  | all k u i => exact Nat.succ_le_succ (i _)
  | app k f u i =>
    let x := mark j (localCut j c k) u
    have b := i (localCut j c k)
    have l := map_depth k x .blank
    have r := map_depth k .blank x
    unfold x at l r
    simp only [mark,Cut.depth,ht] at l r ⊢
    split <;> simp only [Cut.depth] <;> omega

theorem active_depth (k : Nat) (a : Ty) : (active k a).depth ≤ ht a + 4 := by
  have l := map_depth k .blank (.hit k)
  have r := map_depth k (.hit k) .blank
  have m := mark_depth k 0 a
  simp only [Cut.depth] at l r
  simp only [active,Cut.depth]
  omega

def Within (H : Nat) (d : Maps) := ∀ b, (d b).guards ≤ H

@[simp] theorem identGuards (j : Nat) : (ident j).guards = 0 := by cases j <;> rfl

@[simp] theorem compGuards (j : Nat) (p q : P) :
    (comp j p q).guards = max p.guards q.guards := by cases j <;> simp [comp,P.guards]

@[simp] theorem pointGuards (j : Nat) (p : P) : (point j p).guards = p.guards := by
  cases j <;> rfl

@[simp] theorem arrGuards (p q : P) : (arrMap p q).guards = max p.guards q.guards := by
  simp [arrMap,P.guards,Nat.max_comm]

@[simp] theorem allGuards (j : Nat) (p : P) : (allMap j p).guards = p.guards := by
  simp [allMap,P.guards]

@[simp] theorem neutralGuards (j : Nat) (p q t : P) :
    (neutral j p q t).guards = max t.guards (max p.guards q.guards) := by
  simp [neutral,P.guards,lift3]

theorem Within.head {j c k i H : Nat} {d} (h : Within H d) (b : Bool) :
    (atHead j c k i d b).guards ≤ H := by
  unfold atHead; split
  · exact h b
  · simp

theorem Within.move {H d} (h : Within H d) (j c : Nat) (u : Ty) : Within H (move j d c u) := by
  induction u generalizing c with
  | ground => intro b; simp [Factor.move]
  | var => intro b; exact h.head _
  | arr a b i l => intro r; rw [Factor.move,arrGuards]; exact Nat.max_le.mpr ⟨i _ _,l _ _⟩
  | all k x i => intro r; rw [Factor.move,allGuards]; exact i _ _
  | app k f u i =>
    intro r
    rw [Factor.move,neutralGuards,pointGuards,pointGuards]
    exact Nat.max_le.mpr ⟨h.head _,Nat.max_le.mpr ⟨i _ _,i _ _⟩⟩

theorem Within.change {H d} (h : Within H d) (k : Nat) : Within H (change k d) := by
  intro b; cases b <;> simp [Factor.change,lift3,P.guards,h _]

theorem Within.active {H d y k} (h : Within H d) (t : Within H y) (a : Ty)
    (bound : ht a + 4 ≤ H) : Within H (act k a d y) := by
  intro b; cases b
  · have u := Nat.le_trans (active_depth k a) bound
    simp only [act,forward,ite_false,Bool.false_eq_true,P.guards]
    have := h false; have := h true; have := t false; omega
  · have u := (h.change k).move k 0 a false
    simp only [act,reverse,P.guards,lift3,ite_true,Nat.max_zero]
    exact Nat.max_le.mpr ⟨u,t true⟩

theorem adaptGuards {j c H : Nat} {a u : Ty} (down : Ty → Ty → Maps) (plug : Ty → Ty → Ty)
    (hp : ∀ z t v, splice j plug z t v = inst j z t v)
    (lower : ∀ k, j = k+1 → ∀ t v, Req H k 0 t v → Within (H+4) (down t v))
    (h : Req H j c a u) : Within (H+4) (adapt j down plug c a u) := by
  induction u generalizing c a with
  | ground | var => intro b; simp [adapt]
  | arr a u i l =>
    intro b; rw [adapt,arrGuards]
    exact Nat.max_le.mpr ⟨i h.arr.1 _,l h.arr.2 _⟩
  | all k u i => intro b; rw [adapt,allGuards]; exact i h.all _
  | app k f u i =>
    intro b
    rw [adapt]
    dsimp
    split
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      rw [hp]
      apply Within.active _ (lower k rfl _ _ h.active) _ (Nat.add_le_add_right h.bounds.1 _)
      intro s; rw [pointGuards]; exact i h.app _
    · rw [neutralGuards,identGuards,pointGuards,pointGuards]
      exact Nat.max_le.mpr ⟨Nat.zero_le _,Nat.max_le.mpr ⟨i h.app _,i h.app _⟩⟩

theorem kappaGuards {j H : Nat} {a u : Ty} (h : Req H j 0 a u) :
    Within (H+4) (kappa j a u) := by
  induction j generalizing a u with
  | zero =>
    rw [kappa]
    exact adaptGuards _ _ (fun _ _ _ => rfl) (fun k e => by contradiction) h
  | succ j i =>
    rw [kappa]
    apply adaptGuards _ _ (fun _ _ _ => rfl) _ h
    intro k e t v p
    have q : j = k := Nat.succ.inj e
    subst k
    exact i p

theorem factorGuards {Γ m a} (D : Deriv Γ m a) : (factor D).guards ≤ height D + 4 := by
  induction D with
  | var | z => exact Nat.zero_le _
  | lam d i | gen d i => rw [height]; exact Nat.le_trans i (by omega)
  | q d i => exact i
  | app d e i l => rw [factor,P.guards,height]; omega
  | @spec _ _ k u x d i =>
    have r : Req (height (Deriv.spec x d)) k 0 x u := Scan.spec (Nat.le_refl _)
    have a := kappaGuards r false
    have b := Nat.le_trans (mark_depth k 0 u) r.bounds.2.1
    rw [factor,P.guards,P.guards]
    refine Nat.max_le.mpr ⟨a,Nat.max_le.mpr ⟨?_,?_⟩⟩
    · rw [height]; omega
    · omega

theorem programWidth {m : T} (D : Deriv [] m .ground) :
    (program D).width ≤ Scan.height D + 4 := by
  rw [program,erase_guards]
  exact factorGuards D

end Aperture.Tier.Factor
