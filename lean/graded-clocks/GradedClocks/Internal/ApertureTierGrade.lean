import GradedClocks.Internal.ApertureTierFactor

/-! Colour bounds are syntactic. The hereditary correction of a grade-j
specialization can add only strictly lower positive hit grades. -/
namespace Aperture.Tier.Factor

def Cut.color : Cut → Nat
  | .blank => 0
  | .hit j => j
  | .arr a b => max a.color b.color
  | .all a => a.color

theorem mapColor (j : Nat) (x y : Cut) : (Cut.map j x y).color = max x.color y.color := by
  unfold Cut.map; split <;> rfl

theorem markColor (j c : Nat) (u : Ty) : (mark j c u).color ≤ j := by
  induction u generalizing c with
  | ground => exact Nat.zero_le _
  | var i => rw [mark]; split <;> exact Nat.zero_le _
  | arr a b x y => exact Nat.max_le.mpr ⟨x c,y c⟩
  | all k u i => exact i _
  | app k f u i =>
    simp only [mark,Cut.color,mapColor,Nat.zero_max,Nat.max_zero]
    have := i (localCut j c k)
    split <;> simp only [Cut.color] <;> omega

theorem activeColor (k : Nat) (a : Ty) : (active k a).color ≤ k := by
  simp only [active,Cut.color,mapColor,Nat.zero_max,Nat.max_zero]
  exact Nat.max_le.mpr ⟨Nat.le_refl _,Nat.max_le.mpr ⟨Nat.le_refl _,markColor _ _ _⟩⟩

def P.color : P → Nat
  | .var _ | .z => 0
  | .lam p | .q p | .gen _ p | .replay p | .skip p => p.color
  | .app a b => max a.color b.color
  | .seal p w => max p.color w.color

def Fits (g : Nat) (d : Maps) := ∀ b, (d b).color ≤ g

@[simp] theorem identColor (j : Nat) : (ident j).color = 0 := by cases j <;> rfl

@[simp] theorem compColor (j : Nat) (p q : P) : (comp j p q).color = max p.color q.color := by
  cases j <;> simp [comp,P.color]

@[simp] theorem pointColor (j : Nat) (p : P) : (point j p).color = p.color := by cases j <;> rfl

@[simp] theorem arrColor (p q : P) : (arrMap p q).color = max p.color q.color := by
  simp [arrMap,P.color,Nat.max_comm]

@[simp] theorem allColor (j : Nat) (p : P) : (allMap j p).color = p.color := by
  simp [allMap,P.color]

@[simp] theorem neutralColor (j : Nat) (p q t : P) :
    (neutral j p q t).color = max t.color (max p.color q.color) := by
  simp [neutral, P.color,lift3]

theorem Fits.head {j c k i g : Nat} {d} (h : Fits g d) (b : Bool) :
    (atHead j c k i d b).color ≤ g := by
  unfold atHead; split
  · exact h b
  · simp

theorem Fits.move {g d} (h : Fits g d) (j c : Nat) (u : Ty) : Fits g (move j d c u) := by
  induction u generalizing c with
  | ground => intro b; simp [Factor.move]
  | var => intro b; exact h.head _
  | arr a b i l => intro r; rw [Factor.move,arrColor]; exact Nat.max_le.mpr ⟨i _ _,l _ _⟩
  | all k x i => intro r; rw [Factor.move,allColor]; exact i _ _
  | app k f u i =>
    intro r
    rw [Factor.move,neutralColor,pointColor,pointColor]
    exact Nat.max_le.mpr ⟨h.head _,Nat.max_le.mpr ⟨i _ _,i _ _⟩⟩

theorem Fits.change {g d} (h : Fits g d) (k : Nat) : Fits g (change k d) := by
  intro b; cases b <;> simp [Factor.change,lift3,P.color,h _]

theorem Fits.active {g d y k} (h : Fits g d) (t : Fits g y) (a : Ty) (le : k ≤ g) :
    Fits g (act k a d y) := by
  intro b; cases b
  · have u := Nat.le_trans (activeColor k a) le
    simp [act,forward,P.color]
    have := h false; have := h true; have := t false; omega
  · have u := (h.change k).move k 0 a false
    simp [act,reverse,P.color,lift3]
    exact Nat.max_le.mpr ⟨u,t true⟩

theorem adaptColor (j : Nat) (down : Ty → Ty → Maps) (plug : Ty → Ty → Ty)
    (h : ∀ k, j=k+1 → ∀ a v, Fits k (down v a)) (c : Nat) (a u : Ty) :
    Fits (j-1) (adapt j down plug c a u) := by
  induction u generalizing c a with
  | ground | var => intro b; simp [adapt]
  | arr a u i l =>
    intro b; rw [adapt,arrColor]
    exact Nat.max_le.mpr ⟨i _ _ _,l _ _ _⟩
  | all k u i =>
    intro b; rw [adapt,allColor]; exact i _ _ _
  | app k f u i =>
    intro b
    rw [adapt]
    dsimp
    split
    · rename_i e
      have eq := e.1
      subst j
      apply Fits.active _ (h k rfl _ _) _ (Nat.le_refl _)
      intro s; rw [pointColor]; exact i _ _ _
    · rw [neutralColor,identColor,pointColor,pointColor]
      exact Nat.max_le.mpr ⟨Nat.zero_le _,Nat.max_le.mpr ⟨i _ _ _,i _ _ _⟩⟩

theorem kappaColor (j : Nat) (a u : Ty) : Fits (j-1) (kappa j a u) := by
  induction j generalizing a u with
  | zero => rw [kappa]; exact adaptColor 0 _ _ (fun k e => by contradiction) _ _ _
  | succ j i =>
    rw [kappa]
    apply adaptColor
    intro k e t v b
    have q : j = k := Nat.succ.inj e
    subst k
    exact Nat.le_trans (i v t b) (Nat.sub_le _ _)

def used {Γ m a} : Deriv Γ m a → Nat
  | .var _ | .z => 0
  | .lam d | .q d | .gen d => used d
  | .app d e => max (used d) (used e)
  | .spec (j := j) _ d => max j (used d)

theorem factorColor {Γ m a} (D : Deriv Γ m a) : (factor D).color ≤ used D := by
  induction D with
  | var | z => exact Nat.le_refl _
  | lam _ i | gen _ i | q _ i => exact i
  | app _ _ i l => exact Nat.max_le.mpr ⟨Nat.le_trans i (Nat.le_max_left _ _),
    Nat.le_trans l (Nat.le_max_right _ _)⟩
  | @spec _ _ k u x d i =>
    have c := kappaColor k x u false
    have z := markColor k 0 u
    simp only [factor,used,P.color]
    omega

end Aperture.Tier.Factor
