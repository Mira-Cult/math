import GuardedSequent.Core.Phase
/-! Parameter instantiation and de Bruijn slots. This development is
independent of the stock proof system, the guards and stock semantics. -/
namespace RichGentzen.Internal
variable {k i : Nat} {Γ : List Nat} {a t : E} {K : Kind}

abbrev Ren := Nat → Nat → E

def paint (r : Ren) : E → E
  | .p s j => r s j
  | .slot j => .slot j
  | .zero => .zero
  | .succ x => .succ (paint r x)
  | .add x y => .add (paint r x) (paint r y)
  | .mul x y => .mul (paint r x) (paint r y)
  | .abs s x => .abs s (paint r x)
  | .bot => .bot
  | .eq x y => .eq (paint r x) (paint r y)
  | .ap x y => .ap (paint r x) (paint r y)
  | .neg x => .neg (paint r x)
  | .conj x y => .conj (paint r x) (paint r y)
  | .all s x => .all s (paint r x)

theorem paint_id (t : E) : paint E.p t = t := by
  induction t <;> simp_all [paint]

theorem paint_congr {r q : Ren} (t : E) (w : ∀ s i, i < t.roof → r s i = q s i) :
    paint r t = paint q t := by
  induction t with
  | slot | zero | bot => rfl
  | p s i => exact w s i (Nat.lt_succ_self _)
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp only [paint,ih w]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.roof] at w
    simp only [paint,ih (fun s i g => w s i (Nat.lt_of_lt_of_le g (Nat.le_max_left _ _))),
      jh (fun s i g => w s i (Nat.lt_of_lt_of_le g (Nat.le_max_right _ _)))]

def Typed (k : Nat) (r : Ren) := ∀ s i, s < k → OK k [] (r s i) (.obj s)
variable {r : Ren} {σ τ : Nat → E}

theorem repaint (h : OK k Γ t K) (w : Typed k r) : OK k Γ (paint r t) K := by
  induction h with
  | slot g b => exact .slot g b
  | p b => exact (w _ _ b).extend _
  | zero b => exact .zero b
  | succ _ ih => exact .succ ih
  | add _ _ ih jh => exact .add ih jh
  | mul _ _ ih jh => exact .mul ih jh
  | abs b _ ih => exact .abs b ih
  | bot => exact .bot
  | eq _ _ ih jh => exact .eq ih jh
  | ap _ _ ih jh => exact .ap ih jh
  | neg _ ih => exact .neg ih
  | conj _ _ ih jh => exact .conj ih jh
  | all b _ ih => exact .all b ih

theorem closed (h : OK k Γ t K) (σ : Nat → E) (d : Nat) (w : Γ.length ≤ d) :
    E.close σ d t = t := by
  induction h generalizing d with
  | @slot Γ j s g _ =>
    have u := (List.getElem?_eq_some_iff.mp g).choose
    simp [E.close,show j < d by omega]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.close,ih d w]
  | abs _ _ ih | all _ _ ih => simp [E.close,ih _ (Nat.succ_le_succ w)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.close,ih d w,jh d w]

theorem close_agree (h : OK k Γ t K) (d : Nat)
    (w : ∀ i, i+d < Γ.length → σ i = τ i) : E.close σ d t = E.close τ d t := by
  induction h generalizing d with
  | @slot Γ j s g _ =>
    have u := (List.getElem?_eq_some_iff.mp g).choose
    simp only [E.close]; split
    · rfl
    · exact w _ (by omega)
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [E.close,ih d w]
  | abs _ _ ih | all _ _ ih =>
    simp only [E.close,ih (d+1) (fun j e => w j (by simp only [List.length_cons] at e; omega))]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.close,ih d w,jh d w]

theorem paint_sub (w : Typed k r) (h : OK k Γ a K) (ht : OK k [] t (.obj i))
    (d l : Nat) (e : τ d = paint r t) (b : ∀ j, j ≠ d → τ j = σ j) :
    E.close σ l (paint r (E.plug t (d+l) a)) = E.close τ l (paint r a) := by
  induction h generalizing l with
  | @slot Γ j s g _ =>
    by_cases u : j = d+l
    · subst j
      simp only [E.plug,↓reduceIte]
      rw [closed (repaint ht w) _ _ (by simp)]
      simp only [paint,E.close,show ¬d+l < l by omega,↓reduceIte, Nat.add_sub_cancel,e]
    · simp only [E.plug,u,↓reduceIte,paint,E.close]
      split
      · rfl
      · exact (b _ (by omega)).symm
  | p v =>
    simp only [E.plug,paint]
    rw [closed (w _ _ v) _ _ (by simp),closed (w _ _ v) _ _ (by simp)]
  | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [E.plug,paint,E.close,ih l]
  | abs _ _ ih | all _ _ ih =>
    simp only [E.plug,paint,E.close,show d+l+1 = d+(l+1) from Nat.add_assoc _ _ _, ih (l+1)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.plug,paint,E.close,ih l,jh l]

theorem opened {a : E} {s : Nat} (ha : OK k [s] a .fm) (ht : OK k [] t (.obj s)) :
    OK k [] (E.plug t 0 a) .fm := by
  let st : Nat → E := fun _ => E.zero
  have eq := E.beta_close st (fun _ _ _ => rfl) 0 t a
  rw [closed ha st 1 (by simp)] at eq
  rw [eq]
  apply ha.close_aux [] [s] rfl
  rintro (_|i) l b
  · simp at b; subst l; exact ht
  · simp at b

end RichGentzen.Internal
