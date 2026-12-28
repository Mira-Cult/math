import NativeLazyChartReceipt

namespace NativeLazyReceipt

/-! Local determinism does not require well-foundedness, acyclic chart
    codes, or completeness of the chart priorRows. Lean candidate. -/

theorem Member.det {D c t b b'} (h : Member D c t b)
    (k : Member D c t b') : b = b' := by
  induction h generalizing b' with
  | base e =>
      cases k with
      | base _ => rfl
      | elem e' _ => simp [e] at e'
      | union e' _ _ => simp [e] at e'
  | elem e h ih =>
      cases k with
      | base e' => simp [e] at e'
      | elem e' k =>
          have q := Option.some.inj (e.symm.trans e')
          injection q
          subst_vars
          exact ih k
      | union e' _ _ => simp [e] at e'
  | union e s h ih =>
      cases k with
      | base e' => simp [e] at e'
      | elem e' _ => simp [e] at e'
      | union e' s' k =>
          have q := Option.some.inj (e.symm.trans e')
          injection q
          subst_vars
          have q' := Option.some.inj (s.symm.trans s')
          subst_vars
          exact ih k

theorem FLocal.det {D c a b t u v} (h : FLocal D c a b t u)
    (k : FLocal D c a b t v) : u = v := by
  induction h generalizing v with
  | inactive h =>
      cases k with
      | inactive _ => rfl
      | leaf k => cases (Member.det h k)
      | node k _ _ _ => cases (Member.det h k)
  | leaf h =>
      cases k with
      | inactive k => cases (Member.det h k)
      | leaf _ => rfl
  | node h hx hy hz ihx ihy ihz =>
      cases k with
      | inactive k => cases (Member.det h k)
      | node _ kx ky kz =>
          have ex := ihx kx
          have ey := ihy ky
          subst_vars
          exact ihz kz

end NativeLazyReceipt
