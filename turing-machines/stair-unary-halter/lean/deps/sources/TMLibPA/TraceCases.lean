import TMLibPA.TraceOrder

/-! A deliberately incomplete checked fragment for positive source charts.
Only actual PA proof terms can witness an accepted result. A rejected
branch can be false or simply outside the checked syntax. -/
namespace TMLibPA.TraceCases
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness
open TMLibPA.TraceInduction TMLibPA.TraceOrder
set_option autoImplicit false

abbrev Proof (p : Form) := PLift (Derives p)

private theorem bot_elim (goal : Form) : Derives (.imp Form.bot goal) := by
  exact imp_mp_ctx (ex_falso Form.top goal) (weaken _ (Derives.eqRefl .zero))

def check (goal : Form)
    (onEq : (a b : Term) → Option (Proof (.imp (.eq a b) goal)))
    (p : PosForm) : Option (Proof (.imp p.toForm goal)) :=
  match p with
  | .top => none
  | .bot => some ⟨bot_elim _⟩
  | .eq a b => onEq a b
  | .lt _ _ => none
  | .and l r =>
    match check goal onEq l with
    | some h => some ⟨imp_syl (and_left _ _) h.down⟩
    | none => (check goal onEq r).map fun h => ⟨imp_syl (and_right _ _) h.down⟩
  | .or l r => do
    let hl ← check goal onEq l
    let hr ← check goal onEq r
    some ⟨or_elim hl.down hr.down⟩
  | .ex x b =>
    if h : x ∉ goal.freeVars then
      (check goal onEq b).map fun i => ⟨ex_close x h i.down⟩
    else none
  | .bEx x limit b =>
    if h : x ∉ goal.freeVars then
      (check goal onEq b).map fun i =>
        ⟨ex_close x h (imp_syl (and_right _ _) i.down :
          Derives (.imp (.and (.lt (.var x) limit) b.toForm) goal))⟩
    else none
  | .bAll _ _ _ => none

theorem witness {goal : Form}
    {onEq : (a b : Term) → Option (Proof (.imp (.eq a b) goal))}
    {p : PosForm} (h : (check goal onEq p).isSome = true) :
    Derives (.imp p.toForm goal) :=
  ((check goal onEq p).get h).down

/-- Functional atom: two values shown equal remain equal to zero. -/
theorem eq_transfer_zero (a b : Term) :
    Derives (.imp (.eq a b) (.imp (.eq a .zero) (.eq b .zero))) := by
  let p := Form.eq (.var 0) .zero
  exact Derives.eqSubst 0 a b p trivial trivial

def eqAtomForcesZero (pre post : Term) (a b : Term) :
    Option (Proof (.imp (.eq a b) (.imp (.eq pre .zero) (.eq post .zero)))) :=
  if b0 : b = .zero then
    if h : a = post then some ⟨by
      rw [h,b0]
      exact Derives.k1 _ _⟩
    else none
  else if h : a = post ∧ b = pre then some ⟨by
    rw [h.1,h.2]
    exact imp_syl (eq_symm_imp _ _) (eq_transfer_zero _ _)⟩
  else if hp : a = pre then
    match b with
    | .succ t => some ⟨by
      rw [hp]
      exact imp_syl (eq_transfer_zero _ _)
        (TraceInduction.postComp _ (Derives.mp (ex_falso _ _) (Derives.pa1 t)))⟩
    | _ => none
  else none

def eqAtomShowsLive (pre : Term) (a b : Term) :
    Option (Proof (.imp (.eq a b) (.neg (.eq pre .zero)))) :=
  if h : a = pre then
    match b with
    | .succ t => some ⟨by
      rw [h]
      let z := Form.eq pre .zero
      let impossible := Form.eq (.succ t) .zero
      have h : Derives (.imp (.eq pre (.succ t)) (.imp z impossible)) :=
        eq_transfer_zero _ _
      have forbids : Derives (.imp (.imp z impossible) (.neg z)) := by
        let g := Form.imp z impossible
        have notimp : Derives (.imp g (.imp z (.neg z))) :=
          imp_syl (imp_id g) (TraceInduction.postComp _
            (Derives.mp (ex_falso _ _) (Derives.pa1 t)))
        have curryNot : Derives (.imp (Form.imp z (.neg z)) (.neg z)) := by
          exact imp_syl (TraceInduction.preComp _ (dne z)) (clavius (.neg z))
        exact imp_syl notimp curryNot
      exact imp_syl h forbids⟩
    | _ => none
  else none

end TMLibPA.TraceCases