import TMLibPA.TraceSlots
import TMLibPA.TraceCases

/-! Scoped reference proof for first physical progress of an authenticated
stop. It needs exact at-source state tags for the founder and final
observed transition, and constructs a real Hilbert proof. -/
namespace TMLibPA.TraceBoundary
open BeeperPA.Spec.PA BeeperPA.PAControls
open TMLibPA.Trace3 TMLibPA.TraceWitness
open TMLibPA.TraceInduction TMLibPA.TraceOrder TMLibPA.TraceCases
open TMLibPA.TraceSlots TMLibPA.TraceBeta
set_option autoImplicit false

def rawPre := Term.var 12
def clock := Term.var 1

def tag (index : Term) (code : Nat) : Form :=
  (TMLibPA.Trace3Seed.slot 2 3 index (.num code)).toForm

def firstStepAtZero (action : PosForm) : Form :=
  (TMLibPA.Trace3Seed.withRow pre .zero
    (TMLibPA.Trace3Seed.withRow post (.num 1) action)).toForm

def exactAtom (v w a b : Term) :
    Option (TMLibPA.TraceCases.Proof (.imp (.eq a b) (.eq v w))) :=
  if h : a = v ∧ b = w then some ⟨by rw [h.1,h.2]; exact imp_id _⟩ else none

theorem with_tag_retained (time : Term) (q : Nat) (P : PosForm)
    (fresh12 : SafeSubst 12 (.var 12) (readSlot 12 2 3 time))
    (replaceAt : (readSlot 12 2 3 time).subst 12 (.num q) = tag time q)
    (p12 : 12 ∉ (Form.imp Form.top (tag time q)).freeVars)
    (p13 : 13 ∉ (Form.imp (.and .top (readSlot 12 2 3 time)) (tag time q)).freeVars)
    (p14 : 14 ∉ (Form.imp (.and .top (readSlot 12 2 3 time)) (tag time q)).freeVars)
    (localTag : Derives (.imp P.toForm (.eq rawPre (.num q)))) :
    Derives (.imp (TMLibPA.Trace3Seed.withRow pre time P).toForm (tag time q)) := by
  have step : Derives (.imp Form.top (.imp (TMLibPA.Trace3Seed.withRow pre time P).toForm (tag time q))) := by
    apply open_slot 12 2 3 time _ _ _ p12
    apply open_ignored 13 4 5 time _ _ _ p13
    apply open_ignored 14 6 7 time _ _ _ p14
    let actual := readSlot 12 2 3 time
    let g := Form.and (.and .top actual) P.toForm
    have hs := Derives.eqSubst 12 (.var 12) (.num q) actual fresh12
      (safeSubst_of_vars_nil _ (BeeperPA.PATrace.vars_num _) _)
    rw [form_subst_var_self,replaceAt] at hs
    have eq : Derives (.imp g (.eq rawPre (.num q))) := imp_syl (and_right _ _) localTag
    have old : Derives (.imp g actual) := imp_syl (and_left _ _) (and_right _ _)
    exact discharge_and (imp_mp_ctx (imp_syl eq hs) old)
  exact Derives.mp step (Derives.eqRefl .zero)

def traceBody (founder action observer : PosForm) : Form :=
  Form.and (rowAtZero founder)
    (.and (lawful action clock) (TMLibPA.Trace3Seed.withRow pre clock observer).toForm)

theorem num_neq (a b : Nat) (different : a ≠ b) :
    Derives (.neg (.eq (.num a) (.num b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (different rfl)
    | succ b => exact Derives.mp (contrapos (eq_symm_imp _ _)) (Derives.pa1 (.num b))
  | succ a ih =>
    cases b with
    | zero => exact Derives.pa1 _
    | succ b =>
      exact Derives.mp (contrapos (Derives.pa2 (.num a) (.num b)))
        (ih b (fun eq => different (congrArg Nat.succ eq)))

theorem not_zero_of_different_tags {body : Form} (a b : Nat)
    (founder : Derives (.imp body (tag .zero a)))
    (endTag : Derives (.imp body (tag clock b)))
    (ne : a ≠ b)
    (normalized : (tag clock b).subst 1 .zero = tag .zero b) :
    Derives (.imp body (.neg (.eq clock .zero))) := by
  let z := Form.eq clock .zero
  let eq := Form.eq (.num a) (.num b)
  let ctx := Form.and body z
  have t := Derives.eqSubst 1 (.var 1) .zero (tag clock b)
    (safeSubst_var_self _ _) (safeSubst_of_vars_nil _ rfl _)
  rw [form_subst_var_self,normalized] at t
  have r : Derives (.imp ctx (tag .zero b)) :=
    imp_mp_ctx (imp_syl (and_right _ _) t) (imp_syl (and_left _ _) endTag)
  have u := stock_beta_functional (.var 2) (.var 3) .zero (.num a) (.num b)
    (by decide) (by decide) (by decide)
    (by simp [BeeperPA.PATrace.vars_num]) (by simp [BeeperPA.PATrace.vars_num])
  have merged : Derives (.imp ctx eq) := imp_syl (and_ctx (imp_syl (and_left _ _) founder) r) u
  have bad : Derives (.imp ctx (.neg z)) :=
    imp_syl merged (Derives.mp (ex_falso _ _) (num_neq a b ne))
  exact imp_syl (discharge_and bad)
    (imp_syl (TMLibPA.TraceInduction.preComp _ (dne z)) (clavius (.neg z)))

private def nonzeroOr (u : Term) : Form := .or (.eq u .zero) (.lt .zero u)

theorem nonzero_pos (u : Term) : Derives (nonzeroOr u) := by
  let i := 0
  let p := nonzeroOr (.var i)
  have hs (w : Term) : p.subst i w = nonzeroOr w := by
    simp [p,nonzeroOr,i,Form.or,Form.subst,Term.subst]
  have safe (w : Term) : SafeSubst i w p := by simp [p,nonzeroOr,Form.or,SafeSubst]
  have base : Derives (p.subst i .zero) := by
    rw [hs]
    exact or_inl (Derives.eqRefl .zero)
  have advance : Derives (.imp p (p.subst i (.succ (.var i)))) := by
    rw [hs]
    exact weaken _ (or_inr (zero_lt_succ _))
  have all := Derives.mp (Derives.mp (Derives.ind i p (safe _) (safe _)) base) (Derives.gen i advance)
  have bound := Derives.mp (Derives.allElim i u p (safe _)) all
  rwa [hs] at bound

theorem first_tick_paid {body : Form} (action : PosForm)
    (law : Derives (.imp body (lawful action clock)))
    (positive : Derives (.imp body (.lt .zero clock)))
    (normal : (Form.imp (.lt (.var 10) clock) (rowStep action)).subst 10 .zero =
      .imp (.lt .zero clock) (firstStepAtZero action)) :
    Derives (.imp body (firstStepAtZero action)) := by
  let selector := Form.imp (.lt (.var 10) clock) (rowStep action)
  have h := Derives.allElim 10 .zero selector (safeSubst_of_vars_nil _ rfl _)
  rw [normal] at h
  exact imp_mp_ctx (imp_syl law h) positive

def initialProgress (founder action observer : PosForm) (initialTag : Nat) : Form :=
  let body := traceBody founder action observer
  registers (.and body (.and (.lt .zero clock)
    (.and (tag .zero initialTag) (firstStepAtZero action))))

/-- Machine-neutral proof assembly. The lane supplies actual scoped
founder and terminal color evidence, not finite-run predictions. -/
theorem trace_initial_progress (founder action observer : PosForm) (initialTag finalTag : Nat)
    (start : Derives (.imp (rowAtZero founder) (tag .zero initialTag)))
    (finish : Derives (.imp (TMLibPA.Trace3Seed.withRow pre clock observer).toForm (tag clock finalTag)))
    (ne : initialTag ≠ finalTag)
    (subTag : (tag clock finalTag).subst 1 .zero = tag .zero finalTag)
    (atZero : (Form.imp (.lt (.var 10) clock) (rowStep action)).subst 10 .zero =
      .imp (.lt .zero clock) (firstStepAtZero action)) :
    Derives (.imp (TMLibPA.Trace3Seed.trace founder action observer clock).toForm
      (initialProgress founder action observer initialTag)) := by
  let body := traceBody founder action observer
  have zeroTag : Derives (.imp body (tag .zero initialTag)) :=
    imp_syl (and_left _ _) start
  have final : Derives (.imp body (tag clock finalTag)) :=
    imp_syl (imp_syl (and_right _ _) (and_right _ _)) finish
  have nz := not_zero_of_different_tags initialTag finalTag zeroTag final ne subTag
  have p : Derives (.imp body (.lt .zero clock)) :=
    imp_mp_ctx (weaken _ (nonzero_pos clock)) nz
  have step := first_tick_paid action (imp_syl (and_right _ _) (and_left _ _)) p atZero
  exact apply_on_registers (and_ctx p (and_ctx zeroTag step))

end TMLibPA.TraceBoundary
