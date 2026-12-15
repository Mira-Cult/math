import TMLibPA.BetaNewNumerator

namespace TMLibPA.BetaSpecifier
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds
open TMLibPA.RelationalLet TMLibPA.BetaWrite TMLibPA.BetaAppend TMLibPA.BetaNewNumerator
open TMLibPA.Euclidean TMLibPA.BetaInverse TMLibPA.LargeDivisible
set_option autoImplicit false

theorem exists_ctx (x : Nat) {g p q : Form} (gf : x ∉ g.freeVars)
    (h : Derives (.imp g (.imp p q))) :
    Derives (.imp g (.imp (.ex x p) (.ex x q))) := by
  have introQ := ex_enter x (.var x) q (safeSubst_var_self _ _)
  rw [form_subst_var_self] at introQ
  have local0 := imp_syl h (postComp p introQ)
  have fresh : x ∉ (Form.imp g (.ex x q)).freeVars := by
    simp [Form.freeVars,Form.ex,gf]
  exact imp_swap (from_exists x fresh (imp_swap local0))

abbrev L := Term.var 0
abbrev now := Term.var 4
abbrev B := Term.var 2
abbrev C := Term.var 3
abbrev A := Term.var 5
abbrev Bnew := Term.var 8
abbrev idx := Term.var 11
abbrev val := Term.var 18

def divisorCover (lim : Term) : Form := .bAll 6 lim (Divides 7 (.succ (.var 6)) C)
def spec (R : Form) : Form := .bAll 11 L (.bEx 18 A R)
def slotAt (i b : Term) : Form := boundedSlot 21 b (betaM (.succ i) C) val
def rowBody (R : Form) (i b : Term) : Form := .and R (slotAt i b)
def cell (R : Form) (i b : Term) : Form := .bEx 18 A (rowBody R i b)
def chart (R : Form) (lim b : Term) : Form := .bAll 11 lim (cell R idx b)
def sheet (R : Form) (lim : Term) : Form := .ex 2 (chart R lim B)
def bankAssumptions (R : Form) : Form := .and (spec R) (.and (divisorCover L) (.lt A C))

/-- Syntactic interface, not a semantic promise about the offered
relation. These are the exact freshness roles used by the bank builder. -/
structure WellScoped (R : Form) : Prop where
  newClock : 4 ∉ R.freeVars
  oldBank : 2 ∉ R.freeVars
  newBank : 8 ∉ R.freeVars
  coefficient : 3 ∉ R.freeVars
  safeClock : SafeSubst 11 now R
  safeBank : SafeSubst 2 Bnew R
  safeLimit : SafeSubst 4 L R

theorem cover_shorten :
    Derives (.imp (.lt now L) (.imp (divisorCover L) (divisorCover now))) := by
  let D := Form.and (.lt now L) (divisorCover L)
  let Q := Form.and D (.lt (.var 6) now)
  let p := Divides 7 (.succ (.var 6)) C
  have H := Derives.allElim 6 (.var 6) (.imp (.lt (.var 6) L) p) (safeSubst_var_self _ _)
  rw [form_subst_var_self] at H
  have O : Derives (.imp Q (.lt (.var 6) L)) :=
    imp_mp_ctx (imp_syl (and_right _ _) (ltTrans _ _ _))
      (imp_syl (and_left _ _) (and_left _ _))
  have re : Derives (.imp Q p) :=
    imp_mp_ctx (imp_syl (imp_syl (and_left _ _) (and_right _ _)) H) O
  exact discharge_and (to_context_all 6 (by decide) (discharge_and re))

theorem target_range :
    Derives (.imp (.lt val A) (.imp (.lt A C) targetRange)) := by
  have H : Derives (lex C (.mul (.succ now) C)) :=
    .mp (lt_rw_right _ (congr_succ (mul_comm_explicit _ _)))
      (.mp (lt_rw_right _ (congr_succ (eq_symm (.pa6 C now)))) (right_le_add _ _))
  exact imp_syl (ltTrans _ _ _) (postComp _ (.mp (imp_swap (ltTrans _ _ _)) H))

theorem spec_open (R : Form) (hr : WellScoped R) :
    Derives (.imp (spec R) (.imp (.lt now L) (.bEx 18 A (R.subst 11 now)))) := by
  let p := Form.imp (.lt idx L) (.bEx 18 A R)
  have H := Derives.allElim 11 now p (show SafeSubst 11 now p from
    ⟨trivial,Or.inr ⟨by decide,trivial,hr.safeClock⟩⟩)
  have S : p.subst 11 now = .imp (.lt now L) (.bEx 18 A (R.subst 11 now)) := rfl
  rwa [S] at H

theorem publishRight (R : Form) (freshAnd : Form)
    (r : Derives (.imp freshAnd (.lt val A)))
    (p : Derives (.imp freshAnd (R.subst 11 now)))
    (q : Derives (.imp freshAnd (slotAt now Bnew))) :
    Derives (.imp freshAnd ((cell R idx Bnew).subst 11 now)) := by
  let Z := Form.and (.lt val A) (.and (R.subst 11 now) (slotAt now Bnew))
  have H := ex_enter 18 val Z (safeSubst_var_self _ _)
  rw [form_subst_var_self] at H
  exact imp_syl (and_context r (and_context p q)) H

theorem preserveOld (R : Form)
    (outer : Form)
    (ha : Derives (.imp outer (savedRows Bnew)))
    (hb : Derives (.imp outer (chart R now B)))
    (hc : Derives (.imp outer (Form.lt idx now)))
    (hr : 18 ∉ outer.freeVars) :
    Derives (.imp outer (cell R idx Bnew)) := by
  let pred := Form.imp (.lt idx now) (.all 9 (.imp
    (boundedSlot 21 B indexMod (.var 9))
    (boundedSlot 21 Bnew indexMod (.var 9))))
  have H := Derives.allElim 11 idx pred (safeSubst_var_self _ _)
  rw [form_subst_var_self] at H
  have use := imp_mp_ctx (imp_syl ha H) hc
  let p := Form.imp (boundedSlot 21 B indexMod (.var 9))
    (boundedSlot 21 Bnew indexMod (.var 9))
  have H2 := Derives.allElim 9 val p ((safeCheck_exact _ _ _).mp (by decide))
  have transfer : Derives (.imp outer (.imp (slotAt idx B) (slotAt idx Bnew))) :=
    imp_syl use H2
  let Q := Form.and (.lt val A) (rowBody R idx B)
  let Q' := Form.and (.lt val A) (rowBody R idx Bnew)
  let G := Form.and outer Q
  have rr : Derives (.imp G (.lt val A)) := imp_syl (and_right _ _) (and_left _ _)
  have R0 : Derives (.imp G R) := imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_left _ _)
  have S : Derives (.imp G (slotAt idx Bnew)) :=
    imp_mp_ctx (imp_syl (and_left _ _) transfer)
      (imp_syl (imp_syl (and_right _ _) (and_right _ _)) (and_right _ _))
  have w : Derives (.imp G Q') := and_context rr (and_context R0 S)
  have opened : Derives (.imp outer (.imp (cell R idx B) (cell R idx Bnew))) :=
    exists_ctx 18 hr (discharge_and w)
  have H3 := Derives.allElim 11 idx (.imp (.lt idx now) (cell R idx B)) (safeSubst_var_self _ _)
  rw [form_subst_var_self] at H3
  exact imp_mp_ctx opened (imp_mp_ctx (imp_syl hb H3) hc)

def requested (R : Form) : Form := .and (.lt val A) (R.subst 11 now)
def successorInput (R : Form) : Form :=
  .and (.and (chart R now B) (newNumeratorBody Bnew)) (requested R)

theorem chartOpening (R : Form) (hr : WellScoped R) (lim : Term) :
    (chart R lim B).subst 2 Bnew = chart R (lim.subst 2 Bnew) Bnew := by
  simp [chart,cell,rowBody,slotAt,betaM,boundedSlot,Form.bAll,Form.bEx,Form.ex,
    Form.and,Form.subst,Term.subst,form_subst_fixed _ _ _ hr.oldBank]

theorem chartShift (R : Form) (hr : WellScoped R) (to : Term) :
    (sheet R now).subst 4 to = sheet R to := by
  simp [sheet,chart,cell,rowBody,slotAt,betaM,boundedSlot,Form.bAll,Form.bEx,Form.ex,
    Form.and,Form.subst,Term.subst,form_subst_fixed _ _ _ hr.newClock]

theorem launch (R : Form) (hr : WellScoped R) : Derives (sheet R .zero) := by
  have h := ex_enter 2 .zero (chart R .zero B) (safeSubst_of_vars_nil _ rfl _)
  have S : (chart R .zero B).subst 2 .zero = chart R .zero .zero := by
    simp [chart,cell,rowBody,slotAt,betaM,boundedSlot,Form.bAll,Form.bEx,Form.ex,
      Form.and,Form.subst,Term.subst,form_subst_fixed _ _ _ hr.oldBank]
  rw [S] at h
  exact .mp h (.gen 11 (.mp (ex_falso _ _) (.ltZero _)))

theorem move_chart (R : Form) (hr : WellScoped R) :
    Derives (.imp (successorInput R) (sheet R (.succ now))) := by
  let G := successorInput R
  let P := cell R idx Bnew
  let oldG := Form.and (chart R now B) (savedRows Bnew)
  let Q := Form.and oldG (.lt idx now)
  have oldR : Derives (.imp Q P) :=
    preserveOld R Q (imp_syl (and_left _ _) (and_right _ _))
      (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _) (by
        simp [Q,oldG,chart,savedRows,cell,slotAt,rowBody,indexMod,betaM,boundedSlot,
         Form.and,Form.bAll,Form.bEx,Form.ex,Form.freeVars,Term.vars])
  have old : Derives (.imp G (.imp (.lt idx now) P)) :=
    imp_syl (and_context (imp_syl (and_left _ _) (and_left _ _))
      (imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_left _ _))) (discharge_and oldR)
  have new0 : Derives (.imp G (P.subst 11 now)) := publishRight R G
    (imp_syl (and_right _ _) (and_left _ _))
    (imp_syl (and_right _ _) (and_right _ _))
    (imp_syl (imp_syl (and_left _ _) (and_right _ _)) (and_right _ _))
  have Safe : SafeSubst 11 now P := by
    exact Or.inr ⟨by decide,trivial,hr.safeClock,trivial,Or.inr ⟨by decide,trivial,trivial⟩⟩
  have E := Derives.eqSubst 11 now idx P Safe (safeSubst_var_self _ _)
  rw [form_subst_var_self] at E
  have newEq : Derives (.imp G (.imp (.eq idx now) P)) :=
    imp_syl new0 (imp_swap (imp_syl (eq_symm_imp _ _) E))
  let K := Form.and G (.lt idx (.succ now))
  have both : Derives (.imp K P) :=
    or_ctx (imp_syl (and_right _ _) (iff_mp (.ltSucc _ _))) (imp_syl (and_left _ _) old)
      (imp_syl (and_left _ _) newEq)
  have hFin : 11 ∉ G.freeVars := by
    have r := subst_removes_bound 11 R now (by decide)
    simp [G,successorInput,chart,newNumeratorBody,savedRows,nextMod,
      requested,boundedSlot,Form.bAll,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,r]
  have full : Derives (.imp G (chart R (.succ now) Bnew)) :=
    to_context_all 11 hFin (discharge_and both)
  have safeB : SafeSubst 2 Bnew (chart R (.succ now) B) := by
    exact Or.inr ⟨by decide,trivial,Or.inr ⟨by decide,trivial,hr.safeBank,trivial,
      Or.inr ⟨by decide,trivial,trivial⟩⟩⟩
  have emit := ex_enter 2 Bnew (chart R (.succ now) B) safeB
  rw [chartOpening R hr] at emit
  exact imp_syl full emit

theorem term_fresh_after (j x : Nat) (a t : Term) (ha : j ∉ a.vars) (ht : j ∉ t.vars) :
    j ∉ (a.subst x t).vars := by
  induction a with
  | zero => simp [Term.subst,Term.vars]
  | var i =>
    by_cases h : i=x
    · simp [Term.subst,h,ht]
    · simpa [Term.subst,h] using ha
  | succ a ih => exact ih ha
  | add a b ia ib | mul a b ia ib =>
    simp only [Term.vars,List.mem_append,not_or] at ha
    simp [Term.subst,Term.vars,ia ha.1,ib ha.2]

theorem form_fresh_after (j x : Nat) (a : Form) (t : Term)
    (ha : j ∉ a.freeVars) (ht : j ∉ t.vars) : j ∉ (a.subst x t).freeVars := by
  induction a with
  | eq a b | lt a b =>
    simp only [Form.freeVars,List.mem_append,not_or] at ha
    simp [Form.subst,Form.freeVars,term_fresh_after j x a t ha.1 ht,
      term_fresh_after j x b t ha.2 ht]
  | neg a ih => exact ih ha
  | imp a b ia ib =>
    simp only [Form.freeVars,List.mem_append,not_or] at ha
    simp [Form.subst,Form.freeVars,ia ha.1,ib ha.2]
  | all y a ih =>
    by_cases he : y=x
    · simpa [Form.subst,he] using ha
    · by_cases je : j=y
      · simp [Form.subst,he,Form.freeVars,je]
      · have a0 : j ∉ a.freeVars := fun h => ha (by simp [Form.freeVars,h,je])
        simp [Form.subst,he,Form.freeVars,ih a0]

theorem bank_step (R : Form) (hr : WellScoped R) :
    Derives (.imp (bankAssumptions R) (.imp (.lt now L) (.imp (sheet R now) (sheet R (.succ now))))) := by
  let g := Form.and (bankAssumptions R) (.lt now L)
  let P := Form.and g (chart R now B)
  let past := Form.and P (requested R)
  let carry := Form.and past (newNumeratorBody Bnew)
  let goal := sheet R (.succ now)
  have aim : Derives (.imp carry goal) := by
    have C0 : Derives (.imp carry (chart R now B)) :=
      imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_right _ _)
    have C1 : Derives (.imp carry (requested R)) := imp_syl (and_left _ _) (and_right _ _)
    exact imp_syl (and_context (and_context C0 (and_right _ _)) C1) (move_chart R hr)
  have chose : Derives (.imp freshBank (.imp past goal)) := by
    apply from_exists 8 ?_ (imp_swap (discharge_and aim))
    simp [past,P,g,goal,sheet,chart,cell,requested,bankAssumptions,spec,divisorCover,rowBody,slotAt,
     betaM,boundedSlot,Divides,Form.bAll,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,
     hr.newBank]
    -- Substitution can only add the actual bound numeral identifier 4.
    exact form_fresh_after 8 11 R now hr.newBank (by decide)
  have available : Derives (.imp past freshBank) := by
    have gp : Derives (.imp past g) := imp_syl (and_left _ _) (and_left _ _)
    have fixed : Derives (.imp past (bankAssumptions R)) := imp_syl gp (and_left _ _)
    have cut : Derives (.imp past (divisorCover now)) :=
      imp_mp_ctx (imp_syl (imp_syl gp (and_right _ _)) cover_shorten)
        (imp_syl (imp_syl fixed (and_right _ _)) (and_left _ _))
    have r : Derives (.imp past targetRange) :=
      imp_mp_ctx (imp_syl (imp_syl (and_right _ _) (and_left _ _)) target_range)
        (imp_syl (imp_syl fixed (and_right _ _)) (and_right _ _))
    exact imp_syl (and_context cut r) append_with_good_coefficient
  have build : Derives (.imp past goal) := imp_mp_ctx (imp_syl available chose) (imp_id past)
  have hide18 : Derives (.imp (.bEx 18 A (R.subst 11 now)) (.imp P goal)) := by
    have hf : 18 ∉ (Form.imp P goal).freeVars := by
      simp [P,g,goal,sheet,chart,cell,bankAssumptions,spec,divisorCover,rowBody,slotAt,betaM,
       boundedSlot,Divides,Form.bAll,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars]
    exact from_exists 18 hf (imp_swap (discharge_and build))
  have r : Derives (.imp P (.bEx 18 A (R.subst 11 now))) :=
    imp_mp_ctx (imp_syl (imp_syl (imp_syl (and_left _ _) (and_left _ _)) (and_left _ _)) (spec_open R hr))
      (imp_syl (and_left _ _) (and_right _ _))
  have mat : Derives (.imp P goal) := imp_mp_ctx (imp_syl r hide18) (imp_id P)
  have f2 : 2 ∉ (Form.imp g goal).freeVars := by
    simp [g,goal,sheet,bankAssumptions,spec,divisorCover,Divides,
      Form.bAll,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,hr.oldBank]
  have last := from_exists 2 f2 (imp_swap (discharge_and mat))
  exact discharge_and (imp_swap last)

theorem fixed_coefficient_bank (R : Form) (hr : WellScoped R) :
    Derives (.imp (bankAssumptions R) (sheet R L)) := by
  let g := bankAssumptions R
  let F := sheet R now
  let body := Form.imp (.lt now (.succ L)) F
  have freshG : 4 ∉ g.freeVars := by
    simp [g,bankAssumptions,spec,divisorCover,Divides,Form.bAll,Form.bEx,Form.ex,
      Form.and,Form.freeVars,Term.vars,hr.newClock]
  have base : Derives (.imp g (F.subst 4 .zero)) := by
    rw [chartShift R hr]; exact weaken _ (launch R hr)
  have step : Derives (.imp g (.imp (.lt now L) (.imp F (F.subst 4 (.succ now))))) := by
    rw [chartShift R hr]; exact bank_step R hr
  have allI := TMLibPA.BoundedObjectInduction.bounded 4 g F L freshG (by decide) base step
  have use : SafeSubst 4 L body := by
    exact ⟨trivial,Or.inr ⟨by decide,Or.inr ⟨by decide,trivial,Or.inr
      ⟨by decide,trivial,hr.safeLimit,trivial,Or.inr ⟨by decide,trivial,trivial⟩⟩⟩⟩⟩
  have atL := Derives.allElim 4 L body use
  have sub : body.subst 4 L = .imp (.lt L (.succ L)) (sheet R L) := by
    exact congrArg (Form.imp (.lt L (.succ L))) (chartShift R hr L)
  rw [sub] at atL
  exact imp_mp_ctx (imp_syl allI atL) (weaken _ (lt_succ_self _))

def admittedCoeff : Form := .and (divisorCover L) (.lt A C)

theorem choose_coefficient : Derives (.ex 3 admittedCoeff) := by
  let c1 := Term.var 1
  let i6 := Term.var 6
  let oldP := Form.and (.lt A c1) (dividesEarlier L c1)
  let newP := Form.and (.bAll 6 L (Divides 7 (.succ i6) c1)) (.lt A c1)
  let requestOld := Form.imp (.lt (.var 2) L) (Divides 3 (.succ (.var 2)) c1)
  have openI : Derives (.imp (dividesEarlier L c1) (.imp (.lt i6 L) (Divides 3 (.succ i6) c1))) :=
    Derives.allElim 2 i6 requestOld ((safeCheck_exact _ _ _).mp (by decide))
  have rebind : Derives (.imp (Divides 3 (.succ i6) c1) (Divides 7 (.succ i6) c1)) :=
    from_exists 3 (by decide) (divides_intro 7 (.succ i6) c1 (.var 3) (by decide) (by decide))
  have A1 : Derives (.imp oldP (.bAll 6 L (Divides 7 (.succ i6) c1))) :=
    to_context_all 6 (by decide) (imp_syl (imp_syl (and_right _ _) openI) (postComp _ rebind))
  have next := and_context A1 (and_left _ _)
  have introC := ex_enter 3 c1 admittedCoeff ((safeCheck_exact _ _ _).mp (by decide))
  have step : Derives (.imp (Form.ex 1 oldP) (.ex 3 admittedCoeff)) :=
    from_exists 1 (by decide) (imp_syl next introC)
  let p4 := Form.all 0 (large (.var 0))
  have L4 := Derives.mp (Derives.allElim 4 A p4 ((safeCheck_exact _ _ _).mp (by decide))) large_divisible
  have L0 : Derives (.all 0 (.ex 1 oldP)) := L4
  have source : Derives (.ex 1 oldP) := by
    have H := Derives.mp (Derives.allElim 0 L (.ex 1 oldP) (safeSubst_var_self _ _)) L0
    rwa [form_subst_var_self] at H
  exact .mp step source

def bank (R : Form) : Form := .ex 3 (sheet R L)

/-- Genuine finite β bank construction **inside** stock PA. Every index
below L has an admitted witness below A by the caller relation. A single
numerator and coefficient jointly encode witnesses of that same caller
relation at the original index; no external CRT, model truth, or choice
axiom is used to obtain the Hilbert derivation. -/
theorem arbitrary_bounded_bank (R : Form) (hr : WellScoped R) :
    Derives (.imp (spec R) (bank R)) := by
  have H0 : Derives (.imp (sheet R L) (bank R)) := by
    have H1 := ex_enter 3 C (sheet R L) (safeSubst_var_self _ _)
    rwa [form_subst_var_self] at H1
  have conditional : Derives (.imp admittedCoeff (.imp (spec R) (bank R))) :=
    imp_swap (discharge_and (imp_syl (fixed_coefficient_bank R hr) H0))
  have noFree : 3 ∉ (Form.imp (spec R) (bank R)).freeVars := by
    simp [spec,bank,Form.bAll,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,hr.coefficient]
  exact .mp (from_exists 3 noFree conditional) choose_coefficient

def diagonal : Form := .eq val idx

theorem checked_diagonal : WellScoped diagonal :=
  ⟨by decide,by decide,by decide,by decide,trivial,trivial,trivial⟩

/-- Independent complete client: for arbitrary L≤A, publish one
beta bank for the entire diagonal (i ↦ i) below L, not a family
of separately authorized finite numeral examples. -/
theorem diagonal_bank :
    Derives (.all 5 (.all 0 (.imp (lex L A) (bank diagonal)))) := by
  let G := lex L A
  let Q := Form.and (.lt val A) diagonal
  have h : SafeSubst 18 idx Q := ⟨trivial,trivial⟩
  have O := ex_enter 18 idx Q h
  have O' : Derives (.imp (.and (.lt idx A) (.eq idx idx)) (.bEx 18 A diagonal)) := O
  have obs : Derives (.imp (.lt idx A) (.bEx 18 A diagonal)) :=
    imp_syl (and_context (imp_id _) (weaken _ (.eqRefl _))) O'
  have entry : Derives (.imp G (.imp (.lt idx L) (.bEx 18 A diagonal))) :=
    imp_syl (imp_swap (lt_le_trans _ _ _)) (postComp _ obs)
  have source : Derives (.imp G (spec diagonal)) := to_context_all 11 (by decide) entry
  exact .gen 5 (.gen 0 (imp_syl source (arbitrary_bounded_bank diagonal checked_diagonal)))

#print axioms diagonal_bank
#print axioms arbitrary_bounded_bank
#print axioms preserveOld
end TMLibPA.BetaSpecifier
