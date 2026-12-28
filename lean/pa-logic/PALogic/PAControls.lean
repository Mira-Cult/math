import Init
import PALogic.PATrace
import PALogic.DerivationBuilders
import PALogic.Soundness

/-!
# Soundness, Consistency, and Positive Deductive Controls for `Spec.PA.Derives`

Proves:
1. Standard-model soundness (`pa_sound`) and consistency (`pa_consistent`) of
   `Spec.PA.Derives`, plus unprovability of negated true infinite-beeping
   sentences (`pa_not_derives_neg_infinitely_often`,
   `pa_not_derives_neg_infinitely_many_times`).
2. General Σ₁-completeness (`PosForm.sigma1_complete`) inside `Spec.PA.Derives`,
   yielding `pa_derives_finite_beep` for every `M`, `qBeep`, and `t` with
   `BeepAt M qBeep t`.
3. Infinite-beeping positive control `pa_derives_trivial_beeper`:
   `Spec.PA.Derives (Spec.beepsInfinitelyOftenForm Spec.trivialBeeper 0)`.
-/
set_option autoImplicit false

namespace PALogic

namespace PAControls
open Spec Spec.PA Spec.TraceEncoding PATrace

/-! ### `PosForm` Presentation of `beepAtForm` -/

def posDisjList : List PosForm → PosForm
  | []      => .bot
  | [f]     => f
  | f :: fs => .or f (posDisjList fs)

def posConjList : List PosForm → PosForm
  | []      => .top
  | [f]     => f
  | f :: fs => .and f (posConjList fs)

theorem posDisjList_toForm (ps : List PosForm) :
    (posDisjList ps).toForm = disjList (ps.map PosForm.toForm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => simp [posDisjList, disjList, PosForm.toForm, ih]

theorem posConjList_toForm (ps : List PosForm) :
    (posConjList ps).toForm = conjList (ps.map PosForm.toForm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs => simp [posConjList, conjList, PosForm.toForm, ih]

theorem posDisjList_wellScoped {ps : List PosForm} (h : ∀ p ∈ ps, p.WellScoped) :
    (posDisjList ps).WellScoped := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (.head _)
    | cons q qs => exact ⟨h p (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem posConjList_wellScoped {ps : List PosForm} (h : ∀ p ∈ ps, p.WellScoped) :
    (posConjList ps).WellScoped := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (.head _)
    | cons q qs => exact ⟨h p (.head _), ih fun x hx => h x (.tail _ hx)⟩

def posBetaForm (b c idx val : Term) : PosForm :=
  let modTerm := .add (.num 1) (.mul (.add idx (.num 1)) c)
  .and (.lt val modTerm)
    (.bEx 11 (.succ b) (.eq b (.add (.mul (.var 11) modTerm) val)))

def posTransArmForm (q : Nat) (readBit : Bool) (tr : Trans) : PosForm :=
  let s    := Term.var 12
  let l    := Term.var 13
  let s'   := Term.var 16
  let l'   := Term.var 17
  let r'   := Term.var 18
  let u    := Term.var 20
  let v    := Term.var 21
  let bitL := Term.var 22
  let bitR := Term.var 23
  let wTerm := Term.num (bitNat tr.write)
  let two := Term.num 2
  let tapeEq :=
    match tr.dir with
    | .R => PosForm.and (.eq l' (.add (.mul two l) wTerm)) (.eq r' v)
    | .L => PosForm.and (.eq l' u)
              (.eq r' (.add (.mul two (.add (.mul two v) wTerm)) bitL))
  posConjList
    [ .eq s (.num (q + 1))
    , .eq bitR (.num (bitNat readBit))
    , .eq s' (.num (optStateNat tr.next))
    , tapeEq ]

def posTableArms : Nat → Table → List PosForm
  | _, [] => []
  | q, (tr0, tr1) :: rest =>
    posTransArmForm q false tr0 :: posTransArmForm q true tr1 :: posTableArms (q + 1) rest

theorem posTransArmForm_toForm (q : Nat) (b : Bool) (tr : Trans) :
    (posTransArmForm q b tr).toForm = transArmForm q b tr := by
  unfold posTransArmForm transArmForm
  rw [posConjList_toForm]
  cases tr.dir <;> rfl

theorem posTableArms_map (q : Nat) (T : Table) :
    (posTableArms q T).map PosForm.toForm = tableArms q T := by
  induction T generalizing q with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    simp [posTableArms, tableArms, posTransArmForm_toForm, ih (q + 1)]

theorem posTableArms_wellScoped (q : Nat) (T : Table) :
    ∀ p ∈ posTableArms q T, p.WellScoped := by
  induction T generalizing q with
  | nil => intro _ h; cases h
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    intro p hp
    simp only [posTableArms, List.mem_cons] at hp
    rcases hp with rfl | rfl | hm
    · unfold posTransArmForm
      apply posConjList_wellScoped
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · cases tr0.dir <;> exact ⟨trivial, trivial⟩
    · unfold posTransArmForm
      apply posConjList_wellScoped
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · cases tr1.dir <;> exact ⟨trivial, trivial⟩
    · exact ih (q + 1) p hm

def posStepForm3 (M : Machine) : PosForm :=
  let s := Term.var 12; let l := Term.var 13; let r := Term.var 14
  let s' := Term.var 16; let l' := Term.var 17; let r' := Term.var 18
  let u := Term.var 20; let v := Term.var 21; let bitL := Term.var 22; let bitR := Term.var 23
  let two := Term.num 2
  let haltSink := posConjList [.eq s .zero, .eq s' .zero, .eq l' l, .eq r' r]
  let outOfBounds := posConjList [.lt (.num (M.table.length + 1)) (.succ s), .eq s' .zero, .eq l' l, .eq r' r]
  .bEx 20 (.succ l) <| .bEx 21 (.succ r) <| .bEx 22 two <| .bEx 23 two <|
    posConjList
      [ .eq l (.add (.mul two u) bitL)
      , .eq r (.add (.mul two v) bitR)
      , posDisjList (haltSink :: outOfBounds :: posTableArms 0 M.table) ]

theorem posStepForm3_toForm (M : Machine) :
    (posStepForm3 M).toForm = stepForm3 M := by
  unfold posStepForm3 stepForm3
  simp only [PosForm.toForm, posConjList_toForm, posDisjList_toForm, List.map, posTableArms_map]
  rfl

theorem posStepForm3_wellScoped (M : Machine) : (posStepForm3 M).WellScoped := by
  unfold posStepForm3 PosForm.WellScoped
  refine ⟨by simp [Term.vars], by simp [Term.vars], by simp [vars_num], by simp [vars_num], ?_⟩
  apply posConjList_wellScoped
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · trivial
  · trivial
  · apply posDisjList_wellScoped
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hm
    · apply posConjList_wellScoped; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> trivial
    · apply posConjList_wellScoped; intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> trivial
    · exact posTableArms_wellScoped 0 M.table q hm

def posBeepAtForm (M : Machine) (qBeep : Nat) (tTerm : Term) : PosForm :=
  let bs := Term.var 2; let cs := Term.var 3
  let bl := Term.var 4; let cl := Term.var 5
  let br := Term.var 6; let cr := Term.var 7
  let tSucc := Term.succ tTerm
  let rowBnd := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add cs (.add cl cr)))))
  let init3 := posConjList
    [ posBetaForm bs cs .zero (.num (M.entry + 1))
    , posBetaForm bl cl .zero .zero
    , posBetaForm br cr .zero .zero ]
  let decode3 (idx : Term) (base : Nat) : PosForm :=
    posConjList
      [ posBetaForm bs cs idx (.var base)
      , posBetaForm bl cl idx (.var (base + 1))
      , posBetaForm br cr idx (.var (base + 2)) ]
  let steps3 :=
    PosForm.bAll 10 tSucc <|
      .bEx 12 rowBnd <| .bEx 13 rowBnd <| .bEx 14 rowBnd <|
      .bEx 16 rowBnd <| .bEx 17 rowBnd <| .bEx 18 rowBnd <|
        posConjList [decode3 (.var 10) 12, decode3 (.succ (.var 10)) 16, posStepForm3 M]
  let final3 := posBetaForm bs cs tSucc (.num (qBeep + 1))
  .ex 2 <| .ex 3 <| .ex 4 <| .ex 5 <| .ex 6 <| .ex 7 <|
    posConjList [init3, steps3, final3]

theorem posBeepAtForm_toForm (M : Machine) (qBeep : Nat) (tTerm : Term) :
    (posBeepAtForm M qBeep tTerm).toForm = beepAtForm M qBeep tTerm := by
  unfold posBeepAtForm beepAtForm posBetaForm betaForm
  simp only [PosForm.toForm, posConjList_toForm, List.map, posStepForm3_toForm]

theorem posBeepAtForm_wellScoped (M : Machine) (qBeep : Nat) (tTerm : Term)
    (ht : tTerm.vars = []) : (posBeepAtForm M qBeep tTerm).WellScoped := by
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) :
      k ∉ (Term.add (.num (M.table.length + 2))
        (.add (.num 1) (.mul (.succ (.succ tTerm))
          (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars := by
    simp only [Term.vars, vars_num, ht, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl) <;> omega
  have hbeta_ws (b c idx val : Term) (hb : 11 ∉ b.vars) : (posBetaForm b c idx val).WellScoped :=
    ⟨trivial, hb, trivial⟩
  unfold posBeepAtForm PosForm.WellScoped
  apply posConjList_wellScoped
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
  · refine ⟨by simp [Term.vars, ht],
            hrowBnd_not 12 (by decide), hrowBnd_not 13 (by decide), hrowBnd_not 14 (by decide),
            hrowBnd_not 16 (by decide), hrowBnd_not 17 (by decide), hrowBnd_not 18 (by decide), ?_⟩
    apply posConjList_wellScoped
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · apply posConjList_wellScoped
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hbeta_ws _ _ _ _ (by simp [Term.vars])
    · exact posStepForm3_wellScoped M
  · exact hbeta_ws _ _ _ _ (by simp [Term.vars])

/-! ### Free-Variable Closure of `beepAtNumeralForm` -/

theorem freeVars_conjList_subset {fs : List Form} {v : Nat}
    (hv : v ∈ (conjList fs).freeVars) : ∃ f ∈ fs, v ∈ f.freeVars := by
  induction fs with
  | nil => simp [conjList, Form.top, Form.freeVars, Term.vars] at hv
  | cons f fs ih =>
    cases fs with
    | nil => exact ⟨f, .head _, hv⟩
    | cons g gs =>
      change v ∈ (Form.and f (conjList (g :: gs))).freeVars at hv
      simp only [Form.and, Form.freeVars, List.mem_append] at hv
      rcases hv with hvf | hvrest
      · exact ⟨f, .head _, hvf⟩
      · obtain ⟨h, hmem, hvh⟩ := ih hvrest
        exact ⟨h, .tail _ hmem, hvh⟩

theorem freeVars_disjList_subset {fs : List Form} {v : Nat}
    (hv : v ∈ (disjList fs).freeVars) : ∃ f ∈ fs, v ∈ f.freeVars := by
  induction fs with
  | nil => simp [disjList, Form.bot, Form.freeVars, Term.vars] at hv
  | cons f fs ih =>
    cases fs with
    | nil => exact ⟨f, .head _, hv⟩
    | cons g gs =>
      change v ∈ (Form.or f (disjList (g :: gs))).freeVars at hv
      simp only [Form.or, Form.freeVars, List.mem_append] at hv
      rcases hv with hvf | hvrest
      · exact ⟨f, .head _, hvf⟩
      · obtain ⟨h, hmem, hvh⟩ := ih hvrest
        exact ⟨h, .tail _ hmem, hvh⟩

theorem freeVars_bEx_subset {x : Nat} {bnd : Term} {p : Form} {v : Nat}
    (hv : v ∈ (Form.bEx x bnd p).freeVars) :
    v ≠ x ∧ (v ∈ bnd.vars ∨ v ∈ p.freeVars) := by
  simp only [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
             List.mem_append, Term.vars, List.mem_cons, List.not_mem_nil, or_false,
             bne_iff_ne] at hv
  obtain ⟨hsrc, hne⟩ := hv
  refine ⟨hne, ?_⟩
  rcases hsrc with (rfl | hb) | hp
  · exact False.elim (hne rfl)
  · exact .inl hb
  · exact .inr hp

theorem freeVars_bAll_subset {x : Nat} {bnd : Term} {p : Form} {v : Nat}
    (hv : v ∈ (Form.bAll x bnd p).freeVars) :
    v ≠ x ∧ (v ∈ bnd.vars ∨ v ∈ p.freeVars) := by
  simp only [Form.bAll, Form.freeVars, List.mem_filter, List.mem_append,
             Term.vars, List.mem_cons, List.not_mem_nil, or_false, bne_iff_ne] at hv
  obtain ⟨hsrc, hne⟩ := hv
  refine ⟨hne, ?_⟩
  rcases hsrc with (rfl | hb) | hp
  · exact False.elim (hne rfl)
  · exact .inl hb
  · exact .inr hp

theorem freeVars_betaForm_subset {b c idx val : Term} {v : Nat}
    (hv : v ∈ (betaForm b c idx val).freeVars) :
    v ∈ b.vars ∨ v ∈ c.vars ∨ v ∈ idx.vars ∨ v ∈ val.vars := by
  unfold betaForm at hv
  simp only [Form.and, Form.freeVars, List.mem_append] at hv
  rcases hv with hlt | hbex
  · simp only [Term.vars, vars_num, List.nil_append, List.append_nil, List.mem_append] at hlt
    rcases hlt with hval | hidx | hc
    · exact .inr (.inr (.inr hval))
    · exact .inr (.inr (.inl hidx))
    · exact .inr (.inl hc)
  · obtain ⟨hne11, hsrc⟩ := freeVars_bEx_subset hbex
    rcases hsrc with hb | heq
    · exact .inl hb
    · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append, List.append_nil,
                 List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with hb | ((rfl | (hidx | hc)) | hval)
      · exact .inl hb
      · exact False.elim (hne11 rfl)
      · exact .inr (.inr (.inl hidx))
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inr hval))

theorem freeVars_transArmForm_subset {q : Nat} {b : Bool} {tr : Trans} {v : Nat}
    (hv : v ∈ (transArmForm q b tr).freeVars) :
    v ∈ ([12, 13, 16, 17, 18, 20, 21, 22, 23] : List Nat) := by
  unfold transArmForm at hv
  obtain ⟨f, hmem, hvf⟩ := freeVars_conjList_subset hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · simp [Form.freeVars, Term.vars, vars_num] at hvf; simp [hvf]
  · cases hdir : tr.dir
    · rw [hdir] at hvf
      simp only [Form.and, Form.freeVars, Term.vars, vars_num, List.nil_append,
                 List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
      rcases hvf with (rfl | rfl) | (rfl | rfl | rfl) <;> simp
    · rw [hdir] at hvf
      simp only [Form.and, Form.freeVars, Term.vars, vars_num, List.nil_append,
                 List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
      rcases hvf with (rfl | rfl) | (rfl | rfl) <;> simp

theorem freeVars_tableArms_subset {q : Nat} {T : Table} {f : Form} {v : Nat}
    (hf : f ∈ tableArms q T) (hv : v ∈ f.freeVars) :
    v ∈ ([12, 13, 16, 17, 18, 20, 21, 22, 23] : List Nat) := by
  induction T generalizing q with
  | nil => cases hf
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    simp only [tableArms, List.mem_cons] at hf
    rcases hf with rfl | rfl | hm
    · exact freeVars_transArmForm_subset hv
    · exact freeVars_transArmForm_subset hv
    · exact ih hm

theorem freeVars_stepForm3_subset {M : Machine} {v : Nat}
    (hv : v ∈ (stepForm3 M).freeVars) :
    v ∈ ([12, 13, 14, 16, 17, 18] : List Nat) := by
  unfold stepForm3 at hv
  obtain ⟨hne20, hs20⟩ := freeVars_bEx_subset hv
  rcases hs20 with hv13 | hv21
  · simp [Term.vars] at hv13; simp [hv13]
  · obtain ⟨hne21, hs21⟩ := freeVars_bEx_subset hv21
    rcases hs21 with hv14 | hv22
    · simp [Term.vars] at hv14; simp [hv14]
    · obtain ⟨hne22, hs22⟩ := freeVars_bEx_subset hv22
      rcases hs22 with hnil | hv23
      · simp [vars_num] at hnil
      · obtain ⟨hne23, hs23⟩ := freeVars_bEx_subset hv23
        rcases hs23 with hnil | hconj
        · simp [vars_num] at hnil
        · obtain ⟨f, hmem, hvf⟩ := freeVars_conjList_subset hconj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append,
                       List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
            rcases hvf with rfl | rfl | rfl
            · simp
            · exact False.elim (hne20 rfl)
            · exact False.elim (hne22 rfl)
          · simp only [Form.freeVars, Term.vars, vars_num, List.nil_append,
                       List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvf
            rcases hvf with rfl | rfl | rfl
            · simp
            · exact False.elim (hne21 rfl)
            · exact False.elim (hne23 rfl)
          · obtain ⟨g, hgmem, hvg⟩ := freeVars_disjList_subset hvf
            simp only [List.mem_cons] at hgmem
            rcases hgmem with rfl | rfl | htable
            · obtain ⟨h, hhmem, hvh⟩ := freeVars_conjList_subset hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hhmem
              rcases hhmem with rfl | rfl | rfl | rfl
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
            · obtain ⟨h, hhmem, hvh⟩ := freeVars_conjList_subset hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hhmem
              rcases hhmem with rfl | rfl | rfl | rfl
              · simp [Form.le, Form.freeVars, Term.vars, vars_num] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; simp [hvh]
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
              · simp [Form.freeVars, Term.vars] at hvh; rcases hvh with rfl | rfl <;> simp
            · have hin := freeVars_tableArms_subset htable hvg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
              rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · simp
              · exact False.elim (hne20 rfl)
              · exact False.elim (hne21 rfl)
              · exact False.elim (hne22 rfl)
              · exact False.elim (hne23 rfl)

theorem beepAtNumeralForm_closed (M : Machine) (qBeep t : Nat) :
    (beepAtNumeralForm M qBeep t).freeVars = [] := by
  cases hfv : (beepAtNumeralForm M qBeep t).freeVars with
  | nil => rfl
  | cons v vs =>
    exfalso
    have hv : v ∈ (beepAtNumeralForm M qBeep t).freeVars := by rw [hfv]; exact .head _
    unfold beepAtNumeralForm beepAtForm at hv
    simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨hv, hne2⟩, hne3⟩, hne4⟩, hne5⟩, hne6⟩, hne7⟩
    have not27 : v ∉ ([2, 3, 4, 5, 6, 7] : List Nat) := by
      simp [hne2, hne3, hne4, hne5, hne6, hne7]
    obtain ⟨part, hpmem, hvp⟩ := freeVars_conjList_subset hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with rfl | rfl | rfl
    · obtain ⟨b, hbmem, hvb⟩ := freeVars_conjList_subset hvp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbmem
      rcases hbmem with rfl | rfl | rfl <;>
      · have hsub := freeVars_betaForm_subset hvb
        simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
        rcases hsub with rfl | rfl <;> exact not27 (by simp)
    · obtain ⟨hne10, hs10⟩ := freeVars_bAll_subset hvp
      rcases hs10 with hnil | hs12
      · simp [Term.vars, vars_num] at hnil
      · have rowBnd_sub {w : Nat}
            (hw : w ∈ (Term.add (.num (M.table.length + 2))
              (.add (.num 1) (.mul (.succ (.succ (.num t)))
                (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))).vars) :
            w ∈ ([2, 3, 4, 5, 6, 7] : List Nat) := by
          simp only [Term.vars, vars_num, List.nil_append,
                     List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> simp
        obtain ⟨hne12, hs12⟩ := freeVars_bEx_subset hs12
        rcases hs12 with hb | hs13; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne13, hs13⟩ := freeVars_bEx_subset hs13
        rcases hs13 with hb | hs14; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne14, hs14⟩ := freeVars_bEx_subset hs14
        rcases hs14 with hb | hs16; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne16, hs16⟩ := freeVars_bEx_subset hs16
        rcases hs16 with hb | hs17; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne17, hs17⟩ := freeVars_bEx_subset hs17
        rcases hs17 with hb | hs18; · exact not27 (rowBnd_sub hb)
        obtain ⟨hne18, hs18⟩ := freeVars_bEx_subset hs18
        rcases hs18 with hb | hconj; · exact not27 (rowBnd_sub hb)
        obtain ⟨subf, hsmem, hvs⟩ := freeVars_conjList_subset hconj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmem
        rcases hsmem with rfl | rfl | rfl
        · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
          rcases hdmem with rfl | rfl | rfl <;>
          · have hsub := freeVars_betaForm_subset hvd
            simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl
            · exact not27 (by simp)
            · exact not27 (by simp)
            · exact hne10 rfl
            · omega
        · obtain ⟨d, hdmem, hvd⟩ := freeVars_conjList_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
          rcases hdmem with rfl | rfl | rfl <;>
          · have hsub := freeVars_betaForm_subset hvd
            simp only [Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hsub
            rcases hsub with rfl | rfl | rfl | rfl
            · exact not27 (by simp)
            · exact not27 (by simp)
            · exact hne10 rfl
            · omega
        · have hin := freeVars_stepForm3_subset hvs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
          rcases hin with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · have hsub := freeVars_betaForm_subset hvp
      simp only [Term.vars, vars_num, List.mem_cons, List.not_mem_nil, or_false] at hsub
      rcases hsub with rfl | rfl <;> exact not27 (by simp)

/-! ## 5. Helper Lemmas for `pa_derives_trivial_beeper` -/

def noAll0 : Form → Prop
  | .eq _ _  => True
  | .lt _ _  => True
  | .imp p q => noAll0 p ∧ noAll0 q
  | .neg p   => noAll0 p
  | .all y p => y ≠ 0 ∧ noAll0 p

theorem safeSubst_var0_of_noAll0 {x : Nat} {f : Form} (hf : noAll0 f) :
    SafeSubst x (.var 0) f := by
  induction f with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp hf.1, ihq hf.2⟩
  | neg p ih => exact ih hf
  | all y p ih => exact .inr ⟨by simp [Term.vars, hf.1], ih hf.2⟩

theorem noAll0_conjList {fs : List Form} (h : ∀ f ∈ fs, noAll0 f) : noAll0 (conjList fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (.head _)
    | cons g gs => exact ⟨h f (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem noAll0_disjList {fs : List Form} (h : ∀ f ∈ fs, noAll0 f) : noAll0 (disjList fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (.head _)
    | cons g gs => exact ⟨h f (.head _), ih fun x hx => h x (.tail _ hx)⟩

theorem noAll0_bEx {x : Nat} {b : Term} {p : Form} (hx : x ≠ 0) (hp : noAll0 p) :
    noAll0 (.bEx x b p) :=
  ⟨hx, trivial, hp⟩

theorem safeSubst_beepAt_var0 (M : Machine) (qBeep : Nat) :
    SafeSubst 1 (.var 0) (beepAtForm M qBeep (.var 1)) := by
  have noAll0_beta (b c idx val : Term) : noAll0 (betaForm b c idx val) :=
    ⟨trivial, noAll0_bEx (by decide) trivial⟩
  have noAll0_arms (q : Nat) (T : Table) : ∀ f ∈ tableArms q T, noAll0 f := by
    induction T generalizing q with
    | nil => intro _ h; cases h
    | cons row rest ih =>
      obtain ⟨tr0, tr1⟩ := row
      intro f hf
      simp only [tableArms, List.mem_cons] at hf
      rcases hf with rfl | rfl | hm
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr0.dir <;> exact ⟨trivial, trivial⟩
      · unfold transArmForm; apply noAll0_conjList
        intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · trivial
        · cases tr1.dir <;> exact ⟨trivial, trivial⟩
      · exact ih (q + 1) f hm
  apply safeSubst_var0_of_noAll0
  unfold beepAtForm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply noAll0_conjList
  intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
  · refine ⟨by decide, trivial,
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
            noAll0_bEx (by decide) <| noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_⟩
    apply noAll0_conjList; intro g hg; simp at hg; rcases hg with rfl | rfl | rfl
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl <;> exact noAll0_beta _ _ _ _
    · unfold stepForm3
      refine noAll0_bEx (by decide) <| noAll0_bEx (by decide) <|
             noAll0_bEx (by decide) <| noAll0_bEx (by decide) ?_
      apply noAll0_conjList; intro h hh; simp at hh; rcases hh with rfl | rfl | rfl
      · trivial
      · trivial
      · apply noAll0_disjList; intro k hk; simp only [List.mem_cons] at hk
        rcases hk with rfl | rfl | hm
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · apply noAll0_conjList; intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl <;> trivial
        · exact noAll0_arms 0 M.table k hm
  · exact noAll0_beta _ _ _ _

theorem subst_conjList (fs : List Form) (x : Nat) (s : Term) :
    (conjList fs).subst x s = conjList (fs.map (fun f => f.subst x s)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g gs => simp [conjList, Form.and, Form.subst, ih]

theorem subst_disjList (fs : List Form) (x : Nat) (s : Term) :
    (disjList fs).subst x s = disjList (fs.map (fun f => f.subst x s)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => rfl
    | cons g gs => simp [disjList, Form.or, Form.subst, ih]

theorem subst_ex_ne {x y : Nat} (hne : y ≠ x) (s : Term) (p : Form) :
    (Form.ex y p).subst x s = Form.ex y (p.subst x s) := by
  simp [Form.ex, Form.subst, hne]

theorem subst_bEx_ne {x y : Nat} (hne : y ≠ x) (bnd s : Term) (p : Form) :
    (Form.bEx y bnd p).subst x s = Form.bEx y (bnd.subst x s) (p.subst x s) := by
  simp [Form.bEx, Form.ex, Form.and, Form.subst, Term.subst, hne]

theorem subst_stepForm3_low (M : Machine) {x : Nat} (hx : x < 12) (s : Term) :
    (stepForm3 M).subst x s = stepForm3 M := by
  have hnot_arm : ∀ (q : Nat) (b : Bool) (tr : Trans),
      (transArmForm q b tr).subst x s = transArmForm q b tr := by
    intro q b tr
    unfold transArmForm
    rw [subst_conjList]
    have h12 : (12 : Nat) ≠ x := by omega
    have h13 : (13 : Nat) ≠ x := by omega
    have h16 : (16 : Nat) ≠ x := by omega
    have h17 : (17 : Nat) ≠ x := by omega
    have h18 : (18 : Nat) ≠ x := by omega
    have h20 : (20 : Nat) ≠ x := by omega
    have h21 : (21 : Nat) ≠ x := by omega
    have h22 : (22 : Nat) ≠ x := by omega
    have h23 : (23 : Nat) ≠ x := by omega
    cases tr.dir <;>
      simp [Form.and, Form.subst, Term.subst,
            h12, h13, h16, h17, h18, h20, h21, h22, h23]
  have hnot_arms : ∀ (q : Nat) (T : Table),
      (tableArms q T).map (fun f => f.subst x s) = tableArms q T := by
    intro q T
    induction T generalizing q with
    | nil => rfl
    | cons row rest ih =>
      obtain ⟨tr0, tr1⟩ := row
      simp [tableArms, hnot_arm, ih (q + 1)]
  have h12 : (12 : Nat) ≠ x := by omega
  have h13 : (13 : Nat) ≠ x := by omega
  have h14 : (14 : Nat) ≠ x := by omega
  have h16 : (16 : Nat) ≠ x := by omega
  have h17 : (17 : Nat) ≠ x := by omega
  have h18 : (18 : Nat) ≠ x := by omega
  have h20 : (20 : Nat) ≠ x := by omega
  have h21 : (21 : Nat) ≠ x := by omega
  have h22 : (22 : Nat) ≠ x := by omega
  have h23 : (23 : Nat) ≠ x := by omega
  unfold stepForm3
  simp [Form.bEx, Form.ex, Form.and, Form.le, Form.subst, Term.subst,
        subst_conjList, subst_disjList, hnot_arms,
        h12, h13, h14, h16, h17, h18, h20, h21, h22, h23]

theorem beepAtForm_subst_var0 (M : Machine) (qBeep : Nat) :
    (beepAtForm M qBeep (.var 1)).subst 1 (.var 0) = beepAtForm M qBeep (.var 0) := by
  unfold beepAtForm betaForm
  simp [Form.ex, Form.bAll, Form.bEx, Form.and, Form.subst, Term.subst,
        subst_conjList, subst_stepForm3_low M (by decide : 1 < 12)]

theorem derives_betaForm_one_one (idx : Term) (h11 : 11 ∉ idx.vars) :
    Derives (betaForm (.num 1) (.num 1) idx (.num 1)) := by
  let modTerm := Term.add (.num 1) (.mul (.add idx (.num 1)) (.num 1))
  have h_idx1 : Derives (.eq (.add idx (.num 1)) (.succ idx)) :=
    eq_trans (Derives.pa4 idx .zero) (congr_succ (Derives.pa3 idx))
  have h_mul1 : Derives (.eq (.mul (.add idx (.num 1)) (.num 1)) (.succ idx)) := by
    have p1 := Derives.pa6 (.add idx (.num 1)) .zero
    have p2 := congr_add (Derives.pa5 (.add idx (.num 1))) h_idx1
    exact eq_trans p1 (eq_trans p2 (zero_add (.succ idx)))
  have h_add1 : Derives (.eq (.add (.num 1) (.succ idx)) (.succ (.succ idx))) := by
    have s1 := Derives.pa4 (.num 1) idx
    have s2 := congr_succ (eq_trans (succ_add .zero idx) (congr_succ (zero_add idx)))
    exact eq_trans s1 s2
  have h_mod : Derives (.eq modTerm (.succ (.succ idx))) :=
    eq_trans (congr_add_right (.num 1) h_mul1) h_add1
  have h_lt : Derives (.lt (.num 1) modTerm) :=
    Derives.mp (lt_rw_right (.num 1) (eq_symm h_mod)) (one_lt_succ_succ idx)
  have h_qbnd : Derives (.lt .zero (.succ (.num 1))) := zero_lt_succ (.num 1)
  have h_qeq : Derives (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1))) :=
    eq_symm (eq_trans (congr_add_left (.num 1) (zero_mul modTerm)) (zero_add (.num 1)))
  have h_qand : Derives (.and (.lt .zero (.succ (.num 1)))
                              (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1)))) :=
    and_intro h_qbnd h_qeq
  have hmod_not11 : 11 ∉ modTerm.vars := by
    simp [modTerm, Term.vars, vars_num, h11]
  have hsub : (Form.and (.lt (.var 11) (.succ (.num 1)))
                (.eq (.num 1) (.add (.mul (.var 11) modTerm) (.num 1)))).subst 11 .zero =
              Form.and (.lt .zero (.succ (.num 1)))
                (.eq (.num 1) (.add (.mul .zero modTerm) (.num 1))) := by
    simp [Form.and, Form.subst, Term.subst,
          term_subst_of_not_mem modTerm 11 .zero hmod_not11]
  rw [← hsub] at h_qand
  exact and_intro h_lt (ex_intro (safeSubst_of_vars_nil 11 rfl _) h_qand)

theorem derives_betaForm_zero_zero (idx : Term) (h11 : 11 ∉ idx.vars) :
    Derives (betaForm .zero .zero idx .zero) := by
  let modTerm := Term.add (.num 1) (.mul (.add idx (.num 1)) .zero)
  have h_mod : Derives (.eq modTerm (.num 1)) :=
    eq_trans (congr_add_right (.num 1) (Derives.pa5 (.add idx (.num 1)))) (Derives.pa3 (.num 1))
  have h_lt : Derives (.lt .zero modTerm) :=
    Derives.mp (lt_rw_right .zero (eq_symm h_mod)) (zero_lt_succ .zero)
  have h_qbnd : Derives (.lt .zero (.succ .zero)) := zero_lt_succ .zero
  have h_qeq : Derives (.eq .zero (.add (.mul .zero modTerm) .zero)) :=
    eq_symm (eq_trans (Derives.pa3 (.mul .zero modTerm)) (zero_mul modTerm))
  have h_qand : Derives (.and (.lt .zero (.succ .zero))
                              (.eq .zero (.add (.mul .zero modTerm) .zero))) :=
    and_intro h_qbnd h_qeq
  have hmod_not11 : 11 ∉ modTerm.vars := by
    simp [modTerm, Term.vars, vars_num, h11]
  have hsub : (Form.and (.lt (.var 11) (.succ .zero))
                (.eq .zero (.add (.mul (.var 11) modTerm) .zero))).subst 11 .zero =
              Form.and (.lt .zero (.succ .zero))
                (.eq .zero (.add (.mul .zero modTerm) .zero)) := by
    simp [Form.and, Form.subst, Term.subst,
          term_subst_of_not_mem modTerm 11 .zero hmod_not11]
  rw [← hsub] at h_qand
  exact and_intro h_lt (ex_intro (safeSubst_of_vars_nil 11 rfl _) h_qand)

theorem derives_bEx_witness {x : Nat} {bnd w : Term} {p : Form}
    (hw_closed : w.vars = []) (hx_bnd : x ∉ bnd.vars)
    (hlt : Derives (.lt w bnd)) (hp : Derives (p.subst x w)) :
    Derives (.bEx x bnd p) := by
  have hand : Derives (.and (.lt w bnd) (p.subst x w)) := and_intro hlt hp
  have hsub : (Form.and (.lt (.var x) bnd) p).subst x w =
              Form.and (.lt w bnd) (p.subst x w) := by
    simp [Form.and, Form.subst, Term.subst, term_subst_of_not_mem bnd x w hx_bnd]
  rw [← hsub] at hand
  exact ex_intro (safeSubst_of_vars_nil x hw_closed _) hand

def stepClosedTrivial : Form :=
  ((((((stepForm3 trivialBeeper).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero).subst 16 (.num 1)).subst 17 .zero).subst 18 .zero

theorem derives_stepClosedTrivial : Derives stepClosedTrivial := by
  let P0 := posStepForm3 trivialBeeper
  let P1 := P0.subst 12 (.num 1)
  let P2 := P1.subst 13 .zero
  let P3 := P2.subst 14 .zero
  let P4 := P3.subst 16 (.num 1)
  let P5 := P4.subst 17 .zero
  let P6 := P5.subst 18 .zero
  have hP_toForm : P6.toForm = stepClosedTrivial := by
    simp only [P6, P5, P4, P3, P2, P1, P0, stepClosedTrivial,
               PosForm.toForm_subst, posStepForm3_toForm]
  have hws0 : P0.WellScoped := posStepForm3_wellScoped trivialBeeper
  have hws1 : P1.WellScoped := PosForm.wellScoped_subst P0 12 (s := .num 1) (vars_num 1) hws0
  have hws2 : P2.WellScoped := PosForm.wellScoped_subst P1 13 (s := .zero) rfl hws1
  have hws3 : P3.WellScoped := PosForm.wellScoped_subst P2 14 (s := .zero) rfl hws2
  have hws4 : P4.WellScoped := PosForm.wellScoped_subst P3 16 (s := .num 1) (vars_num 1) hws3
  have hws5 : P5.WellScoped := PosForm.wellScoped_subst P4 17 (s := .zero) rfl hws4
  have hws6 : P6.WellScoped := PosForm.wellScoped_subst P5 18 (s := .zero) rfl hws5
  have hcl : P6.toForm.freeVars = [] := by
    rw [hP_toForm]; rfl
  have htrue : P6.toForm.holds env0 := by
    let F0 := stepForm3 trivialBeeper
    let F1 := F0.subst 12 (.num 1)
    let F2 := F1.subst 13 .zero
    let F3 := F2.subst 14 .zero
    let F4 := F3.subst 16 (.num 1)
    let F5 := F4.subst 17 .zero
    rw [hP_toForm]
    change (F5.subst 18 .zero).holds env0
    rw [holds_subst F5 18 .zero (safeSubst_of_vars_nil 18 (s := .zero) rfl F5) env0]
    rw [holds_subst F4 17 .zero (safeSubst_of_vars_nil 17 (s := .zero) rfl F4)]
    rw [holds_subst F3 16 (.num 1) (safeSubst_of_vars_nil 16 (vars_num 1) F3)]
    rw [holds_subst F2 14 .zero (safeSubst_of_vars_nil 14 (s := .zero) rfl F2)]
    rw [holds_subst F1 13 .zero (safeSubst_of_vars_nil 13 (s := .zero) rfl F1)]
    rw [holds_subst F0 12 (.num 1) (safeSubst_of_vars_nil 12 (vars_num 1) F0)]
    simp only [Term.eval, eval_num]
    exact (stepForm3_exact trivialBeeper _ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
      (by simp [Env.update]) (by simp [Env.update]) (by simp [Env.update])
      (by simp [Env.update]) (by simp [Env.update]) (by simp [Env.update])).mpr rfl
  rw [← hP_toForm]
  exact PosForm.sigma1_complete P6 hcl hws6 htrue

end PAControls

/-! ## Exported Theorems -/

theorem pa_not_derives_neg_infinitely_often (M : Spec.Machine) (qBeep : Nat)
    (h : Spec.BeepsInfinitelyOften M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M qBeep)) := by
  intro hder
  have htrue := (beepsInfinitelyOftenForm_exact M qBeep).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_not_derives_neg_infinitely_many_times (M : Spec.Machine) (qBeep : Nat)
    (h : Spec.BeepsInfinitelyManyTimes M qBeep) :
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M qBeep)) := by
  intro hder
  have htrue := (beepsInfinitelyManyTimesForm_exact M qBeep).mpr h PAControls.env0
  exact pa_sound hder PAControls.env0 htrue

theorem pa_derives_finite_beep (M : Spec.Machine) (qBeep t : Nat)
    (h : Spec.BeepAt M qBeep t) :
    Spec.PA.Derives (Spec.beepAtNumeralForm M qBeep t) := by
  have htrue : (Spec.beepAtNumeralForm M qBeep t).holds PAControls.env0 :=
    (beepAtNumeralForm_exact M qBeep t).mpr h PAControls.env0
  have hcl : (Spec.beepAtNumeralForm M qBeep t).freeVars = [] :=
    PAControls.beepAtNumeralForm_closed M qBeep t
  have hpos := PAControls.posBeepAtForm_toForm M qBeep (.num t)
  change Spec.PA.Derives (Spec.beepAtForm M qBeep (.num t))
  rw [← hpos]
  apply PAControls.PosForm.sigma1_complete
  · rw [hpos]; exact hcl
  · exact PAControls.posBeepAtForm_wellScoped M qBeep (.num t) (PATrace.vars_num t)
  · rw [hpos]; exact htrue

theorem pa_derives_trivial_beeper :
    Spec.PA.Derives (Spec.beepsInfinitelyOftenForm Spec.trivialBeeper 0) := by
  open Spec Spec.PA Spec.TraceEncoding PATrace PAControls in
  apply Derives.gen 0
  have hs1 : SafeSubst 1 (.var 0) (.and (.le (.var 0) (.var 1)) (beepAtForm trivialBeeper 0 (.var 1))) :=
    ⟨trivial, safeSubst_beepAt_var0 trivialBeeper 0⟩
  apply ex_intro hs1
  have hsub1 : (Form.and (.le (.var 0) (.var 1)) (beepAtForm trivialBeeper 0 (.var 1))).subst 1 (.var 0) =
               Form.and (.le (.var 0) (.var 0)) (beepAtForm trivialBeeper 0 (.var 0)) := by
    simp [Form.and, Form.le, Form.subst, Term.subst, beepAtForm_subst_var0]
  rw [hsub1]
  apply and_intro (lt_succ_self (.var 0))
  unfold beepAtForm
  apply ex_intro (safeSubst_of_vars_nil 2 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (3 : Nat) ≠ 2), subst_ex_ne (by decide : (4 : Nat) ≠ 2),
             subst_ex_ne (by decide : (5 : Nat) ≠ 2), subst_ex_ne (by decide : (6 : Nat) ≠ 2),
             subst_ex_ne (by decide : (7 : Nat) ≠ 2)]
  apply ex_intro (safeSubst_of_vars_nil 3 (vars_num 1) _)
  simp only [subst_ex_ne (by decide : (4 : Nat) ≠ 3), subst_ex_ne (by decide : (5 : Nat) ≠ 3),
             subst_ex_ne (by decide : (6 : Nat) ≠ 3), subst_ex_ne (by decide : (7 : Nat) ≠ 3)]
  apply ex_intro (safeSubst_of_vars_nil 4 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (5 : Nat) ≠ 4), subst_ex_ne (by decide : (6 : Nat) ≠ 4),
             subst_ex_ne (by decide : (7 : Nat) ≠ 4)]
  apply ex_intro (safeSubst_of_vars_nil 5 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (6 : Nat) ≠ 5), subst_ex_ne (by decide : (7 : Nat) ≠ 5)]
  apply ex_intro (safeSubst_of_vars_nil 6 (s := .zero) rfl _)
  simp only [subst_ex_ne (by decide : (7 : Nat) ≠ 6)]
  apply ex_intro (safeSubst_of_vars_nil 7 (s := .zero) rfl _)
  let tSucc := Term.succ (.var 0)
  let rowBnd0 := Term.add (.num 3)
    (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.num 1) (.add .zero .zero)))))
  have hrowBnd_not (k : Nat) (hk : 12 ≤ k) : k ∉ rowBnd0.vars := by
    simp [rowBnd0, tSucc, Term.vars, vars_num]
    omega
  let tailTerm := Term.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.num 1) (.add .zero .zero))))
  have hrow_eq : Derives (.eq rowBnd0 (.succ (.succ (.succ (.add .zero tailTerm))))) := by
    change Derives (.eq (.add (.succ (.succ (.succ .zero))) tailTerm)
                        (.succ (.succ (.succ (.add .zero tailTerm)))))
    have s1 := succ_add (.succ (.succ .zero)) tailTerm
    have s2 := congr_succ (succ_add (.succ .zero) tailTerm)
    have s3 := congr_succ (congr_succ (succ_add .zero tailTerm))
    exact eq_trans s1 (eq_trans s2 s3)
  have h0_lt_bnd : Derives (.lt .zero rowBnd0) :=
    Derives.mp (lt_rw_right .zero (eq_symm hrow_eq))
               (zero_lt_succ (.succ (.succ (.add .zero tailTerm))))
  have h1_lt_bnd : Derives (.lt (.num 1) rowBnd0) :=
    Derives.mp (lt_rw_right (.num 1) (eq_symm hrow_eq))
               (one_lt_succ_succ (.succ (.add .zero tailTerm)))
  let stepClosedForm := stepClosedTrivial
  have hstep_der : Derives stepClosedForm := derives_stepClosedTrivial
  have hbody_eq :
      (((((((conjList
        [ conjList
            [ betaForm (.var 2) (.var 3) .zero (.num 1)
            , betaForm (.var 4) (.var 5) .zero .zero
            , betaForm (.var 6) (.var 7) .zero .zero ]
        , Form.bAll 10 tSucc <|
            .bEx 12 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 13 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 14 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 16 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 17 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
            .bEx 18 (.add (.num 3)
              (.add (.num 1) (.mul (.succ tSucc) (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))) <|
              conjList
                [ conjList
                    [ betaForm (.var 2) (.var 3) (.var 10) (.var 12)
                    , betaForm (.var 4) (.var 5) (.var 10) (.var 13)
                    , betaForm (.var 6) (.var 7) (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.var 2) (.var 3) (.succ (.var 10)) (.var 16)
                    , betaForm (.var 4) (.var 5) (.succ (.var 10)) (.var 17)
                    , betaForm (.var 6) (.var 7) (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , betaForm (.var 2) (.var 3) tSucc (.num 1) ]).subst 2 (.num 1)).subst 3 (.num 1)).subst 4 .zero).subst 5 .zero).subst 6 .zero).subst 7 .zero)
      =
      conjList
        [ conjList
            [ betaForm (.num 1) (.num 1) .zero (.num 1)
            , betaForm .zero .zero .zero .zero
            , betaForm .zero .zero .zero .zero ]
        , Form.bAll 10 tSucc <|
            .bEx 12 rowBnd0 <| .bEx 13 rowBnd0 <| .bEx 14 rowBnd0 <|
            .bEx 16 rowBnd0 <| .bEx 17 rowBnd0 <| .bEx 18 rowBnd0 <|
              conjList
                [ conjList
                    [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
                    , betaForm .zero .zero (.var 10) (.var 13)
                    , betaForm .zero .zero (.var 10) (.var 14) ]
                , conjList
                    [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 17)
                    , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
                , stepForm3 trivialBeeper ]
        , betaForm (.num 1) (.num 1) tSucc (.num 1) ] := by
    simp [rowBnd0, tSucc, betaForm, Form.bAll, Form.bEx, Form.ex, Form.and,
          Form.subst, Term.subst, subst_conjList,
          subst_stepForm3_low trivialBeeper (by decide : 2 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 3 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 4 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 5 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 6 < 12),
          subst_stepForm3_low trivialBeeper (by decide : 7 < 12)]
  refine Eq.mpr (congrArg Derives hbody_eq) ?_
  apply conjList_intro
  intro part hpart; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpart
  rcases hpart with rfl | rfl | rfl
  · apply conjList_intro
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact derives_betaForm_one_one .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
    · exact derives_betaForm_zero_zero .zero (by simp [Term.vars])
  · apply Derives.gen 10
    apply Derives.mp (Derives.k1 _ _)
    have hsub_rowBnd (k : Nat) (hk : 12 ≤ k) (w : Term) : rowBnd0.subst k w = rowBnd0 :=
      term_subst_of_not_mem rowBnd0 k w (hrowBnd_not k hk)
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 12 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (13 : Nat) ≠ 12), subst_bEx_ne (by decide : (14 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (16 : Nat) ≠ 12), subst_bEx_ne (by decide : (17 : Nat) ≠ 12),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 12), hsub_rowBnd 12 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 13 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (14 : Nat) ≠ 13), subst_bEx_ne (by decide : (16 : Nat) ≠ 13),
               subst_bEx_ne (by decide : (17 : Nat) ≠ 13), subst_bEx_ne (by decide : (18 : Nat) ≠ 13),
               hsub_rowBnd 13 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 14 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (16 : Nat) ≠ 14), subst_bEx_ne (by decide : (17 : Nat) ≠ 14),
               subst_bEx_ne (by decide : (18 : Nat) ≠ 14), hsub_rowBnd 14 (by decide)]
    apply derives_bEx_witness (w := .num 1) (vars_num 1) (hrowBnd_not 16 (by decide)) h1_lt_bnd
    simp only [subst_bEx_ne (by decide : (17 : Nat) ≠ 16), subst_bEx_ne (by decide : (18 : Nat) ≠ 16),
               hsub_rowBnd 16 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 17 (by decide)) h0_lt_bnd
    simp only [subst_bEx_ne (by decide : (18 : Nat) ≠ 17), hsub_rowBnd 17 (by decide)]
    apply derives_bEx_witness (w := .zero) rfl (hrowBnd_not 18 (by decide)) h0_lt_bnd
    have hinner_eq :
        (((((((conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.var 12)
              , betaForm .zero .zero (.var 10) (.var 13)
              , betaForm .zero .zero (.var 10) (.var 14) ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.var 16)
              , betaForm .zero .zero (.succ (.var 10)) (.var 17)
              , betaForm .zero .zero (.succ (.var 10)) (.var 18) ]
          , stepForm3 trivialBeeper ]).subst 12 (.num 1)).subst 13 .zero).subst 14 .zero).subst 16 (.num 1)).subst 17 .zero).subst 18 .zero)
        =
        conjList
          [ conjList
              [ betaForm (.num 1) (.num 1) (.var 10) (.num 1)
              , betaForm .zero .zero (.var 10) .zero
              , betaForm .zero .zero (.var 10) .zero ]
          , conjList
              [ betaForm (.num 1) (.num 1) (.succ (.var 10)) (.num 1)
              , betaForm .zero .zero (.succ (.var 10)) .zero
              , betaForm .zero .zero (.succ (.var 10)) .zero ]
          , stepClosedForm ] := by
      simp [stepClosedForm, stepClosedTrivial, betaForm, Form.bEx, Form.ex, Form.and,
            Form.subst, Term.subst, subst_conjList]
    refine Eq.mpr (congrArg Derives hinner_eq) ?_
    apply conjList_intro
    intro sub hsub; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsub
    rcases hsub with rfl | rfl | rfl
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.var 10) (by simp [Term.vars])
    · apply conjList_intro
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact derives_betaForm_one_one (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
      · exact derives_betaForm_zero_zero (.succ (.var 10)) (by simp [Term.vars])
    · exact hstep_der
  · exact derives_betaForm_one_one tSucc (by simp [tSucc, Term.vars])


end PALogic
