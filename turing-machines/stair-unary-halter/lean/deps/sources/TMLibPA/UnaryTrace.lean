import TMLibPA.Trace3Seed
import TMLibPA.LineFormula

/-! A finite PA trace starts from a literal unary length given at free
variable 0. A second checked β register sequence authors exactly the
radix word; no high-level tape-position oracle is assumed. -/
namespace TMLibPA.UnaryTrace

open BeeperPA BeeperPA.Spec.PA BeeperPA.Spec.TraceEncoding BeeperPA.PATrace BeeperPA.PAControls
open TMLib.Generic TMLib.Generic.Geometry TMLibPA.RadixLine TMLibPA.Trace3
set_option autoImplicit false
set_option maxHeartbeats 1200000

def carry (b d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => push b d (carry b d n)

def start {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len : Nat) : Row :=
  ⟨stateCode (some M.start),0,(k+1)*carry (k+1) (inkCode M.blank ink) len⟩

private def wSlot (x : Nat) (atI : Term) (P : PosForm) : PosForm :=
  Trace3Seed.withSlot x 24 25 atI P

private def body (b d : Nat) : PosForm :=
  .and (wSlot 27 .zero (.eq (.var 27) .zero))
    (.and (.bAll 26 (.var 0)
      (wSlot 27 (.var 26) (wSlot 28 (.succ (.var 26))
        (.eq (.var 28) (.add (.num d) (.mul (.num b) (.var 27)))))))
      (wSlot 27 (.var 0) (.eq (.var 14) (.mul (.num b) (.var 27)))))

def inputCode (b d : Nat) : PosForm :=
  .ex 24 (.ex 25 (body b d))

def init {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) : PosForm :=
  .and (.eq (.var 12) (.num (stateCode (some M.start))))
    (.and (.eq (.var 13) .zero) (inputCode (k+1) (inkCode M.blank ink)))

private def beta (u : Env) (j : Nat) : Nat := u 24 % (1+(j+1)*u 25)

private theorem read_w (x : Nat) (i : Term) (p : PosForm) (e : Env)
    (xb : x ≠ 24) (xc : x ≠ 25) (hx : x ≠ 11) (hix : x ∉ i.vars) (hi : 11 ∉ i.vars) :
    (wSlot x i p).toForm.holds e ↔ p.toForm.holds (e.update x (beta e (i.eval e))) :=
  Trace3Seed.withSlot_exact e x 24 25 i p xb xc hix hx (by decide) (by decide) hi

private theorem body_exact (b d : Nat) (e : Env) :
    (body b d).toForm.holds e ↔
      beta e 0 = 0 ∧ (∀ i < e 0, beta e (i+1) = push b d (beta e i)) ∧
        e 14 = b * beta e (e 0) := by
  simp only [body,PosForm.toForm,and_holds]
  rw [read_w _ _ _ _ (by decide) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]),
      bAll_holds _ _ _ _ (by simp [Term.vars]),
      read_w _ _ _ _ (by decide) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars])]
  have step (i : Nat) :
      (wSlot 27 (.var 26) (wSlot 28 (.succ (.var 26))
        (.eq (.var 28) (.add (.num d) (.mul (.num b) (.var 27)))))).toForm.holds (e.update 26 i) ↔
        beta e (i+1) = push b d (beta e i) := by
    rw [read_w _ _ _ _ (by decide) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]),
        read_w _ _ _ _ (by decide) (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars])]
    simp [PosForm.toForm,Form.holds,Term.eval,eval_num,Env.update,beta,push]
  simp [step,PosForm.toForm,Form.holds,Term.eval,eval_num,Env.update]

theorem inputCode_exact (b d : Nat) (e : Env) :
    (inputCode b d).toForm.holds e ↔ e 14 = b*carry b d (e 0) := by
  simp only [inputCode,PosForm.toForm,ex_holds]
  constructor
  · rintro ⟨u,v,h⟩
    let ex := (e.update 24 u).update 25 v
    have he : ex 0 = e 0 := rfl
    have he' : ex 14 = e 14 := rfl
    obtain ⟨init,step,ret⟩ := (body_exact b d ex).mp h
    have eq : ∀ i ≤ e 0, beta ex i = carry b d i := by
      intro i hi
      induction i with
      | zero => exact init
      | succ i ih =>
        rw [step i (by rw [he]; omega),carry,ih (by omega)]
    rwa [he,he',eq _ (Nat.le_refl _)] at ret
  · intro h
    obtain ⟨u,v,hb⟩ := finiteBeta (carry b d) (e 0)
    let ex := (e.update 24 u).update 25 v
    have he : ex 0 = e 0 := rfl
    have he' : ex 14 = e 14 := rfl
    have eq (i : Nat) (hi : i ≤ e 0) : beta ex i = carry b d i :=
      ((betaSlot_exact _ _ _ _).mp (hb i hi)).symm
    refine ⟨u,v,(body_exact b d ex).mpr ⟨eq 0 (by omega),?_,?_⟩⟩
    · intro i hi
      rw [he] at hi
      rw [eq (i+1) (by omega),eq i (by omega),carry]
    · rw [he,he',eq _ (by omega),h]

theorem init_exact {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (e : Env) :
    (init M ink).toForm.holds e ↔ Trace3.read e pre = start M ink (e 0) := by
  simp [init,PosForm.toForm,and_holds,Form.holds,Term.eval,eval_num,inputCode_exact,Trace3.read,
    pre,start,Row.mk.injEq]

theorem init_scope {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    (init M ink).WellScoped := by
  simp [init,inputCode,body,wSlot,Trace3Seed.withSlot,Trace3Seed.slot,posBetaForm,
    PosForm.WellScoped,Term.vars]


theorem init_free {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    ∀ v ∈ (init M ink).toForm.freeVars, v = 0 ∨ preVar v := by
  intro v hv
  simp [init,inputCode,body,wSlot,Trace3Seed.withSlot,Trace3Seed.slot,posBetaForm,
    PosForm.toForm,Form.bEx,Form.bAll] at hv
  simp [Form.and,Form.ex,Form.freeVars,Term.vars,vars_num] at hv
  simp only [preVar,pre]
  omega

/-- Guarded native unary input, not a native read from a numerical code. -/
def unaryConfig {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len : Nat) : Config n k Int :=
  ⟨some M.start,M.startHead,fun x =>
    if M.startHead+1 ≤ x ∧ x ≤ M.startHead+(len:Int) then ink else M.blank⟩

private theorem carry_digit (b d : Nat) (hd : d < b) (n i : Nat) :
    atDigit b (carry b d n) i = if i < n then d else 0 := by
  induction n generalizing i with
  | zero => simp [carry]
  | succ n ih =>
    cases i with
    | zero => simp [carry,atDigit_push_zero hd]
    | succ i =>
      rw [carry,atDigit_push_succ hd,ih]
      simp

theorem start_represents {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len : Nat) :
    Represents M.blank (unaryConfig M ink len) (start M ink len) := by
  let b := k+1
  have hz : 0 < b := by omega
  have hd := inkCode_lt M.blank ink
  have hh : b*carry b (inkCode M.blank ink) len =
      push b 0 (carry b (inkCode M.blank ink) len) := by simp [push]
  refine ⟨rfl,?_,?_⟩
  · intro i
    have out : ¬ (M.startHead+1 ≤ M.startHead-((i:Int)+1) ∧
        M.startHead-((i:Int)+1) ≤ M.startHead+(len:Int)) := by omega
    simp [start,unaryConfig,out]
  · intro i
    have eq : (start M ink len).right = push b 0 (carry b (inkCode M.blank ink) len) := hh
    rw [eq]
    cases i with
    | zero =>
      rw [atDigit_push_zero hz]
      have out : ¬ (M.startHead+1 ≤ M.startHead ∧ M.startHead ≤ M.startHead+(len:Int)) := by omega
      simp [unaryConfig,out]
    | succ i =>
      rw [atDigit_push_succ hz,carry_digit _ _ hd]
      have iff : (M.startHead+1 ≤ M.startHead+((i+1:Nat):Int) ∧
        M.startHead+((i+1:Nat):Int) ≤ M.startHead+(len:Int)) ↔ i < len := by omega
      change (if i < len then inkCode M.blank ink else 0) =
        inkCode M.blank (if (M.startHead+1 ≤ M.startHead+((i+1:Nat):Int) ∧
          M.startHead+((i+1:Nat):Int) ≤ M.startHead+(len:Int)) then ink else M.blank)
      by_cases yes : i < len
      · rw [if_pos yes,if_pos (iff.mpr yes)]
      · rw [if_neg yes,if_neg (fun h => yes (iff.mp h)),inkCode_blank]

theorem seq_represents {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (len t : Nat) :
    Represents M.blank (M.advance t (unaryConfig M ink len))
      (seq (start M ink len) (fun r => (fire M r).1) t) := by
  induction t with
  | zero => exact start_represents M ink len
  | succ t ih =>
    rw [M.advance_succ_end,seq]
    exact (fire_exact M geom ih).1

/-- Only the observer bit is replaced; a genuine defined arm with
absent successor is a moving H, distinct from an undefined slot. -/
def observeHalt {n k : Nat} (M : Machine n k Int LR) : Machine n k Int LR :=
  { M with transition := (fun q r => (M.transition q r).map
      (fun a => { a with marked := a.next.isNone })) }

theorem observeHalt_fire {n k : Nat} (M : Machine n k Int LR) (r : Row) :
    (fire (observeHalt M) r).2.beep = true ↔ (fire M r).2.stop = some .explicitHalt := by
  unfold fire
  rw [show (observeHalt M).blank = M.blank from rfl]
  cases e : readState (n := n) r.state with
  | none => simp [Tick.beep,Tick.stop]
  | some q =>
    cases a : (readInk M.blank (r.right % (k+1))).bind (M.transition q) with
    | none =>
      have x : (readInk M.blank (r.right%(k+1))).bind ((observeHalt M).transition q) = none := by
        cases h : readInk M.blank (r.right%(k+1)) <;> simp_all [observeHalt]
      simp [a,x,Tick.beep,Tick.stop]
    | some arm =>
      have x : (readInk M.blank (r.right%(k+1))).bind ((observeHalt M).transition q) =
          some {arm with marked := arm.next.isNone} := by
        cases h : readInk M.blank (r.right%(k+1)) <;> simp_all [observeHalt]
      cases h : arm.next <;> simp [a,x,h,Tick.beep,Tick.stop]

def haltPos {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) : PosForm :=
  Trace3Seed.trace (init M ink) (LineFormula.stepPos M)
    (LineFormula.eventPos (observeHalt M)) (.var 1)

def HaltAt {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len t : Nat) : Prop :=
  (M.step (M.advance t (unaryConfig M ink len))).2.stop = some .explicitHalt

theorem halt_exact {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (env : Env) :
    (haltPos M ink).toForm.holds env ↔ HaltAt M ink (env 0) (env 1) := by
  have event (e : Env) :
      (LineFormula.eventPos (observeHalt M)).toForm.holds e ↔
        (fire M (Trace3.read e pre)).2.stop = some .explicitHalt :=
    (LineFormula.event_exact (observeHalt M) e).trans (observeHalt_fire M _)
  rw [haltPos,Trace3Seed.exact (start M ink) _ _ _ _ (by simp [Term.vars])
    (fun r => (fire M r).1) (fun r => (fire M r).2.stop = some .explicitHalt)
    (init_exact M ink) (LineFormula.step_exact M) event env]
  unfold HaltAt
  simp only [Term.eval]
  rw [(fire_exact M geom (seq_represents M geom ink (env 0) (env 1))).2]

theorem halt_scope {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    (haltPos M ink).WellScoped :=
  Trace3Seed.scope _ _ _ _ (by simp [Term.vars]) (init_scope M ink)
    (LineFormula.step_scope M) (LineFormula.event_scope (observeHalt M))

theorem halt_free {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    ∀ v ∈ (haltPos M ink).toForm.freeVars, v = 0 ∨ v = 1 := by
  intro v hv
  simpa [Term.vars] using Trace3Seed.free _ _ _ _ (init_free M ink)
    (LineFormula.step_free M) (LineFormula.event_free (observeHalt M)) v hv


theorem halt_sigma1 {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    Sigma1Form (haltPos M ink).toForm :=
  sigma_of_scoped _ (halt_scope M ink)

def totalFormula {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) : Form :=
  .all 0 (.ex 1 (haltPos M ink).toForm)

theorem total_closed {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) :
    (totalFormula M ink).freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  simp only [totalFormula,Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne] at hv
  rcases halt_free M ink v hv.1.1 with z|one
  · exact hv.2 z
  · exact hv.1.2 one

theorem total_holds {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (env : Env) :
    (totalFormula M ink).holds env ↔ ∀ len, ∃ t, HaltAt M ink len t := by
  change (∀ len, (Form.ex 1 (haltPos M ink).toForm).holds (env.update 0 len)) ↔ _
  simp only [ex_holds,halt_exact M geom,Env.update,show (0:Nat) ≠ 1 by decide,
    if_false,if_true]

def atInput {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len : Nat) : PosForm :=
  (haltPos M ink).subst 0 (.num len)

def numeral {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len t : Nat) : PosForm :=
  (atInput M ink len).subst 1 (.num t)

theorem atInput_holds {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (len : Nat) (env : Env) :
    (atInput M ink len).toForm.holds env ↔ HaltAt M ink len (env 1) := by
  rw [atInput,PosForm.toForm_subst,holds_subst _ _ _ (safeSubst_of_vars_nil _ (vars_num _) _),
    halt_exact M geom]
  simp [Env.update,eval_num]

theorem numeral_holds {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (len t : Nat) (env : Env) :
    (numeral M ink len t).toForm.holds env ↔ HaltAt M ink len t := by
  rw [numeral,PosForm.toForm_subst,holds_subst _ _ _ (safeSubst_of_vars_nil _ (vars_num _) _),
    atInput_holds M geom]
  simp [Env.update,eval_num]

theorem numeral_closed {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len t : Nat) :
    (numeral M ink len t).toForm.freeVars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  rw [numeral,atInput,PosForm.toForm_subst,PosForm.toForm_subst] at hv
  obtain ⟨h,one⟩ := freeVars_subst_closed _ _ (vars_num t) v hv
  obtain ⟨h,zero⟩ := freeVars_subst_closed _ _ (vars_num len) v h
  exact (halt_free M ink v h).elim zero one

/-- Every genuinely valid concrete native halt trace yields a positive
object-PA proof of the exact closed two-numeral instance. No uniform
object-PA totality claim is made. -/
theorem numeral_derives_iff {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (len t : Nat) :
    Derives (numeral M ink len t).toForm ↔ HaltAt M ink len t := by
  constructor
  · intro d
    exact (numeral_holds M geom ink len t env0).mp (BeeperPA.pa_sound d env0)
  · intro native
    refine (numeral M ink len t).sigma1_complete (numeral_closed M ink len t) ?_
      ((numeral_holds M geom ink len t env0).mpr native)
    apply PosForm.wellScoped_subst _ _ (vars_num t)
    apply PosForm.wellScoped_subst _ _ (vars_num len)
    exact halt_scope M ink

/-- This is an actual Hilbert all-elimination derivation on the newly
defined totality AST, not a substitution just in external semantics. -/
theorem total_instance {n k : Nat} (M : Machine n k Int LR) (ink : Fin k) (len : Nat)
    (all : Derives (totalFormula M ink)) :
    Derives (.ex 1 (atInput M ink len).toForm) := by
  have h : Derives ((Form.ex 1 (haltPos M ink).toForm).subst 0 (.num len)) :=
    Derives.mp (Derives.allElim 0 (.num len) _ (safeSubst_of_vars_nil _ (vars_num _) _)) all
  rw [atInput,PosForm.toForm_subst]
  simpa only [subst_ex_ne (x:=0) (y:=1) (by decide)] using h

/-- Given a checked concrete trace, PA can introduce the same native
clock as an existential totality-instance witness. -/
theorem witnessed_instance {n k : Nat} (M : Machine n k Int LR) (geom : M.geometry = Geometry.line)
    (ink : Fin k) (len t : Nat) (h : HaltAt M ink len t) :
    Derives (.ex 1 (atInput M ink len).toForm) := by
  apply ex_intro (safeSubst_of_vars_nil 1 (vars_num t) _)
  rw [← PosForm.toForm_subst]
  exact (numeral_derives_iff M geom ink len t).mpr h

end TMLibPA.UnaryTrace
