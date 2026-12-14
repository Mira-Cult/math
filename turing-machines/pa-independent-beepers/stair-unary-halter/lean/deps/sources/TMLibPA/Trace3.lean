import BeeperPA.PAOrdinalAnalysis
import BeeperPA.PAControls
import TMLibPA.RadixLine

/-! Reusable positive PA trace for three numerical coordinates. The local
physical step/observer constraints are supplied and justified separately. -/
namespace TMLibPA.Trace3

open BeeperPA BeeperPA.Spec.PA BeeperPA.Spec.TraceEncoding BeeperPA.PATrace BeeperPA.PAControls
open TMLibPA.RadixLine
set_option autoImplicit false
set_option maxHeartbeats 800000

private def codes (e : Env) (b c i : Nat) : Nat := e b % (1 + (i+1)*e c)

private def slot (b c : Nat) (i : Term) (value : Term) : PosForm :=
  posBetaForm (.var b) (.var c) i value

private theorem slot_exact (e : Env) (b c : Nat) (i value : Term)
    (hb : b ≠ 11) (hc : c ≠ 11) (hi : 11 ∉ i.vars) (hv : 11 ∉ value.vars) :
    (slot b c i value).toForm.holds e ↔ value.eval e = codes e b c (i.eval e) := by
  change (betaForm (.var b) (.var c) i value).holds e ↔ _
  rw [betaForm_exact e _ _ _ _
    (by simpa [Term.vars] using Ne.symm hb) (by simpa [Term.vars] using Ne.symm hc) hi hv]
  exact betaSlot_exact _ _ _ _

def withSlot (x b c : Nat) (i : Term) (P : PosForm) : PosForm :=
  .bEx x (.succ (.var b)) (.and (slot b c i (.var x)) P)

private theorem withSlot_exact (e : Env) (x b c : Nat) (i : Term) (P : PosForm)
    (xb : x ≠ b) (xc : x ≠ c) (hix : x ∉ i.vars) (hx : x ≠ 11)
    (hb : b ≠ 11) (hc : c ≠ 11) (hi : 11 ∉ i.vars) :
    (withSlot x b c i P).toForm.holds e ↔ P.toForm.holds (e.update x (codes e b c (i.eval e))) := by
  unfold withSlot
  simp only [PosForm.toForm]
  rw [bEx_holds _ _ _ _ (by simpa [Term.vars] using xb)]
  have h (v : Nat) :
      (slot b c i (.var x)).toForm.holds (e.update x v) ↔ v = codes e b c (i.eval e) := by
    rw [slot_exact _ b c _ _ hb hc hi (by simpa [Term.vars] using Ne.symm hx)]
    rw [eval_update_of_not_mem _ _ _ _ hix]
    simp [Term.eval,codes,Env.update,Ne.symm xb,Ne.symm xc]
  constructor
  · rintro ⟨v,_,hv⟩
    rw [and_holds,h] at hv
    simpa [hv.1] using hv.2
  · intro hp
    refine ⟨codes e b c (i.eval e),?_,(and_holds ..).mpr ⟨(h _).mpr rfl,hp⟩⟩
    have hmod := Nat.mod_le (e b) (1 + (i.eval e+1)*e c)
    simp only [Term.eval]
    unfold codes
    omega

structure Fields where
  state : Nat
  left : Nat
  right : Nat

def pre : Fields := ⟨12,13,14⟩
def post : Fields := ⟨16,17,18⟩

def decode (e : Env) (i : Nat) : Row :=
  ⟨codes e 2 3 i,codes e 4 5 i,codes e 6 7 i⟩

def load (e : Env) (f : Fields) (r : Row) : Env :=
  ((e.update f.state r.state).update f.left r.left).update f.right r.right

def read (e : Env) (f : Fields) : Row := ⟨e f.state,e f.left,e f.right⟩

@[simp] theorem read_load_pre (e : Env) (r : Row) : read (load e pre r) pre = r := by
  cases r
  simp [read,load,pre,Env.update]

@[simp] theorem read_load_post (e : Env) (r : Row) : read (load e post r) post = r := by
  cases r
  simp [read,load,post,Env.update]

@[simp] theorem read_load_post_pre (e : Env) (r : Row) : read (load e post r) pre = read e pre := by
  simp [read,load,pre,post,Env.update]

private theorem decode_load_pre (e : Env) (r : Row) (i : Nat) :
    decode (load e pre r) i = decode e i := by
  simp [decode,codes,load,pre,Env.update]

def withRow (f : Fields) (i : Term) (P : PosForm) : PosForm :=
  withSlot f.state 2 3 i (withSlot f.left 4 5 i (withSlot f.right 6 7 i P))

private theorem small_not {i : Term} (h : ∀ v ∈ i.vars, v < 11) {x : Nat} (hx : 11 ≤ x) :
    x ∉ i.vars := fun e => by have := h x e; omega

private theorem withRow_pre (e : Env) (i : Term) (P : PosForm) (hi : ∀ v ∈ i.vars, v < 11) :
    (withRow pre i P).toForm.holds e ↔ P.toForm.holds (load e pre (decode e (i.eval e))) := by
  unfold withRow pre
  simp only
  rw [withSlot_exact _ 12 2 3 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide)),
      withSlot_exact _ 13 4 5 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide)),
      withSlot_exact _ 14 6 7 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide))]
  have h12 (u : Env) (v : Nat) : i.eval (u.update 12 v) = i.eval u :=
    eval_update_of_not_mem _ _ _ _ (small_not hi (by decide))
  have h13 (u : Env) (v : Nat) : i.eval (u.update 13 v) = i.eval u :=
    eval_update_of_not_mem _ _ _ _ (small_not hi (by decide))
  simp [load,decode,codes,Env.update,h12,h13]

private theorem withRow_post (e : Env) (i : Term) (P : PosForm) (hi : ∀ v ∈ i.vars, v < 11) :
    (withRow post i P).toForm.holds e ↔ P.toForm.holds (load e post (decode e (i.eval e))) := by
  unfold withRow post
  simp only
  rw [withSlot_exact _ 16 2 3 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide)),
      withSlot_exact _ 17 4 5 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide)),
      withSlot_exact _ 18 6 7 _ _ (by decide) (by decide) (small_not hi (by decide))
       (by decide) (by decide) (by decide) (small_not hi (by decide))]
  have h16 (u : Env) (v : Nat) : i.eval (u.update 16 v) = i.eval u :=
    eval_update_of_not_mem _ _ _ _ (small_not hi (by decide))
  have h17 (u : Env) (v : Nat) : i.eval (u.update 17 v) = i.eval u :=
    eval_update_of_not_mem _ _ _ _ (small_not hi (by decide))
  simp [load,decode,codes,Env.update,h16,h17]

private def initial (r : Row) : PosForm :=
  .and (slot 2 3 .zero (.num r.state))
    (.and (slot 4 5 .zero (.num r.left)) (slot 6 7 .zero (.num r.right)))

private theorem initial_exact (e : Env) (r : Row) :
    (initial r).toForm.holds e ↔ decode e 0 = r := by
  simp only [initial,PosForm.toForm,and_holds]
  rw [slot_exact _ _ _ _ _ (by decide) (by decide) (by simp [Term.vars]) (by simp [vars_num]),
      slot_exact _ _ _ _ _ (by decide) (by decide) (by simp [Term.vars]) (by simp [vars_num]),
      slot_exact _ _ _ _ _ (by decide) (by decide) (by simp [Term.vars]) (by simp [vars_num])]
  cases r
  simp only [eval_num,Term.eval,decode,Row.mk.injEq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a.symm,b.symm,c.symm⟩,fun ⟨a,b,c⟩ => ⟨a.symm,b.symm,c.symm⟩⟩

def tracePrefix (start : Row) (step finish : PosForm) (clock : Term) : PosForm :=
  let body := PosForm.and (initial start)
    (.and (.bAll 10 clock (withRow pre (.var 10) (withRow post (.succ (.var 10)) step)))
      (withRow pre clock finish))
  .ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7 body)))))

def seq (start : Row) (step : Row → Row) : Nat → Row
  | 0 => start
  | t+1 => step (seq start step t)

private theorem can_decode (f : Nat → Row) (t : Nat) (env : Env) :
    ∃ (b c d e g h : Nat), ∀ i ≤ t,
      decode (((((env.update 2 b).update 3 c).update 4 d).update 5 e).update 6 g |>.update 7 h) i = f i := by
  obtain ⟨b,c,hs⟩ := finiteBeta (fun i => (f i).state) t
  obtain ⟨d,e,hl⟩ := finiteBeta (fun i => (f i).left) t
  obtain ⟨g,h,hr⟩ := finiteBeta (fun i => (f i).right) t
  refine ⟨b,c,d,e,g,h,?_⟩
  intro i hi
  have hh1 := (betaSlot_exact _ _ _ _).mp (hs i hi)
  have hh2 := (betaSlot_exact _ _ _ _).mp (hl i hi)
  have hh3 := (betaSlot_exact _ _ _ _).mp (hr i hi)
  cases E : f i
  simpa [decode,codes,Env.update,E] using And.intro hh1.symm (And.intro hh2.symm hh3.symm)

theorem prefix_exact (start : Row) (step finish : PosForm) (clock : Term)
    (hc : ∀ v ∈ clock.vars, v < 2)
    (f : Row → Row) (p : Row → Prop)
    (hs : ∀ e : Env, step.toForm.holds e ↔ read e post = f (read e pre))
    (hf : ∀ e : Env, finish.toForm.holds e ↔ p (read e pre))
    (env : Env) :
    (tracePrefix start step finish clock).toForm.holds env ↔ p (seq start f (clock.eval env)) := by
  let t := clock.eval env
  have hclock (e : Env) (x v : Nat) (hx : 2 ≤ x) :
      clock.eval (e.update x v) = clock.eval e := eval_update_of_vars_lt _ _ _ _ _ hc hx
  have hc10 : 10 ∉ clock.vars := fun hx => by have := hc 10 hx; omega
  have hc11 : ∀ v ∈ clock.vars, v < 11 := fun v hv => by have := hc v hv; omega
  have step_eq (e : Env) (i : Nat) :
      (withRow pre (.var 10) (withRow post (.succ (.var 10)) step)).toForm.holds (e.update 10 i)
        ↔ decode e (i+1) = f (decode e i) := by
    rw [withRow_pre _ _ _ (by simp [Term.vars]),
        withRow_post _ _ _ (by simp [Term.vars]),hs]
    simp only [read_load_post,read_load_post_pre,read_load_pre]
    have e₁ : (Term.var 10).eval (e.update 10 i) = i := by simp [Term.eval,Env.update]
    have e₂ : (Term.succ (.var 10)).eval (load (e.update 10 i) pre (decode (e.update 10 i) i)) = i+1 := by
      simp [Term.eval,load,pre,Env.update]
    rw [e₁,e₂,decode_load_pre]
    simp [decode,codes,Env.update]
  have body (e : Env) (he : clock.eval e = t) :
      (.and (initial start) (.and
        (.bAll 10 clock (withRow pre (.var 10) (withRow post (.succ (.var 10)) step)))
        (withRow pre clock finish)) : PosForm).toForm.holds e ↔
          decode e 0 = start ∧ (∀ i < t, decode e (i+1) = f (decode e i)) ∧ p (decode e t) := by
    simp only [PosForm.toForm,and_holds]
    rw [initial_exact,bAll_holds _ _ _ _ hc10,withRow_pre _ _ _ hc11,hf,read_load_pre,he]
    simp [step_eq]
  simp only [tracePrefix,PosForm.toForm,ex_holds]
  constructor
  · rintro ⟨b,c,d,e,g,h,hw⟩
    let u := (((((env.update 2 b).update 3 c).update 4 d).update 5 e).update 6 g).update 7 h
    have hu : clock.eval u = t := by unfold u; repeat rw [hclock _ _ _ (by decide)]
    obtain ⟨hz,hs',hp⟩ := (body u hu).mp hw
    have proof : ∀ j ≤ t, decode u j = seq start f j := by
      intro j hj
      induction j with
      | zero => exact hz
      | succ j ih => rw [hs' j (by omega),seq,ih (by omega)]
    rwa [proof t (by omega)] at hp
  · intro hp
    obtain ⟨b,c,d,e,g,h,hall⟩ := can_decode (seq start f) t env
    let u := (((((env.update 2 b).update 3 c).update 4 d).update 5 e).update 6 g).update 7 h
    have hu : clock.eval u = t := by unfold u; repeat rw [hclock _ _ _ (by decide)]
    refine ⟨b,c,d,e,g,h,(body u hu).mpr ?_⟩
    refine ⟨hall 0 (by omega),?_,?_⟩
    · intro i hi
      rw [hall (i+1) (by omega),hall i (by omega),seq]
    · rwa [hall t (by omega)]

/-- Structural transfer into the library's actual syntactic Σ₁ fragment. -/
theorem sigma_of_scoped (P : PosForm) (h : P.WellScoped) : Sigma1Form P.toForm := by
  induction P with
  | top => exact .top
  | bot => exact .bot
  | eq t u => exact .eq t u
  | lt t u => exact .lt t u
  | and p q ip iq => exact .and (ip h.1) (iq h.2)
  | or p q ip iq => exact .or (ip h.1) (iq h.2)
  | bEx x b p ih => exact .bEx x b (ih h.2)
  | bAll x b p ih => exact .bAll x b h.1 (ih h.2)
  | ex x p ih => exact .ex x (ih h)

private theorem withRow_scope (f : Fields) (hf : f = pre ∨ f = post) (i : Term) (P : PosForm)
    (hp : P.WellScoped) : (withRow f i P).WellScoped := by
  rcases hf with rfl | rfl <;>
    simp [withRow,withSlot,slot,posBetaForm,pre,post,PosForm.WellScoped,Term.vars,hp]

theorem prefix_scope (start : Row) (step finish : PosForm) (clock : Term)
    (hc : ∀ v ∈ clock.vars, v < 2) (hs : step.WellScoped) (hf : finish.WellScoped) :
    (tracePrefix start step finish clock).WellScoped := by
  refine ⟨by simp [initial,slot,posBetaForm,PosForm.WellScoped,Term.vars],?_,?_⟩
  · refine ⟨fun h => by have := hc 10 h; omega,?_⟩
    exact withRow_scope _ (.inl rfl) _ _ (withRow_scope _ (.inr rfl) _ _ hs)
  · exact withRow_scope _ (.inl rfl) _ _ hf

theorem free_and {A B : PosForm} {v : Nat} :
    v ∈ (PosForm.and A B).toForm.freeVars ↔ v ∈ A.toForm.freeVars ∨ v ∈ B.toForm.freeVars := by
  simp [PosForm.toForm,Form.and,Form.freeVars]

theorem free_or {A B : PosForm} {v : Nat} :
    v ∈ (PosForm.or A B).toForm.freeVars ↔ v ∈ A.toForm.freeVars ∨ v ∈ B.toForm.freeVars := by
  simp [PosForm.toForm,Form.or,Form.freeVars]

private theorem free_slot {b c : Nat} {i a : Term} {v : Nat}
    (h : v ∈ (slot b c i a).toForm.freeVars) :
    v = b ∨ v = c ∨ v ∈ i.vars ∨ v ∈ a.vars := by
  change v ∈ (betaForm (.var b) (.var c) i a).freeVars at h
  simpa [Term.vars] using freeVars_betaForm_subset h

private theorem free_withSlot {x b c : Nat} {i : Term} {P : PosForm} {v : Nat}
    (h : v ∈ (withSlot x b c i P).toForm.freeVars) :
    v ≠ x ∧ (v = b ∨ v = c ∨ v ∈ i.vars ∨ v ∈ P.toForm.freeVars) := by
  obtain ⟨hn,h⟩ := freeVars_bEx_subset h
  refine ⟨hn,?_⟩
  rcases h with hb | hP
  · exact .inl (by simpa [Term.vars] using hb)
  · rcases free_and.mp hP with hS | h
    · rcases free_slot hS with rfl | rfl | hm | hm
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hm))
      · exact False.elim (hn (by simpa [Term.vars] using hm))
    · exact .inr (.inr (.inr h))

def CodeVar (v : Nat) : Prop := 2 ≤ v ∧ v ≤ 7

private theorem free_withRow {f : Fields} {i : Term} {P : PosForm} {v : Nat}
    (h : v ∈ (withRow f i P).toForm.freeVars) :
    CodeVar v ∨ v ∈ i.vars ∨
      (v ∈ P.toForm.freeVars ∧ v ≠ f.state ∧ v ≠ f.left ∧ v ≠ f.right) := by
  obtain ⟨hS,h⟩ := free_withSlot h
  rcases h with rfl | rfl | h | h
  · exact .inl (by unfold CodeVar; decide)
  · exact .inl (by unfold CodeVar; decide)
  · exact .inr (.inl h)
  obtain ⟨hL,h⟩ := free_withSlot h
  rcases h with rfl | rfl | h | h
  · exact .inl (by unfold CodeVar; decide)
  · exact .inl (by unfold CodeVar; decide)
  · exact .inr (.inl h)
  obtain ⟨hR,h⟩ := free_withSlot h
  rcases h with rfl | rfl | h | h
  · exact .inl (by unfold CodeVar; decide)
  · exact .inl (by unfold CodeVar; decide)
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h,hS,hL,hR⟩)

def preVar (x : Nat) : Prop := x = pre.state ∨ x = pre.left ∨ x = pre.right
def postVar (x : Nat) : Prop := x = post.state ∨ x = post.left ∨ x = post.right

theorem prefix_free (start : Row) (step finish : PosForm) (clock : Term)
    (hs : ∀ v ∈ step.toForm.freeVars, preVar v ∨ postVar v)
    (hf : ∀ v ∈ finish.toForm.freeVars, preVar v) :
    ∀ v ∈ (tracePrefix start step finish clock).toForm.freeVars, v ∈ clock.vars := by
  intro v H
  simp only [tracePrefix,PosForm.toForm,Form.ex,Form.freeVars,List.mem_filter,bne_iff_ne] at H
  obtain ⟨⟨⟨⟨⟨⟨H,h7⟩,h6⟩,h5⟩,h4⟩,h3⟩,h2⟩ := H
  have noc : ¬ CodeVar v := by unfold CodeVar; omega
  rcases List.mem_append.mp H with hi | H
  · change v ∈ (initial start).toForm.freeVars at hi
    simp only [initial,free_and] at hi
    rcases hi with hi | hi | hi <;>
      have hx := free_slot hi <;> simp [Term.vars,vars_num] at hx <;> omega
  rcases List.mem_append.mp H with hb | hf'
  · obtain ⟨hn,hx⟩ := freeVars_bAll_subset hb
    rcases hx with h | hx
    · exact h
    rcases free_withRow hx with co | h | ⟨hx,hp1,hp2,hp3⟩
    · exact False.elim (noc co)
    · simp [Term.vars,hn] at h
    rcases free_withRow hx with co | h | ⟨hx,ht1,ht2,ht3⟩
    · exact False.elim (noc co)
    · simp [Term.vars,hn] at h
    · rcases hs v hx with h | h
      · rcases h with h | h | h <;> contradiction
      · rcases h with h | h | h <;> contradiction
  · rcases free_withRow hf' with co | h | ⟨h,hp1,hp2,hp3⟩
    · exact False.elim (noc co)
    · exact h
    · rcases hf v h with h | h | h <;> contradiction

end TMLibPA.Trace3
