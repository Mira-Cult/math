import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelPort
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

def ArgsWithin (k : Nat) {Γ Δ : List Ty} : Args Γ Δ → Prop
  | .nil => True
  | .cons x xs => Within k x ∧ ArgsWithin k xs

def PoolWithin (k : Nat) {Γ : List Ty} {es : List Entry} : PoolArgs Γ es → Prop
  | .nil => True
  | .dead p => PoolWithin k p
  | .port x f p => Within k x ∧ Within k f ∧ PoolWithin k p
  | .val x p => Within k x ∧ PoolWithin k p

def ReadWithin (k : Nat) {Γ Δ : List Ty} (r : Read Γ Δ) := ∀ i A h, Within k (r i A h)

theorem closeEnvLevel {k : Nat} (Γ : List Ty) {A : Ty} (pf : ∀ a∈Γ,a.parameterFree)
    (e : Checked Γ A) (hΓ : ∀ a∈Γ,a.level≤k) (he : Within k e) : Within k (closeEnv Γ pf e) := by
  induction Γ generalizing A with
  | nil => exact he
  | cons a as ih =>
    unfold closeEnv
    exact ih _ _ (fun b hb=>hΓ b (List.mem_cons_of_mem _ hb)) (Within.lam (hΓ a List.mem_cons_self) he)

theorem applyClosedLevel {k : Nat} {Γ Δ : List Ty} {A : Ty} (args : Args Γ Δ)
    (f : Checked Γ (abstractType Δ A)) (hf : Within k f) (hs : ArgsWithin k args) : Within k (applyClosed args f) := by
  induction args generalizing A with
  | nil => exact hf
  | cons x xs ih => exact Within.app (ih f hf hs.2) hs.1

theorem invokeLevel {k : Nat} {Γ Δ : List Ty} {A : Ty} (e : Checked Δ A)
    (pf : ∀ a∈Δ,a.parameterFree) (args : Args Γ Δ) (hΔ : ∀ a∈Δ,a.level≤k) (he : Within k e) (ha : ArgsWithin k args) : Within k (invoke e pf args) :=
  applyClosedLevel _ _ (Within.appendEnv (closeEnvLevel Δ pf e hΔ he) Γ) ha

theorem argsAppendLevel {k : Nat} {Γ Δ E : List Ty} {x : Args Γ Δ} {y : Args Γ E}
    (hx : ArgsWithin k x) (hy : ArgsWithin k y) : ArgsWithin k (x.append y) := by
  induction x with
  | nil => exact hy
  | cons a as ih => exact ⟨hx.1,ih hx.2⟩

theorem poolArgsLevel {k : Nat} {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (hp : PoolWithin k p) : ArgsWithin k p.args := by
  induction p with
  | nil => trivial
  | dead p ih => exact ih hp
  | port x f p ih => exact ⟨hp.1,hp.2.1,ih hp.2.2⟩
  | val x p ih => exact ⟨hp.1,ih hp.2⟩

theorem pickLevel {k : Nat} {Γ : List Ty} {es : List Entry} (p : PoolArgs Γ es) (hp : PoolWithin k p) (i : Nat) (A : Form)
    (fallback : Checked Γ (valueType A)) (hf : Within k fallback) : Within k ((p.pick i A).getD fallback) := by
  induction p generalizing i with
  | nil => exact hf
  | dead p ih => cases i with | zero => exact hf | succ i => exact ih hp i
  | port x f p ih =>
    cases i with
    | zero =>
      unfold PoolArgs.pick
      split
      · exact Within.castType _ hp.1
      · split
        · exact Within.castType _ hp.2.1
        · exact hf
    | succ i => exact ih hp.2.2 i
  | @val a es x p ih =>
    cases i with
    | zero => unfold PoolArgs.pick; split; exact Within.castType _ hp.1; exact hf
    | succ i => exact ih hp.2 i

theorem argsReadLevel {k : Nat} {Γ : List Ty} (Δ : List Ty) (r : Read Γ Δ) (hr : ReadWithin k r) : ArgsWithin k (argsRead Δ r) := by
  induction Δ with
  | nil => trivial
  | cons a as ih => exact ⟨hr 0 a rfl,ih _ (fun i a h=>hr (i+1) a h)⟩

theorem poolReadLevel {k : Nat} {Γ : List Ty} (es : List Entry) (r : Read Γ (poolTypes es)) (hr : ReadWithin k r) : PoolWithin k (poolRead es r) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    cases e with
    | dead => exact ih r hr
    | port => exact ⟨hr 0 _ rfl,hr 1 _ rfl,ih _ (fun i a h=>hr (i+2) a h)⟩
    | val a => exact ⟨hr 0 _ rfl,ih _ (fun i a h=>hr (i+1) a h)⟩

theorem readSelfLevel {k : Nat} (Γ : List Ty) (pf : ∀ a∈Γ,a.parameterFree) (hΓ : ∀ a∈Γ,a.level≤k) : ReadWithin k (readSelf Γ pf) := by
  intro i A h; exact Within.var (hΓ _ (List.mem_of_getElem? h))

theorem poolLevel {m d z : Nat} {base : Bool} (es : List Entry) (h : ∀ e∈es,e.check m d z base) : ∀ A∈poolTypes es,A.level≤m+1 := by
  induction es with
  | nil => simp [poolTypes]
  | cons e es ih =>
    intro A ha
    have htail := ih (fun e he=>h e (List.mem_cons_of_mem _ he))
    cases e with
    | dead => exact htail _ ha
    | port =>
      simp only [poolTypes,entryTypes,List.cons_append,List.nil_append,List.mem_cons] at ha
      rcases ha with rfl|rfl|ha
      · simp [O,valueType,Ty.level]
      · simp [Form.request,Form.numeral,valueType,Ty.level]
      · exact htail _ ha
    | val a =>
      simp only [poolTypes,entryTypes,List.cons_append,List.nil_append,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact (formAtLevel ((Bool.and_eq_true _ _).mp (h (.val a) List.mem_cons_self)).1).2
      · exact htail _ ha

theorem contextLevel {q : Plan} {m d : Nat} (h : q.valid m d) : ∀ a∈context q,a.level≤m+1 := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · simp only [Plan.valid,Bool.and_eq_true,and_assoc,List.all_eq_true] at h
    exact poolLevel (m:=m) (d:=d) (z:=q.depth) (base:=q.base) q.pool h.2.2.2.2.2 a ha
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
    simp [Ty.level]

theorem goalLevel {q : Plan} {m d : Nat} (h : q.valid m d) : (valueType q.goal).level≤m+1 := by
  simp only [Plan.valid,Bool.and_eq_true,and_assoc] at h
  exact (formAtLevel h.2.2.2.1).2

theorem canonicalPoolLevel {q : Plan} {m d : Nat} (h : q.valid m d) : PoolWithin (m+1) (canonicalPool h) := by
  unfold canonicalPool
  apply poolReadLevel
  intro i A hi
  exact readSelfLevel _ _ (contextLevel h) _ _ _

theorem canonicalDefaultsLevel {q : Plan} {m d : Nat} (h : q.valid m d) : ∀ i, Within (m+1) (canonicalDefaults h i) := by
  intro i; unfold canonicalDefaults defaults readSuffix
  apply readSelfLevel _ _ (contextLevel h)

#print axioms contextLevel
#print axioms canonicalPoolLevel
#print axioms canonicalDefaultsLevel
end Aperture.Graded.Port.DirectReader
