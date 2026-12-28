import LaverEmbeddingPeriods.LeastRun

/-! A single finite first-order formula for a bound on all witnesses
at all input tuples from a named set. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u
variable {V : Type u} {m : Rel V} {S A B : V} {σ : Nat → V} {k r n : Nat} {p : Form}

def Respond (m : Rel V) (S B : V) (p : Form) (τ : Nat → V) :=
  (∃ x, m x S ∧ Sat m S (push x τ) p) → ∃ x, m x B ∧ Sat m S (push x τ) p

def fill (σ : Nat → V) (n : Nat) (i : Nat) := σ (i%n)

theorem fill_ok (le : arity p ≤ n) {τ : Nat → V}
    (allτ : ∀ i, i<n → σ i=τ i) :
    Respond m S B p (fill σ n) → Respond m S B p τ := by
  have eq (x : V) : Sat m S (push x (fill σ n)) p ↔ Sat m S (push x τ) p := by
    apply sat_congr
    intro i h
    cases i with
    | zero => rfl
    | succ j =>
      change σ (j%n)=τ j
      rw [Nat.mod_eq_of_lt (show j<n by omega)]
      exact allτ j (by omega)
  rintro h ⟨x,xs,xp⟩
  obtain ⟨y,yb,yp⟩ := h ⟨x,xs,(eq x).mpr xp⟩
  exact ⟨y,yb,(eq y).mp yp⟩

/-- After n parameters, the bound B is at n. The new witness
occupies slot 0, so the B guard is at n+1. -/
def request (n : Nat) (p : Form) : Form :=
  let t := scope p none (raise (fun i => i%n))
  .imp (.ex t) (.ex (.and (.mem 0 (n+1)) t))

theorem request_code (tr : Transitive m S) (bS : m B S) (pos : σ n=B) (p : Form) :
    Sat m S σ (request n p) ↔ Respond m S B p (fill σ n) := by
  let t := scope p none (raise (fun i => i%n))
  have test (x : V) : Sat m S (push x σ) t ↔ Sat m S (push x (fill σ n)) p := by
    have eq : (fun i => push x σ (raise (fun j => j%n) i)) = push x (fill σ n) := by
      funext i; cases i <;> rfl
    unfold t
    rw [scope_code tr _ _ _ _ (show localTo m S (push x σ) none from True.intro),eq]
    rfl
  change ((∃ x, m x S ∧ Sat m S (push x σ) t) →
    ∃ x, m x S ∧ m x (σ n) ∧ Sat m S (push x σ) t) ↔ _
  rw [pos]
  constructor
  · rintro h ⟨x,xs,xp⟩
    obtain ⟨y,_,yb,yp⟩ := h ⟨x,xs,(test x).mpr xp⟩
    exact ⟨y,yb,(test y).mp yp⟩
  · rintro h ⟨x,xs,xp⟩
    obtain ⟨y,yb,yp⟩ := h ⟨x,xs,(test x).mp xp⟩
    exact ⟨y,tr _ bS _ yb,yb,(test y).mpr yp⟩

/-- At position r, environment = r parameters, B, A, … -/
def batch : Nat → Nat → Form → Form
  | 0, _, q => q
  | k+1, r, q => .all (.imp (.mem 0 (r+2)) (batch k (r+1) q))

def uniform (p : Form) : Form :=
  let n := arity p+1
  .ex (batch n 0 (request n p))

theorem send_request (tr : Transitive m S) (bS : m B S)
    (pos : σ r=B) (param : σ (r+1)=A)
    (low : ∀ i, i<r → m (σ i) A) (size : k+r=n)
    (positive : 0<n) (bound : WitnessBound m S A B p) :
    Sat m S σ (batch k r (request n p)) := by
  induction k generalizing σ r with
  | zero =>
    have eq : n=r := by omega
    change Sat m S σ (request n p)
    rw [eq,request_code tr bS pos]
    exact bound _ (fun j => low _ (Nat.mod_lt j (by omega)))
  | succ k ih =>
    intro x _ xa
    change m x (σ (r+1)) at xa
    rw [param] at xa
    refine ih (σ:=push x σ) (r:=r+1) pos param ?_ (by omega)
    intro i hi
    cases i with
    | zero => exact xa
    | succ j => exact low j (by omega)

theorem receive_request (tr : Transitive m S) (aS : m A S) (bS : m B S)
    (pos : σ r=B) (param : σ (r+1)=A)
    (τ : Nat → V) (valid : ∀ i, m (τ i) A)
    (slots : ∀ i, i<r → σ i=τ (i+k)) (size : k+r=n)
    (le : arity p ≤ n) (h : Sat m S σ (batch k r (request n p))) :
    Respond m S B p τ := by
  induction k generalizing σ r with
  | zero =>
    have eq : n=r := by omega
    change Sat m S σ (request n p) at h
    rw [eq,request_code tr bS pos] at h
    exact fill_ok (n:=r) (by omega) slots h
  | succ k ih =>
    have needed : m (τ k) (σ (r+1)) := by rw [param]; exact valid k
    refine ih (σ:=push (τ k) σ) (r:=r+1) pos param ?_ (by omega)
      (h (τ k) (tr _ aS _ (valid k)) needed)
    intro i hi
    cases i with
    | zero => rw [Nat.zero_add]; rfl
    | succ i =>
      rw [show i+1+k=i+(k+1) by omega]
      exact slots i (by omega)

theorem uniform_code (tr : Transitive m S) (aS : m A S) (p : Form) :
    Sat m S (fun _ => A) (uniform p) ↔ ∃ B, m B S ∧ WitnessBound m S A B p := by
  constructor
  · rintro ⟨B,bS,h⟩
    exact ⟨B,bS,fun τ valid => receive_request tr aS bS
      (σ:=push B (fun _ => A)) (r:=0) rfl rfl τ valid
      (by intro i hi; omega) rfl (Nat.le_succ _) h⟩
  · rintro ⟨B,bS,h⟩
    exact ⟨B,bS,send_request tr bS (σ:=push B (fun _ => A)) (r:=0)
      rfl rfl (by intro i hi; omega) rfl (Nat.zero_lt_succ _) h⟩

#print axioms uniform_code

variable {D N : V}

theorem ambient_bound (E : Elementary m D N id) (below : SetImage.Sub m A D) (p : Form) :
    WitnessBound m N A D p := by
  intro σ valid h
  have allD (i : Nat) := below _ (valid i)
  obtain ⟨x,xd,xp⟩ := (E.2 (.ex p) σ allD).mpr h
  have inside (i : Nat) : m (push x σ i) D := by
    cases i with
    | zero => exact xd
    | succ k => exact allD k
  exact ⟨x,xd,(E.2 p _ inside).mp xp⟩

/-- N can use D itself as the bounding set. Transfer one formula
with A as its only parameter. This is stronger than repeating
elementarity after each *individual* parameter choice. -/
theorem uniform_bound (src : Transitive m D) (tgt : Transitive m N)
    (dN : m D N) (E : Elementary m D N id) (aD : m A D) (p : Form) :
    ∃ B, m B D ∧ WitnessBound m D A B p := by
  have n := (uniform_code tgt (E.1 _ aD) p).mpr
    ⟨D,dN,ambient_bound E (src _ aD) p⟩
  have moved := (E.2 (uniform p) (fun _ => A) (fun _ => aD)).mpr n
  exact (uniform_code src aD p).mp moved

universe v
variable {Index : Type v} {d : V → V → V} {L : Index → V}

theorem Layers.collection (W : Layers m d D L) (tgt : Transitive m N)
    (dN : m D N) (E : Elementary m D N id) :
    OneBound m D L := by
  intro i p
  obtain ⟨B,bD,hb⟩ := uniform_bound W.trans tgt dN E (W.layer i) p
  obtain ⟨j,bj,_⟩ := W.joint _ _ bD bD
  exact ⟨j,hb.weaken (W.transL _ _ bj)⟩

#print axioms ambient_bound
#print axioms uniform_bound
#print axioms Layers.collection

end LaverCopy.Traces
