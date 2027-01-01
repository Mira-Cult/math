import GradedClocks.Realization.ParametricPorts
import GradedClocks.Realization.ModeRuntime

/-! Code witnesses range over all physical pools, term substitutions
and index maps. Future pools move every demanded value one binder deeper;
this makes a positive map available at every actual lower operand. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (ModeRuntime modeErase Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot
  stable allWrap)
open Aperture.Graded.ParametricRealize.Mode (Builds variableOK lamOK feedOK genOK replayOK openOK)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {ι : Type} {g d i R j k c z : Nat} {b : ModeRuntime ι g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand ι g} {G H L : Store ι g} {S T U : View ι g k}
open Aperture.Pure (extend)
open Aperture.Tier.Factor (P run beta)
variable {f x y : P} {Γ Δ : List (Demand ι g)} {ρ : Pure.Env}
  {l : List (Box ι (Stencil g))} {r : Nat → Nat} {o : Nat}

def Matches (Γ : List (Demand ι g)) (ρ : Pure.Env) (l : List (Box ι (Stencil g))) (r : Nat → Nat) :=
  ∀ {i : Nat} {A : Demand ι g}, Γ[i]? = some A → ∃ y, l[r i]? = some y ∧ A (ρ i) y

def Code (b : ModeRuntime ι g d) (Γ : List (Demand ι g)) (p : P) (A : Demand ι g) :=
  ∀ ok : p.color ≤ g, ∀ {ρ l r}, Matches Γ ρ l r → ∀ out,
    Builds b l (modeErase r out p ok) (A (run ρ p))

def Moves (d : Nat) (Γ Δ : List (Demand ι g)) :=
  ∀ {i : Nat} {A : Demand ι g}, Δ[i]? = some A →
    ∃ B, Γ[i]? = some B ∧ Maps (.shift 1) false d B A

theorem Moves.nil : Moves d ([] : List (Demand ι g)) [] := by
  intro i A h; simp at h

theorem Moves.cons (h : Moves d Γ Δ) (m : Maps (.shift 1) false d A B) :
    Moves d (A::Γ) (B::Δ) := by
  intro i C e
  cases i with
  | zero =>
    have eq : B = C := Option.some.inj e
    exact ⟨A,rfl,eq ▸ m⟩
  | succ i => exact h (i := i) e

theorem Matches.next (h : Matches Γ ρ l r) (e : Moves d Γ Δ) :
    Matches Δ ρ (ParametricRealize.raised d l) r := by
  intro i A ei
  obtain ⟨B,eb,mb⟩ := e ei
  obtain ⟨v,ev,vb⟩ := h eb
  exact ⟨_,by simp [ParametricRealize.raised,ev],mb _ _ vb⟩

theorem Matches.cons (h : Matches Γ ρ l r) {u v} (g : A u v) :
    Matches (A::Γ) (extend u ρ) (v::l) (Pure.liftRen r) := by
  intro i B e
  cases i with
  | zero =>
    have eq : A = B := Option.some.inj e
    exact ⟨v,rfl,eq ▸ g⟩
  | succ i => exact h (i := i) e

theorem cvar (e : Γ[i]? = some A) : Code b Γ (.var i) A := by
  intro ok ρ l r h out
  obtain ⟨v,ev,hv⟩ := h e
  exact variableOK ev hv

theorem Code.skip (h : Code b Γ f A) (B : Demand ι g) : Code b (B::Γ) (.skip f) A := by
  intro ok ρ l r m out
  have e : run ρ (.skip f) = run (ρ ∘ Nat.succ) f := by
    unfold run
    rw [Tier.Factor.label,Pure.shift,Pure.subRen]
  rw [e]
  exact h ok (ρ := ρ ∘ Nat.succ) (r := r ∘ Nat.succ) (fun {i D} v => m (i := i+1) v) out

theorem clam (a : Ready A i) (c : Ready B j) (le : max i j + 1 ≤ d)
    (h : Code b (A::Γ) f B) : Code b Γ (.lam f) (Arr b.toRuntime A B) := by
  intro ok ρ l r hρ out
  apply lamOK a.wrap c.wrap le
  intro u v hv plan hm y k t post
  exact h ok (hρ.cons hv) (out+1) plan hm y k t (fun z hz => post _ (c.closed (beta _ _ _) hz))

theorem capp (a : Ready A i) (c : Ready B j) (le : max i j + 1 ≤ d)
    (h : Code b Γ f (Arr b.toRuntime A B)) (g : Code b Γ x A) : Code b Γ (.app f x) B :=
  fun ok {_ _ _} hρ out => feedOK a.wrap c.wrap le (h (Nat.max_le.mp ok).1 hρ out) (g (Nat.max_le.mp ok).2 hρ out)

theorem cgen {α : Type} {F : α → Demand ι g} {op : Nat}
    (a : ∀ Y, Ready (F Y) i) (le : i+1 ≤ d)
    (h : ∀ Y, ∃ Δ, Moves d Γ Δ ∧ Code b Δ f (F Y)) :
    Code b Γ (.gen op f) (All b.toRuntime F) := by
  intro ok ρ l r hρ out
  apply genOK (fun Y => (a Y).wrap) le
  intro Y
  obtain ⟨Δ,e,g⟩ := h Y
  exact g ok (hρ.next e) out

theorem creplay {α : Type} {F : α → Demand ι g} (a : ∀ Y, Ready (F Y) i)
    (le : i+1 ≤ d) (h : Code b Γ f (All b.toRuntime F)) (Y : α)
    (e : Maps (gap 1) true d (F Y) B) :
    Code b Γ (.replay f) B :=
  fun ok {_ _ _} hρ out => replayOK (stable (allWrap (fun X => (a X).wrap)) le) (h ok hρ out) Y e

theorem carr (a : Ready A i) (c : Ready B j) (e : Ready C k) (w : Ready D o)
    (le : max (max i j) (max k o) + 2 ≤ d)
    (hf : Code b Γ f (Arr b.toRuntime C A)) (hg : Code b Γ y (Arr b.toRuntime B D)) :
    Code b Γ (Tier.Factor.arrMap f y) (Arr b.toRuntime (Arr b.toRuntime A B) (Arr b.toRuntime C D)) := by
  apply clam (a.arr c) (e.arr w) (by omega)
  apply clam e w (by omega)
  apply capp c w (by omega) (Code.skip (hg.skip _) _)
  apply capp a c (by omega) (cvar rfl)
  exact capp e a (by omega) (Code.skip (hf.skip _) _) (cvar rfl)

theorem skip3 (h : Code b Γ f A) : Code b (B::C::D::Γ) (Tier.Factor.lift3 f) A :=
  Code.skip (Code.skip (Code.skip h _) _) _

theorem cseal {α : Type} {F : α → Demand ι g} {w : Cut}
    (a : ∀ Y, Ready (F Y) i) (le : i+1 ≤ d) (h : Code b Γ f (All b.toRuntime F))
    (Y : α) (r : Cast b.toRuntime 0 w j j (F Y) B) (ok : j ≤ d) :
    Code b Γ (.seal f w) B := by
  intro v ρ l t m out
  apply openOK (stable (allWrap (fun X => (a X).wrap)) le)
    (h (Nat.max_le.mp v).1 m out) Y
  exact (r.moves ok ok (Nat.max_le.mp v).2).1

theorem cid (a : Ready A i) (le : i+1 ≤ d) : Code b Γ (Tier.Factor.ident 0) (Arr b.toRuntime A A) :=
  clam a a (by omega) (cvar rfl)

theorem callMap {α : Type} {U V W : α → Demand ι g} {op : Nat}
    (a : ∀ Y, Ready (U Y) i) (c : ∀ Y, Ready (V Y) i)
    (e : ∀ Y, Ready (W Y) i) (le : i + 2 ≤ d)
    (mo : Moves d Γ Δ)
    (link : ∀ Y, Duo (gap 1) i (U Y) (W Y))
    (fwd : ∀ Y, Code b Δ f (Arr b.toRuntime (U Y) (V Y))) :
    Code b Γ (Tier.Factor.allMap op f) (Arr b.toRuntime (All b.toRuntime U) (All b.toRuntime V)) := by
  apply clam (readyAll a) (readyAll c) (by omega)
  apply cgen c (by omega)
  intro Y
  have eq : Duo (.shift 1) (i+1) (All b.toRuntime U) (All b.toRuntime W) := duoAll link
  refine ⟨All b.toRuntime W :: Δ,mo.cons (eq (by omega)).1,?_⟩
  exact capp (a Y) (c Y) (by omega) ((fwd Y).skip _)
    (creplay e (by omega) (cvar (i:=0) rfl) Y ((link Y) (by omega)).2)

abbrev Pool (ι : Type) (g : Nat) := Nat → List (Demand ι g)

def Tail (L : Pool ι g) : Pool ι g := fun z => L (z+1)
def Flow (d : Nat) (L : Pool ι g) := ∀ z, Moves d (L z) (L (z+1))
def stack (L : Pool ι g) (A : Nat → Demand ι g) : Pool ι g :=
  fun z => A z :: L z

variable {σ τ : Pool ι g}

theorem Flow.tail (h : Flow d σ) : Flow d (Tail σ) := fun z => h (z+1)

theorem Flow.stack (h : Flow d σ) (F : Nat → Demand ι g)
    (e : ∀ z, Maps (.shift 1) false d (F z) (F (z+1))) :
    Flow d (ParametricLive.stack σ F) := fun z => Moves.cons (h z) (e z)

theorem replayMap {S T : View ι g (k+1)} (p : Natural S i) (q : Natural T i)
    (le : i+2 ≤ d) (h : Code b Γ f (mapD b.toRuntime (k+1) (later S 1) (later T 1))) (Y : ObjAt ι g k) :
    Code b Γ (.replay f) (Arr b.toRuntime (S 0 Y) (T 0 Y)) := by
  have a := fun X : ObjAt ι g k => Ready.arr (b:=b.toRuntime) (p.good 1 X) (q.good 1 X)
  apply creplay a (by omega) h Y
  have e : Duo (gap 1) (max i i+1) (Arr b.toRuntime (S 0 Y) (T 0 Y)) (Arr b.toRuntime (S 1 Y) (T 1 Y)) :=
    Duo.arr ((p.step 1).pair Y) ((q.step 1).pair Y)
  exact (e (by omega)).2

theorem cident (p : Natural S i) (le : i+2 ≤ d) (mo : Moves d Γ Δ) :
    Code b Γ (Tier.Factor.ident k) (mapD b.toRuntime k S S) := by
  cases k with
  | zero => exact cid (p.good 0 ()) (by omega)
  | succ k =>
    exact cgen (fun Y => (p.good 0 Y).arr (p.good 0 Y)) (by omega)
      fun Y => ⟨Δ,mo,cid (p.good 0 Y) (by omega)⟩

theorem ccomp (p : Natural S i) (q : Natural T i) (r : Natural U i)
    (le : i+2 ≤ d) (mo : Moves d Γ Δ)
    (hg : Code b Γ y (mapD b.toRuntime k T U)) (hf : Code b Γ x (mapD b.toRuntime k S T))
    (hg' : Code b Δ y (mapD b.toRuntime k (later T 1) (later U 1)))
    (hf' : Code b Δ x (mapD b.toRuntime k (later S 1) (later T 1))) :
    Code b Γ (Tier.Factor.comp k y x) (mapD b.toRuntime k S U) := by
  cases k with
  | zero =>
    have a := p.good 0 ()
    have c := q.good 0 ()
    have e := r.good 0 ()
    exact clam a e (by omega)
      (capp c e (by omega) (Code.skip hg _) (capp a c (by omega) (Code.skip hf _) (cvar rfl)))
  | succ k =>
    apply cgen (fun Y => (p.good 0 Y).arr (r.good 0 Y)) (by omega)
    intro Y
    have a := p.good 0 Y
    have c := q.good 0 Y
    have e := r.good 0 Y
    exact ⟨Δ,mo,clam a e (by omega)
      (capp c e (by omega) (replayMap q r le (hg'.skip _) Y)
        (capp a c (by omega) (replayMap p q le (hf'.skip _) Y) (cvar rfl)))⟩

open Aperture.Tier.Factor (ident point comp neutral lift3)

abbrev DuoP := Tier.Factor.Maps

def Sends (b : ModeRuntime ι g d) (σ : Pool ι g) (f : P) (S T : View ι g k) :=
  ∀ z, Code b (σ z) f (mapD b.toRuntime k (later S z) (later T z))

def Pair (b : ModeRuntime ι g d) (σ : Pool ι g) (p : DuoP) (S T : View ι g k) :=
  Sends b σ (p false) S T ∧ Sends b σ (p true) T S

def Now (b : ModeRuntime ι g d) (Γ : List (Demand ι g)) (p : DuoP) (A B : Demand ι g) :=
  Code b Γ (p false) (Arr b.toRuntime A B) ∧ Code b Γ (p true) (Arr b.toRuntime B A)

def after (σ : Pool ι g) (n : Nat) : Pool ι g := fun z => σ (n+z)

variable {p q : DuoP}

theorem Flow.after (m : Flow d σ) (n : Nat) : Flow d (ParametricLive.after σ n) :=
  fun z => m (n+z)

theorem Sends.after (h : Sends b σ f S T) (n : Nat) :
    Sends b (ParametricLive.after σ n) f (later S n) (later T n) := by
  intro z; rw [laterAdd,laterAdd]; exact h (n+z)

theorem Pair.after (h : Pair b σ p S T) (n : Nat) :
    Pair b (ParametricLive.after σ n) p (later S n) (later T n) :=
  ⟨h.1.after n,h.2.after n⟩

theorem Sends.now (h : Sends b σ f S T) :
    Code b (σ 0) f (mapD b.toRuntime k S T) := by simpa using h 0

theorem Pair.zero {S T : View ι g 0} (h : Pair b σ p S T) :
    Now b (σ 0) p (S 0 ()) (T 0 ()) := ⟨h.1.now,h.2.now⟩

theorem sid (h : Flow d σ) (ok : Natural S i) (le : i+2 ≤ d) :
    Sends b σ (ident k) S S :=
  fun z => cident (ok.later z) le (h z)

theorem same (h : Flow d σ) (ok : Natural S i) (le : i+2 ≤ d) :
    Pair b σ (fun _ => ident k) S S :=
  ⟨sid h ok le,sid h ok le⟩

theorem Sends.stack (h : Sends b σ f S T) (D : Nat → Demand ι g) :
    Sends b (ParametricLive.stack σ D) (.skip f) S T :=
  fun z => (h z).skip _

theorem scomp (a : Natural S i) (c : Natural T i) (e : Natural U i) (le : i+2 ≤ d)
    (mo : Flow d σ) (hg : Sends b σ y T U) (hf : Sends b σ x S T) :
    Sends b σ (comp k y x) S U :=
  fun z => ccomp (a.later z) (c.later z) (e.later z) le (mo z) (hg z) (hf z)
    ((hg.after z) 1) ((hf.after z) 1)

theorem pairedPoint (h : Flow d σ) (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d)
    (f : ∀ z Y, Now b (σ (depth k z)) p (S z Y) (T z Y)) :
    Pair b σ (fun t => point k (p t)) S T := by
  cases k with
  | zero =>
    constructor
    · intro z; simpa only [point,depth,mapD,later,Nat.add_zero] using (f z ()).1
    · intro z; simpa only [point,depth,mapD,later,Nat.add_zero] using (f z ()).2
  | succ k =>
    constructor
    · intro z
      apply cgen (fun Y => (a.good z Y).arr (c.good z Y)) (by omega)
      exact fun Y => ⟨_,h z,(f z Y).1⟩
    · intro z
      apply cgen (fun Y => (c.good z Y).arr (a.good z Y)) (by omega)
      exact fun Y => ⟨_,h z,(f z Y).2⟩

theorem mapStep (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d) (z : Nat) :
    Maps (.shift 1) false d (mapD b.toRuntime k (later S z) (later T z))
      (mapD b.toRuntime k (later S (z+1)) (later T (z+1))) := by
  rw [← laterAdd,← laterAdd]
  exact (mapDuo (b:=b.toRuntime) ((a.later z).step 1) ((c.later z).step 1) (s:=d) (by omega)).1

def lane (b : ModeRuntime ι g d) (S T : View ι g k) (z : Nat) :=
  mapD b.toRuntime k (later S z) (later T z)

def triple (σ : Pool ι g) (E : Nat → Demand ι g) (b : ModeRuntime ι g d)
    (S T : View ι g k) :=
  stack (stack (stack σ E) (lane b S T)) (lane b T S)

theorem tripleFlow (h : Flow d σ) (E : Nat → Demand ι g)
    (e : ∀ z, Maps (.shift 1) false d (E z) (E (z+1)))
    (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d) :
    Flow d (triple σ E b S T) :=
  ((h.stack E e).stack _ (mapStep a c le)).stack _ (mapStep c a le)

theorem tripleLift {E : Nat → Demand ι g} {j : Nat} {V W : View ι g j}
    (h : Sends b σ f V W) :
    Sends b (triple σ E b S T) (lift3 f) V W :=
  fun z => skip3 (h z)

end Aperture.Graded.ParametricLive
