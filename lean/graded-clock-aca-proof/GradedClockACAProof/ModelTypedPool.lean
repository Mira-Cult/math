import GradedClockACAProof.ModelPort
import GradedClockArithmetic.ClosedOpening.ModelPool
import GradedClockArithmetic.ClosedOpening.ModelCertificateJoin

/-! The actual finite pool invariant in an arbitrary arithmetic model.
The list length is external, but every captured numerical box may be
nonstandard. The inside mask changes only bracket interpretations. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelTypedPool
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open ModelValue ModelGuard ModelPort
open scoped Aperture.PRA.Packed

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
variable {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}

def readForm (base : Bool) : Form → Form
  | .fold a => if base then .closed a else .fold a
  | a => a

def Sem (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat) (base : Bool)
    (U : Nat → Nat) (r : M) (a : Form) (x : M) : Prop :=
  Value B T n d U (readForm base a) x r

def EntrySem (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat)
    (base : Bool) (U : Nat → Nat) (r : M) : Entry → M → Prop
  | .dead,_ => True
  | .port,x => Value B T n d U .out x r ∧ Value B T n d U Form.request x r
  | .val a,x => Sem B T n d base U r a x

def PoolSem (B : Nat → M → Prop) (T : M → M → Prop) (n d : Nat)
    (base : Bool) (U : Nat → Nat) (r : M) : List Entry → List M → Prop
  | [],[] => True
  | e::es,x::xs => EntrySem B T n d base U r e x ∧ PoolSem B T n d base U r es xs
  | _,_ => False

theorem plainRead (base : Bool) (a : Form) (plain : a.plain) : readForm base a = a := by
  cases a <;> simp_all [readForm,Form.plain]

theorem plainSupported (d : Nat) (a : Form) (plain : a.plain) : Supported d a := by
  induction a with
  | out | slot _ => trivial
  | arr a b ih jh =>
    simp only [Form.plain,Bool.and_eq_true] at plain
    exact ⟨ih plain.1,jh plain.2⟩
  | closed | fold => contradiction

theorem readSupported (d : Nat) (base : Bool) (a : Form) (ok : Supported d a) :
    Supported d (readForm base a) := by
  cases a with
  | fold a =>
    cases base with
    | false => exact ok
    | true => exact ⟨ok.2.1,plainSupported d a ok.1⟩
  | _ => exact ok

omit [Aperture.PRA.Model M] in
theorem lengthEq {base : Bool} {U : Nat → Nat} {r : M} {es : List Entry} {xs : List M}
    (h : PoolSem B T n d base U r es xs) : es.length=xs.length := by
  induction es generalizing xs with
  | nil => cases xs <;> simp_all [PoolSem]
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih h.2)

omit [Aperture.PRA.Model M] in
theorem atEntry {base : Bool} {U : Nat → Nat} {r : M} {es : List Entry} {xs : List M}
    {e : Entry} {j : Nat} (h : PoolSem B T n d base U r es xs) (he : es[j]?=some e) :
    ∃ x,xs[j]?=some x ∧ EntrySem B T n d base U r e x := by
  induction es generalizing xs j with
  | nil => simp at he
  | cons f es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at he
        subst e
        exact ⟨x,rfl,h.1⟩
      | succ j =>
        obtain ⟨y,hy,hs⟩ := ih h.2 he
        exact ⟨y,hy,hs⟩

omit [Aperture.PRA.Model M] in
theorem offered {base : Bool} {U : Nat → Nat} {r : M} {e : Entry} {a : Form} {x : M}
    (h : EntrySem B T n d base U r e x) (ask : e.offers a) :
    Sem B T n d base U r a x := by
  cases e with
  | dead => contradiction
  | port =>
    simp only [Entry.offers,decide_eq_true_eq] at ask
    rcases ask with rfl|rfl
    · exact h.1
    · exact h.2
  | val b =>
    simp only [Entry.offers,decide_eq_true_eq] at ask
    subst a
    exact h

def extendNames (Y : Nat) (U : Nat → Nat) : Nat → Nat := fun i=>Nat.casesOn i Y U

theorem shiftAge (x : M) : linkAt Z Z (shift O) x = S (S x) := by
  rw [Physical.shiftLink,condZ,show (O:M)=S Z from rfl,addComm x (S Z),addSucc,addZero]

theorem raiseMatch (a : Form) (ok : Supported d a) (U : Nat → Nat) (Y : Nat) (r : M) :
    Match B d (shift O) Z r (S r) U (extendNames Y U) a a.raise := by
  induction a with
  | out => exact .out (shiftAge _)
  | slot i =>
    exact .slot _ _ (shiftAge _) (fun _=>Iff.rfl)
  | arr a b ih jh => exact .arr (ih ok.1) (jh ok.2)
  | closed a => exact .closed _ (shiftAge _) ok.1 ok.2
  | fold a => exact .fold _ (shiftAge _) ok

theorem readRaise (base : Bool) (a : Form) :
    (readForm base a).raise = readForm base a.raise := by
  cases a <;> cases base <;> rfl

theorem raiseEntry (C : Physical.BoardClosed n d T) (base : Bool) (U : Nat → Nat) (Y : Nat)
    (r x : M) (e : Entry) (support : ∀ a,e=.val a→Supported d a)
    (h : EntrySem B T n d base U r e x) :
    EntrySem B T n d base (extendNames Y U) (S r) e.raise (Physical.shiftedSlot d x) := by
  cases e with
  | dead => trivial
  | port =>
    exact ⟨guardValue C .out .out U _ (shift O) Z r (S r) (lit d) x (raiseMatch .out trivial U Y r) h.1,
      guardValue C Form.request Form.request U _ (shift O) Z r (S r) (lit d) x
        (raiseMatch Form.request ⟨⟨numeralSupported d,trivial⟩,trivial⟩ U Y r) h.2⟩
  | val a =>
    change Value B T n d (extendNames Y U) (readForm base a.raise) (Physical.shiftedSlot d x) (S r)
    rw [←readRaise]
    exact guardValue C _ _ U _ (shift O) Z r (S r) (lit d) x
      (raiseMatch _ (readSupported d base a (support a rfl)) U Y r) h

theorem raisePool (C : Physical.BoardClosed n d T) (base : Bool) (U : Nat → Nat) (Y : Nat)
    (r : M) (es : List Entry) (xs : List M)
    (support : ∀ a,.val a ∈ es → Supported d a)
    (h : PoolSem B T n d base U r es xs) :
    PoolSem B T n d base (extendNames Y U) (S r) (es.map Entry.raise) (xs.map (Physical.shiftedSlot d)) := by
  induction es generalizing xs with
  | nil => cases xs <;> simp_all [PoolSem]
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      exact ⟨raiseEntry C base U Y r x e (fun a eq=>support a (by simp [eq])) h.1,
        ih _ (fun a h=>support a (.tail _ h)) h.2⟩

omit [Aperture.PRA.Model M] in
theorem freezeCertified (U : Nat → Nat) (r : M) (es : List Entry) (xs : List M)
    (h : PoolSem B T n d false U r es xs) :
    FoldModel.PoolCertified n d r (es.map Entry.freeze) (Physical.packModel xs) := by
  induction es generalizing xs with
  | nil => cases xs <;> simp_all [PoolSem,FoldModel.PoolCertified,Physical.packModel]
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have tail := ih _ h.2
      cases e with
      | dead | port => exact ⟨x,Physical.packModel xs,rfl,tail⟩
      | val a =>
        cases a with
        | fold a =>
          exact ⟨x,Physical.packModel xs,rfl,h.1,tail⟩
        | _ => exact ⟨x,Physical.packModel xs,rfl,tail⟩

/- The actual captured word of a certified closure is reconstructed
as a finite list of arbitrary model boxes, and the strictly older
certificates give the inside interpretations at the old age. -/
omit [Aperture.PRA.Model M] in
theorem capturedInside (U : Nat → Nat) (r prior values : M) (es : List Entry)
    (support : ∀ a,.val (.fold a) ∈ es → Fold.bodyOK d a)
    (old : ∀ t,t ≤ₚ prior→∀ a,Fold.bodyOK d a→∀ x r,
      FoldModel.certified n d (FoldModel.row a r x) t → Value B T n d U (.closed a) x r)
    (h : FoldModel.captures n d r prior es values) :
    ∃ xs, values=Physical.packModel xs ∧ PoolSem B T n d true U r es xs ∧
      es.map Entry.raise=es := by
  induction es generalizing values with
  | nil => exact ⟨[],h,trivial,rfl⟩
  | cons e es ih =>
    have sup : ∀ a,.val (.fold a) ∈ es→Fold.bodyOK d a := fun a h=>support a (.tail _ h)
    cases e with
    | dead =>
      obtain ⟨x,v,rfl,tail⟩:=h
      obtain ⟨xs,rfl,sem,stable⟩:=ih _ sup tail
      exact ⟨x::xs,rfl,⟨trivial,sem⟩,by simp [Entry.raise,stable]⟩
    | port => contradiction
    | val a =>
      cases a with
      | fold a =>
        obtain ⟨x,v,rfl,⟨t,le,cert⟩,tail⟩:=h
        obtain ⟨xs,rfl,sem,stable⟩:=ih _ sup tail
        exact ⟨x::xs,rfl,⟨old t le a (support _ (.head _)) x r cert,sem⟩,
          by simp [Entry.raise,Form.raise,stable]⟩
      | _ => contradiction

#print axioms raisePool
#print axioms freezeCertified
#print axioms capturedInside
end Aperture.Graded.Port.Numerical.ModelTypedPool
