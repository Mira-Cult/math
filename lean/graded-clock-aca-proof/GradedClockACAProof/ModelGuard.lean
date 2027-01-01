import GradedClockACAProof.ModelControl
import GradedClockArithmetic.ClosedOpening.ModelLink

/-! Guard transport at all types. It uses the actual decorated guard
cache, the inverse link and the paid call/open/transport instructions.
The induction is on the finite type, not on the model guard height. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelGuard
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Model
open ModelValue ModelControl
open scoped Aperture.PRA.Packed

variable {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]

def Supported (d : Nat) : Form → Prop
  | .out | .slot _ => True
  | .arr a b => Supported d a ∧ Supported d b
  | .closed a => a.fits 1 ∧ Supported d a
  | .fold a => Fold.bodyOK d a

theorem supportedCheck (d i z : Nat) (a : Form) (h : a.check i (max d 2) z) :
    Supported d a := by
  induction a generalizing i z with
  | out | slot _ => trivial
  | arr a b ih jh =>
    obtain ⟨fit,lev,height⟩ := Form.checked.mp h
    simp only [Form.fits,Bool.and_eq_true] at fit
    simp only [Form.level,Form.heightCode] at lev height
    exact ⟨ih i z (Form.checked.mpr ⟨fit.1,by omega,by omega⟩),
      jh i z (Form.checked.mpr ⟨fit.2,by omega,by omega⟩)⟩
  | closed a ih =>
    obtain ⟨fit,lev,height⟩ := Form.checked.mp h
    simp only [Form.level,Form.heightCode] at lev height
    exact ⟨fit,ih i 1 (Form.checked.mpr ⟨fit,by omega,by omega⟩)⟩
  | fold a =>
    obtain ⟨fit,_,ht⟩ := Form.checked.mp h
    simp only [Form.fits,Bool.and_eq_true] at fit
    rw [Form.heightCode] at ht
    exact ⟨fit.2,fit.1,by omega⟩

/-- Corresponding interface forms under the actual partial link. -/
inductive Match (B : Nat → M → Prop) (d : Nat) (m dir r s : M) (U V : Nat → Nat) :
    Form → Form → Prop where
  | out (h : linkAt dir Z m r = S s) : Match B d m dir r s U V .out .out
  | slot (i j : Nat) (h : linkAt dir Z m (lit i) = S (lit j))
      (same : ∀ v,B (U i) v ↔ B (V j) v) : Match B d m dir r s U V (.slot i) (.slot j)
  | arr {a b a' b' : Form} :
      Match B d m dir r s U V a a' → Match B d m dir r s U V b b' →
        Match B d m dir r s U V (.arr a b) (.arr a' b')
  | closed (a : Form) (h : linkAt dir Z m r = S s)
      (fit : a.fits 1) (ok : Supported d a) : Match B d m dir r s U V (.closed a) (.closed a)
  | fold (a : Form) (h : linkAt dir Z m r = S s)
      (ok : Fold.bodyOK d a) : Match B d m dir r s U V (.fold a) (.fold a)

theorem Match.reverse {B : Nat → M → Prop} {d : Nat} {m dir r s : M} {U V : Nat → Nat}
    {a b : Form} (h : Match B d m dir r s U V a b) : Match B d m (flip dir) s r V U b a := by
  induction h with
  | out h => exact .out (Physical.linkInverse _ _ _ _ _ h)
  | slot i j h e => exact .slot _ _ (Physical.linkInverse _ _ _ _ _ h) (fun x=>(e x).symm)
  | arr _ _ ih jh => exact .arr ih jh
  | closed a h fit ok => exact .closed _ (Physical.linkInverse _ _ _ _ _ h) fit ok
  | fold a h ok => exact .fold _ (Physical.linkInverse _ _ _ _ _ h) ok

theorem liftedMatch {B : Nat → M → Prop} {d : Nat} {m dir r s : M}
    (Y : Nat) (a : Form) (fit : a.fits 1) (ok : Supported d a)
    (e : linkAt dir Z m r = S s) :
    Match B d (liftAt Z m) dir (S r) (S s) (fun _=>Y) (fun _=>Y) a a := by
  have map : linkAt dir Z (liftAt Z m) (S r) = S (S s) := by
    rw [Physical.liftAge,e,condS]
  induction a with
  | out => exact .out map
  | slot i =>
    have hi : i < 1 := by simpa [Form.fits] using fit
    have : i = 0 := by omega
    subst i
    exact .slot 0 0 (Physical.liftZero _ _) (fun _=>Iff.rfl)
  | arr a b ih jh =>
    simp only [Form.fits,Bool.and_eq_true] at fit
    exact .arr (ih fit.1 ok.1) (jh fit.2 ok.2)
  | closed a => exact .closed _ map ok.1 ok.2
  | fold a => exact .fold _ map ok

theorem seesGuard {P Q : M → Prop} (m dir x r s h : M)
    (map : linkAt dir Z m r = S s) (same : ∀ v,P v → Q v)
    (p : Sees P r x) : Sees Q s (guardBox h m dir x) := by
  intro v hv
  obtain ⟨i,cache,e⟩ := Physical.guardSeesRead h m dir x s v hv
  have z := Physical.linkInverse _ _ _ _ _ e
  rw [Physical.linkInverse _ _ _ _ _ map] at z
  have eq := Equations.inj _ _ z
  subst i
  exact same v (p v cache)

theorem openingCode : (lit (Graded.Code.instr .opening) : M) = pairN (lit 4) Z := by
  change lit (Graded.Code.instr .opening) = pairN (lit 4) (lit 0)
  rw [←litPair]
  rfl

/-- Actual typed guard transport, including arbitrary model heights.
A successful call uses the inverse argument guard and the forward
result guard. Opening a closed ordinary body lifts the link at its
fresh zero slot. The bracket case constructs a literal checked proof
table, rather than demanding that its payload be universally tested. -/
private theorem guardValueAux {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}
    (C : Physical.BoardClosed n d T) (j : Nat) (a b : Form) (size : a.heightCode+b.heightCode=j) (U V : Nat → Nat) (m dir r s h f : M)
    (rel : Match B d m dir r s U V a b) (p : Value B T n d U a f r) :
    Value B T n d V b (guardBox h m dir f) s := by
  induction j using Nat.strongRecOn generalizing a b U V m dir r s h f with
  | ind j ih =>
   cases rel with
   | out map => exact seesGuard m dir f r s h map (fun _ e=>e) p
   | slot i j map same =>
     exact seesGuard m dir f (lit i) (lit j) h map (fun v=> (same v).mp) p
   | arr ra rb =>
     intro x hx k hk
     change T x (put 3 (guardBox h m dir f) k)
     rcases casesZS h with e|⟨h',e⟩
     · rw [e]
       exact guardCallZero C _ _ _ _ _
     · rw [e]
       apply guardCallSucc C
       have arg := ih _ (by rw [←size]; simp [Form.heightCode]; omega) _ _ rfl V U m (flip dir) s r h' x ra.reverse hx
       have op := p _ arg
       apply op
       intro y hy
       apply transportT C
       exact hk _ (ih _ (by rw [←size]; simp [Form.heightCode]; omega) _ _ rfl U V m dir r s h' y rb hy)
   | closed a map fit ok =>
     intro Y k hk
     rw [openingCode]
     change T (guardBox h m dir f) (put 4 Z k)
     rcases casesZS h with e|⟨h',e⟩
     · rw [e]
       exact guardOpenZero C _ _ _ _
     · rw [e]
       apply guardOpenSucc C
       have op := p Y
       change T f (consN (pairN (lit 4) Z) (put 6 (pairN h' (pairN (liftAt Z m) dir)) k))
       rw [←openingCode]
       apply op
       intro y hy
       apply transportT C
       exact hk _ (ih _ (by rw [←size]; simp [Form.heightCode]; omega) a a rfl (fun _=>Y) (fun _=>Y) (liftAt Z m) dir (S r) (S s) h' y
         (liftedMatch Y a fit ok map) hy)
   | fold a map ok =>
     obtain ⟨t,cert⟩ := p
     change FoldModel.certified n d (FoldModel.row a r f) t at cert
     obtain ⟨prior,e,_⟩:=FoldModel.certificateRead _ _ _ _ cert
     subst t
     refine ⟨_,FoldModel.guardCertificate n d s r h m dir f prior a ok map cert⟩
theorem guardValue {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}
    (C : Physical.BoardClosed n d T) (a b : Form) (U V : Nat → Nat) (m dir r s h f : M)
    (rel : Match B d m dir r s U V a b) (p : Value B T n d U a f r) :
    Value B T n d V b (guardBox h m dir f) s :=
  guardValueAux C _ a b rfl U V m dir r s h f rel p

theorem identityMatch {B : Nat → M → Prop} {d : Nat}
    (a : Form) (ok : Supported d a) (U : Nat → Nat) (r dir : M) :
    Match B d (shift Z) dir r r U U a a := by
  induction a with
  | out => exact .out (shiftId _ _ _)
  | slot i => exact .slot _ _ (shiftId _ _ _) (fun _=>Iff.rfl)
  | arr a b ih jh => exact .arr (ih ok.1) (jh ok.2)
  | closed a ih => exact .closed _ (shiftId _ _ _) ok.1 ok.2
  | fold a => exact .fold _ (shiftId _ _ _) ok

theorem protectValue {B : Nat → M → Prop} {T : M → M → Prop} {n d : Nat}
    (C : Physical.BoardClosed n d T) (a : Form) (ok : Supported d a) (U : Nat → Nat) (r f : M)
    (p : Value B T n d U a f r) : Value B T n d U a (protect (lit d) f) r := by
  rw [protectEq]
  exact guardValue C a a U U (shift Z) Z r r (lit d) f (identityMatch a ok U r Z) p

#print axioms guardValue
#print axioms protectValue
end Aperture.Graded.Port.Numerical.ModelGuard
