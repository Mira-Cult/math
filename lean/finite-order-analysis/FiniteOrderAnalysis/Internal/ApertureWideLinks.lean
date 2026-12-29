import FiniteOrderAnalysis.Internal.ApertureHeightLookupSound

/-! Dynamic link operations. Neither link depth nor link representation is
restricted to standard terms.  Lookup is a witnessed arithmetic operation;
the direction needed for guards is inversion of each successful lookup. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {B : Base} {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
open scoped Classical

def getProgram (r : Bool) (c : Nat) : PR 1 :=
  Graded.Code.getCode (Code.constant (Code.bit r)) (Code.constant c)
    (Code.left (.proj 0)) (Code.right (.proj 0))

theorem getProgramRun (r : Bool) (c : Nat) (m i : Q B) :
    one (getProgram r c) (encode m i) =
      getCode (bit B r) (numeral B c) m i := by
  rw [getProgram,ap_getCode,ap_const,ap_const,ap_left,ap_right,evProj1,first_pair,second_pair]
  rfl

theorem seenGet (r : Bool) (c : Nat) (m : Term a f) (i : Term a g) :
    Term a (fun y => getCode (bit B r) (numeral B c) (f y) (g y)) := by
  have z := Term.one (getProgram r c) (m.encode i)
  simpa only [getProgramRun] using z

theorem gap_step (z : Q B) : gapCode (S z) = bump 0 (gapCode z) := by
  change loop (Graded.Code.liftCode (Code.constant 0) (.proj 0)) (S z)
    (key B (.shift 1)) = _
  rw [loop_s,ap_liftCode,ap_const,evProj1]; rfl

end
end Aperture.Names.Mixed.Numerics.Width.Machine

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram Bridge Formula
open Numerics hiding model val val_raw val_s val_zero val_eq
open Numerics.Colours (val model val_eq val_raw val_zero val_s)
open Numerics.Machine (ifZero ifLt sum diff ap_const)
open Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat}
open scoped Classical

def Move (M : Henkin (vmax+4)) (r : Bool) (c : Height.Hue vmax) (m i j : NumTm) :=
  getCode (bit (model M) r) (Numerics.numeral (model M) c.val) (val M m) (val M i) = S (val M j)

def shiftNum (M : Henkin (vmax+4)) (n : NumTm) :=
  raw (encode 0 (encode (val M n) 0))

def liftNum (M : Henkin (vmax+4)) (p : Option Nat) (m : NumTm) :=
  raw (bump (Numerics.numeral (model M) (Code.opt p)) (val M m))

def gapNum (M : Henkin (vmax+4)) (z : NumTm) := raw (gapCode (val M z))

def pinNum (M : Henkin (vmax+4)) (c : Height.Hue vmax) (z : NumTm) :=
  raw (pin (Numerics.numeral (model M) c.val) (val M z))

variable {M : Henkin (vmax+4)} {r : Bool} {c : Height.Hue vmax}
  {m n i j : NumTm} {p : Option Nat}

theorem visibleMove (M : Henkin (vmax+4)) (r : Bool) (c : Height.Hue vmax)
    {Y : Type} {a : Y → Assign.Map} {m i j : Y → NumTm} (_h : Rich a)
    (w : Atom a .nat m) (u : Atom a .nat i) (v : Atom a .nat j) :
    Form M a (fun y => Move M r c (m y) (i y) (j y)) :=
  same (Numerics.Width.Machine.seenGet r c.val (Term.atom (B := model M) w) (Term.atom u))
    (Term.atom v).next

theorem moveShift (h : Move M r c (shiftNum M n) i j) :
    if r then Equal M i (.add j n) else Equal M j (.add i n) := by
  rw [Move,shiftNum,val_raw] at h
  simp only [getCode,first_pair,second_pair,ifLt,ifZero,no_lt_zero,ite_false,sum,
    diff,zero_add,num_zero] at h
  cases r
  · rw [bit_false,ite_eq_left rfl,S_inj] at h
    exact val_eq.mp (h.symm.trans (lit_add (model M) i n).symm)
  · rw [bit_true,ite_eq_right (S_ne_zero _)] at h
    by_cases e : val M i < val M n
    · erw [ite_eq_left e] at h; exact (S_ne_zero _ h.symm).elim
    · erw [ite_eq_right e,S_inj] at h
      apply val_eq.mp
      change val M i = lit (model M) (.add j n)
      rw [lit_add]
      exact (sub_rec (le_not_lt.mp e)).trans (congrArg (fun t => t + val M n) h)

theorem moveLift (h : Move M r c (liftNum M p m) i j) :
    ((p = none ∨ p = some c.val) ∧ Equal M i .zero ∧ Equal M j .zero) ∨
    ∃ x y, Equal M i (.succ x) ∧ Equal M j (.succ y) ∧ Move M r c m x y := by
  rw [Move,liftNum,val_raw] at h
  rcases split (val M i) with e|⟨x,e⟩
  · rw [e] at h
    obtain ⟨b,v⟩ := bump_stay (c := c) p _ h
    exact Or.inl ⟨b,val_eq.mp e,val_eq.mp v⟩
  · rw [e,bump_step] at h
    obtain ⟨y,ey,u⟩ := from_more h
    refine Or.inr ⟨raw x,raw y,val_eq.mp ?_,val_eq.mp ?_,?_⟩
    · rw [val_s,val_raw,e]
    · rw [val_s,val_raw,ey]
    · rw [Move,val_raw,val_raw]; exact u

theorem gapZero (M : Henkin (vmax+4)) :
    val M (gapNum M .zero) = val M (shiftNum M (.succ .zero)) := by
  rw [gapNum,shiftNum,val_raw,val_raw,val_s,val_zero]
  exact (gap_exact (model M) 0).trans (shift (model M) 1)

theorem gapSucc (M : Henkin (vmax+4)) (z : NumTm) :
    val M (gapNum M z.succ) = val M (liftNum M none (gapNum M z)) := by
  rw [gapNum,liftNum,gapNum,val_raw,val_raw,val_raw,val_s]
  exact Numerics.Width.Machine.gap_step _

theorem pinZero (M : Henkin (vmax+4)) (z : NumTm) :
    val M (pinNum M 0 z) = val M (shiftNum M z) := by
  rw [pinNum,shiftNum,val_raw,val_raw,pin,ifZero,
    ite_eq_left (show Numerics.numeral (model M) (0 : Height.Hue vmax).val = 0 from rfl)]
  rfl

theorem pinSucc (M : Henkin (vmax+4)) (j : Fin (vmax+1)) (z : NumTm) :
    val M (pinNum M j.succ z.succ) =
      val M (liftNum M (some j.val) (shiftNum M z)) := by
  have nz : Numerics.numeral (model M) j.succ.val ≠ 0 := S_ne_zero _
  rw [pinNum,liftNum,shiftNum,val_raw,val_raw,val_raw,pin,ifZero,ite_eq_right nz,val_s,pred_next]
  rfl

end
end Aperture.Names.Mixed.Telescopic
