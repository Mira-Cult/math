import GradedClocks.Internal.ApertureTierLive
import GradedClocks.Internal.ApertureTierScan
import GradedClocks.Realization.ParametricInterp

/-! The lexical environment tracks the root and every age component.
A positive argument delays interpretation under a fresh lower binder;
shifts and renamings commute with this interpretation. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}

def pack (k : Nat) (f : Store g d → Demand g d) (G : Store g d) : View g d k :=
  match k with
  | 0 => fun z _ => f (rise G z)
  | l+1 => fun z Y => f (plus (rise G z) l Y)

def interp (b : Body g d) : Ty → Store g d → Demand g d := ParametricLive.interp (ParametricRealize.rawModeRuntime b).toRuntime

abbrev arg (b : Body g d) (k : Nat) (u : Ty) (G : Store g d) :=
  pack k (interp b u) G

theorem packShift (k : Nat) (f : Store g d → Demand g d) (G : Store g d) (z : Nat) :
    pack k f (rise G z) = later (pack k f G) z := by
  first | (apply ParametricLive.packShift (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.packShift <;> assumption)

theorem packGood {f : Store g d → Demand g d} (k : Nat)
    (ok : ∀ {G}, Valid R G → Ready (f G) i) (h : Valid R G) :
    Holds (pack k f G) i := by
  first | (apply ParametricLive.packGood (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.packGood <;> assumption)

theorem packRel {f : Store g d → Demand g d} (k : Nat)
    (ok : ∀ {m G H}, Via m R G H → Duo m i (f G) (f H)) (h : Via m R G H) :
    Rel m i (pack k f G) (pack k f H) := by
  first | (apply ParametricLive.packRel (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.packRel <;> assumption)

theorem interpReady (u : Ty) (h : Valid R G) : Ready (interp b u G) (ht u+R) := by
  first | (apply ParametricLive.interpReady (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.interpReady <;> assumption)

theorem interpDuo (u : Ty) (h : Via m R G H) :
    Duo m (ht u+R) (interp b u G) (interp b u H) := by
  first | (apply ParametricLive.interpDuo (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.interpDuo <;> assumption)

theorem natural (k : Nat) (u : Ty) (h : Valid R G) :
    Natural (arg b k u G) (ht u+R) := by
  first | (apply ParametricLive.natural (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.natural <;> assumption)

abbrev Along (r : Rename) (G H : Store g d) : Prop := ParametricLive.Along r G H

namespace Along
abbrev mk {g d : Nat} := @ParametricLive.Along.mk (Body g d) g
abbrev root {g d : Nat} {r : Rename} {G H : Store g d} (s : Along r G H) := ParametricLive.Along.root s
abbrev atV {g d : Nat} {r : Rename} {G H : Store g d} (s : Along r G H) := ParametricLive.Along.atV s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Along.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Along.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Along.casesOn (Body g d) g
end Along

variable {r : Rename}

theorem Along.rise (p : Along r G H) (z : Nat) :
    Along r (Live.rise G z) (Live.rise H z) := by
  first | (apply ParametricLive.Along.rise (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Along.rise <;> assumption)

theorem Along.bind (p : Along r G H) (k : Nat) (S : View g d k) :
    Along (lift r k) (Live.bind G k S) (Live.bind H k S) := by
  first | (apply ParametricLive.Along.bind (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Along.bind <;> assumption)

theorem Along.plus (p : Along r G H) (k : Nat) (X : ObjAt g d k) :
    Along (lift r k) (Live.plus G k X) (Live.plus H k X) := by
  first | (apply ParametricLive.Along.plus (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Along.plus <;> assumption)

theorem bumped (G : Store g d) (k : Nat) (S : View g d k) :
    Along (bump k) G (bind G k S) := by
  first | (apply ParametricLive.bumped (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.bumped <;> assumption)

theorem alongPack (k : Nat) (p : Along r G H) {f f' : Store g d → Demand g d}
    (e : ∀ {G H : Store g d}, Along (under r k) G H → f' H = f G) :
    pack k f' H = pack k f G := by
  first | (apply ParametricLive.alongPack (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.alongPack <;> assumption)

theorem alongInterp (u : Ty) (p : Along r G H) :
    interp b (rename r u) H = interp b u G := by
  first | (apply ParametricLive.alongInterp (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.alongInterp <;> assumption)

theorem alongArg (k : Nat) (u : Ty) (p : Along r G H) :
    arg b k (rename (under r k) u) H = arg b k u G := by
  first | (apply ParametricLive.alongArg (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.alongArg <;> assumption)

theorem operandArg (G : Store g d) (j : Nat) (a : Ty) (k : Nat) (Y : ObjAt g d k) :
    arg b j (operand j k a) (plus G k Y) = later (arg b j a G) 1 := by
  first | (apply ParametricLive.operandArg (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.operandArg <;> assumption)

abbrev Placed (G H : Store g d) (j c : Nat) (U : View g d j) : Prop := ParametricLive.Placed G H j c U

namespace Placed
abbrev mk {g d : Nat} := @ParametricLive.Placed.mk (Body g d) g
abbrev root {g d : Nat} {G H : Store g d} {j c : Nat} {U : View g d j} (s : Placed G H j c U) := ParametricLive.Placed.root s
abbrev main {g d : Nat} {G H : Store g d} {j c : Nat} {U : View g d j} (s : Placed G H j c U) := ParametricLive.Placed.main s
abbrev side {g d : Nat} {G H : Store g d} {j c : Nat} {U : View g d j} (s : Placed G H j c U) := ParametricLive.Placed.side s
noncomputable abbrev rec {g d : Nat} := @ParametricLive.Placed.rec (Body g d) g
noncomputable abbrev recOn {g d : Nat} := @ParametricLive.Placed.recOn (Body g d) g
noncomputable abbrev casesOn {g d : Nat} := @ParametricLive.Placed.casesOn (Body g d) g
end Placed

theorem placed (G : Store g d) (k : Nat) (S : View g d k) :
    Placed (bind G k S) G k 0 S := by
  first | (apply ParametricLive.placed (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.placed <;> assumption)

theorem Placed.later (h : Placed G H k c S) (z : Nat) :
    Placed (rise G z) (rise H z) k c (Live.later S z) := by
  first | (apply ParametricLive.Placed.later (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Placed.later <;> assumption)

theorem Placed.bind (h : Placed G H k c S) (j : Nat) (U : View g d j) :
    Placed (Live.bind G j U) (Live.bind H j U) k (raised k c j) S := by
  first | (apply ParametricLive.Placed.bind (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Placed.bind <;> assumption)

theorem Placed.operand (h : Placed G H j c (arg b j a H)) (k : Nat) (Y : ObjAt g d k) :
    Placed (plus G k Y) (plus H k Y) j (raised j c k)
      (arg b j (Tier.operand j k a) (plus H k Y)) := by
  first | (apply ParametricLive.Placed.operand (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Placed.operand <;> assumption)

end Aperture.Graded.Live
