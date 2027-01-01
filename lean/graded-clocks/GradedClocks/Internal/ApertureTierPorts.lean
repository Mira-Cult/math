import GradedClocks.Internal.ApertureTierInterp
import GradedClocks.Realization.ParametricPorts

/-! The two directions of a literal marked opening. The source has one
more component than the target. On the distinguished arm use the stored
role and the exact lower-colour pin, not a uniform untyped drop. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}
open Aperture.Tier.Factor (mark active)

variable {w v' : Cut}

theorem boost (h : Cast b z w i i A B) (e : i ≤ j) : Cast b z w j j A B := by
  first | (apply ParametricLive.boost (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.boost <;> assumption)

theorem blankCast (p : Ready A i) (q : Ready B i) (h : Duo (gap z) i B A) :
    Cast b z .blank i i A B := by
  first | (apply ParametricLive.blankCast (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.blankCast <;> assumption)

def depth : Nat → Nat → Nat
  | 0, z => z
  | _+1, z => z+1

def Ports (b : Body g d) (z : Nat) (w : Cut) (i : Nat) (S T : View g d k) :=
  ∀ Y, Cast b (depth k z) w i i (S 0 Y) (T 0 Y)

theorem Ports.grow (h : Ports b z w i S T) (e : i ≤ j) :
    Ports b z w j S T := by
  first | (apply ParametricLive.Ports.grow (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ports.grow <;> assumption)

theorem Ports.blank (p : Holds S i) (q : Holds T i) (h : Rel (gap z) i T S) :
    Ports b z .blank i S T := by
  first | (apply ParametricLive.Ports.blank (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ports.blank <;> assumption)

theorem Ports.map {X Y : View g d k} (p : Ports b z w i S T) (q : Ports b z v' i X Y) :
    Cast b z (Cut.map k w v') (i+2) (i+2) (mapD b k S X) (mapD b k T Y) := by
  first | (apply ParametricLive.Ports.map (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Ports.map <;> assumption)

theorem laterRole (k i z : Nat) (Y : ObjAt g d k) :
    later (atRole k i Y) z = atRole k (i+z) Y := by
  first | (apply ParametricLive.laterRole (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.laterRole <;> assumption)

def slot (p : Ready A i) : Realize.Slot g d :=
  ⟨Saved A,fun h f => ⟨f.1,p.closed h f.2⟩⟩

def save : {k : Nat} → {S : View g d k} → Natural S i → ObjAt g d k := @ParametricLive.save (Body g d) g i

theorem hit (p : Natural S i) (z : Nat) :
    Ports b z (.hit k) i (atRole k z (save p)) (later S z) := by
  first | (apply ParametricLive.hit (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.hit <;> assumption)

def Cross (b : Body g d) (z : Nat) (w : Cut) (i : Nat) (S T : View g d k) :=
  ∀ x, Ports b (z+x) w i (later S x) (later T x)

theorem Cross.port (h : Cross b z w i S T) : Ports b z w i S T := by
  first | (apply ParametricLive.Cross.port (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Cross.port <;> assumption)

theorem Cross.next (h : Cross b z w i S T) :
    Cross b (z+1) w i (later S 1) (later T 1) := by
  first | (apply ParametricLive.Cross.next (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Cross.next <;> assumption)

theorem extMore (z x : Nat) : Ext (gap z) (gap (z+x)) x x := by
  first | (apply ParametricLive.extMore (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.extMore <;> assumption)

theorem Cross.blank (p : Natural S i) (q : Natural T i) (h : Rel (gap z) i T S) :
    Cross b z .blank i S T := by
  first | (apply ParametricLive.Cross.blank (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Cross.blank <;> assumption)

theorem Cross.hit (p : Natural S i) : Cross b 0 (.hit k) i (pivot k (save p)) S := by
  first | (apply ParametricLive.Cross.hit (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Cross.hit <;> assumption)

theorem Cross.pivot (k : Nat) (Y : ObjAt g d k) :
    Cross b (z+1) .blank i (Live.pivot k Y) (Live.pivot k Y) := by
  first | (apply ParametricLive.Cross.pivot (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Cross.pivot <;> assumption)

def pick (j c k i : Nat) := if j = k ∧ c = i then Cut.hit k else .blank

abbrev Passage (b : Body g d) (z R j c : Nat) (G H : Store g d) : Prop := ParametricLive.Passage (ParametricRealize.rawModeRuntime b).toRuntime z R j c G H

namespace Passage
abbrev mk {g d : Nat} {b : Body g d} := @ParametricLive.Passage.mk (Body g d) g d (ParametricRealize.rawModeRuntime b).toRuntime
abbrev root {g d : Nat} {b : Body g d} {z R j c : Nat} {G H : Store g d} (s : Passage b z R j c G H) := ParametricLive.Passage.root s
abbrev cell {g d : Nat} {b : Body g d} {z R j c : Nat} {G H : Store g d} (s : Passage b z R j c G H) := ParametricLive.Passage.cell s
noncomputable abbrev rec {g d : Nat} {b : Body g d} := @ParametricLive.Passage.rec (Body g d) g d (ParametricRealize.rawModeRuntime b).toRuntime
noncomputable abbrev recOn {g d : Nat} {b : Body g d} := @ParametricLive.Passage.recOn (Body g d) g d (ParametricRealize.rawModeRuntime b).toRuntime
noncomputable abbrev casesOn {g d : Nat} {b : Body g d} := @ParametricLive.Passage.casesOn (Body g d) g d (ParametricRealize.rawModeRuntime b).toRuntime
end Passage

theorem Passage.hide (h : Passage b z R j c G H) :
    Passage b (z+1) R j c (rise G 1) (rise H 1) := by
  first | (apply ParametricLive.Passage.hide (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Passage.hide <;> assumption)

theorem Passage.plus (h : Passage b z R j c G H) (k : Nat) (Y : ObjAt g d k) :
    Passage b (z+1) R j (raised j c k) (Live.plus G k Y) (Live.plus H k Y) := by
  first | (apply ParametricLive.Passage.plus (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.Passage.plus <;> assumption)

theorem passage (p : Valid R G) (q : Natural S R) :
    Passage b 0 R k 0 (plus G k (save q)) (bind G k S) := by
  first | (apply ParametricLive.passage (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.passage <;> assumption)

theorem mapShell {P Q : View g d k} {w u t : Cut}
    (f : Ports b z w i S T) (e : Ports b z u i P Q) (r : Cast b z t i i A B) :
    Cast b z (.arr (Cut.map k w u) (.arr (Cut.map k u w) t)) (i+4) (i+4)
      (Arr b (mapD b k S P) (Arr b (mapD b k P S) A))
      (Arr b (mapD b k T Q) (Arr b (mapD b k Q T) B)) := by
  first | (apply ParametricLive.mapShell (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.mapShell <;> assumption)

theorem cast (u : Ty) (h : Passage b z R j c G H) :
    Cast b z (mark j c u) (ht u + R) (ht u + R) (interp b u G) (interp b u H) := by
  first | (apply ParametricLive.cast (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.cast <;> assumption)

theorem castActive {V : View g d k} (p : Valid R G) (q : Natural S R)
    (r : Natural V R) (a : Ty) :
    Cast b 0 (active k a) ((ht a + R)+4) ((ht a + R)+4)
      (shell b k (later V 1) (save q) (interp b a (plus G k (save q))))
      (Arr b (mapD b k V S) (Arr b (mapD b k S V) (interp b a (bind G k S)))) := by
  first | (apply ParametricLive.castActive (b:=(ParametricRealize.rawModeRuntime b).toRuntime) <;> assumption) | (apply ParametricLive.castActive <;> assumption)

end Aperture.Graded.Live
