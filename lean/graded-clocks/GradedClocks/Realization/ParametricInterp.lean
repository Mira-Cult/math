import GradedClocks.Realization.ParametricLive
import GradedClocks.Internal.ApertureTierScan

/-! The lexical environment tracks the root and every age component.
A positive argument delays interpretation under a fresh lower binder;
shifts and renamings commute with this interpretation. -/
namespace Aperture.Graded.ParametricLive
open Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize (Runtime Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {ι : Type} {g d i R j k c z : Nat} {b : Runtime ι g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand ι g} {G H L : Store ι g} {S T U : View ι g k}

def pack (k : Nat) (f : Store ι g → Demand ι g) (G : Store ι g) : View ι g k :=
  match k with
  | 0 => fun z _ => f (rise G z)
  | l+1 => fun z Y => f (plus (rise G z) l Y)

def interp (b : Runtime ι g d) : Ty → Store ι g → Demand ι g
  | .ground, G => At 0 G.root (Payload b)
  | .var i, G => G.atV 0 i 0 ()
  | .arr u v, G => Arr b (interp b u G) (interp b v G)
  | .all k u, G => All b fun Y : ObjAt ι g k => interp b u (plus G k Y)
  | .app k i u, G => shield b k (G.atV (k+1) i) (pack k (interp b u) G)

abbrev arg (b : Runtime ι g d) (k : Nat) (u : Ty) (G : Store ι g) :=
  pack k (interp b u) G

theorem packShift (k : Nat) (f : Store ι g → Demand ι g) (G : Store ι g) (z : Nat) :
    pack k f (rise G z) = later (pack k f G) z := by
  funext n Y; cases k <;> simp [pack,later,riseAdd]

theorem packGood {f : Store ι g → Demand ι g} (k : Nat)
    (ok : ∀ {G}, Valid R G → Ready (f G) i) (h : Valid R G) :
    Holds (pack k f G) i := by
  intro z Y; cases k with
  | zero => exact ok (h.rise z)
  | succ k => exact ok ((h.rise z).plus k Y)

theorem packRel {f : Store ι g → Demand ι g} (k : Nat)
    (ok : ∀ {m G H}, Via m R G H → Duo m i (f G) (f H)) (h : Via m R G H) :
    Rel m i (pack k f G) (pack k f H) := by
  intro n x y e p Y; cases k with
  | zero => exact ok (h.ext e)
  | succ k => exact ok ((h.ext e).plus k Y p)

theorem interpReady (u : Ty) (h : Valid R G) : Ready (interp b u G) (ht u+R) := by
  induction u generalizing G with
  | ground => exact (readyAtom (A:=Payload b) ParametricRealize.payloadClosed _ _).grow (Nat.zero_le _)
  | var i => exact ((h.atV 0 i).good 0 ()).grow (by simp [ht])
  | arr u v f g => exact ((f h).arr (g h)).grow (by rw [ht]; omega)
  | all k u ih => exact (readyAll (fun Y => ih (h.plus k Y))).grow (by rw [ht]; omega)
  | app k f u ih =>
    exact (shieldReady (packGood k ih h) ((h.atV _ _).grow (Nat.le_add_left R (ht u))).good).grow
      (by rw [ht]; omega)

theorem interpDuo (u : Ty) (h : Via m R G H) :
    Duo m (ht u+R) (interp b u G) (interp b u H) := by
  induction u generalizing G H m with
  | ground => exact Duo.grow (duoAtom h.root (by simp)) (Nat.zero_le _)
  | var i => exact Duo.grow ((h.atV 0 i).pair ()) (by simp [ht])
  | arr u v f g => exact Duo.grow (Duo.arr (f h) (g h)) (by rw [ht]; omega)
  | all k u ih => exact Duo.grow (duoAll fun Y => ih (h.plus k Y)) (by rw [ht]; omega)
  | app k f u ih =>
    exact Duo.grow (shieldDuo (packRel k ih h)
      (Rel.grow (h.atV _ _) (Nat.le_add_left R (ht u)))) (by rw [ht]; omega)

theorem natural (k : Nat) (u : Ty) (h : Valid R G) :
    Natural (arg b k u G) (ht u+R) :=
  ⟨packGood k (interpReady u) h,packRel k (interpDuo u) h.self⟩

structure Along (r : Rename) (G H : Store ι g) : Prop where
  root : H.root = G.root
  atV : ∀ j i, H.atV j (r j i) = G.atV j i

variable {r : Rename}

theorem Along.rise (p : Along r G H) (z : Nat) :
    Along r (ParametricLive.rise G z) (ParametricLive.rise H z) :=
  ⟨congrArg (·+z) p.root,fun j i => congrArg (later · z) (p.atV j i)⟩

theorem Along.bind (p : Along r G H) (k : Nat) (S : View ι g k) :
    Along (lift r k) (ParametricLive.bind G k S) (ParametricLive.bind H k S) := by
  refine ⟨p.root,?_⟩
  intro j i
  by_cases e : k = j
  · subst j; cases i <;> simp [lift,Tier.up]
    exact p.atV _ _
  · rw [bindN _ _ e,bindN _ _ e]; simp [lift,e,p.atV j i]

theorem Along.plus (p : Along r G H) (k : Nat) (X : ObjAt ι g k) :
    Along (lift r k) (ParametricLive.plus G k X) (ParametricLive.plus H k X) :=
  (p.rise 1).bind _ _

theorem bumped (G : Store ι g) (k : Nat) (S : View ι g k) :
    Along (bump k) G (bind G k S) := by
  refine ⟨rfl,?_⟩
  intro j i
  by_cases e : k = j
  · subst j; simp [bump]
  · rw [bindN _ _ e]; simp [bump,e]

theorem alongPack (k : Nat) (p : Along r G H) {f f' : Store ι g → Demand ι g}
    (e : ∀ {G H : Store ι g}, Along (under r k) G H → f' H = f G) :
    pack k f' H = pack k f G := by
  funext z Y
  cases k with
  | zero => exact e (p.rise z)
  | succ k => exact e ((p.rise z).plus k Y)

theorem alongInterp (u : Ty) (p : Along r G H) :
    interp b (rename r u) H = interp b u G := by
  induction u generalizing G H r with
  | ground => rw [rename,interp,interp,p.root]
  | var i => rw [rename,interp,interp,p.atV]
  | arr u v f g => rw [rename,interp,interp,f p,g p]
  | all k u ih =>
    rw [rename,interp,interp]; apply congrArg (All b)
    funext Y; exact ih (p.plus _ _)
  | app k f u ih =>
    rw [rename,interp,interp,p.atV]
    exact congrArg (shield b k _) (alongPack k p ih)

theorem alongArg (k : Nat) (u : Ty) (p : Along r G H) :
    arg b k (rename (under r k) u) H = arg b k u G :=
  alongPack k p (alongInterp u)

theorem operandArg (G : Store ι g) (j : Nat) (a : Ty) (k : Nat) (Y : ObjAt ι g k) :
    arg b j (operand j k a) (plus G k Y) = later (arg b j a G) 1 := by
  rw [operand,plus,alongArg _ _ (bumped _ _ _)]; exact packShift _ _ _ _

structure Placed (G H : Store ι g) (j c : Nat) (U : View ι g j) : Prop where
  root : G.root = H.root
  main : ∀ i, G.atV j i = if c = i then U else H.atV j (lower c i)
  side : ∀ k, j ≠ k → G.atV k = H.atV k

theorem placed (G : Store ι g) (k : Nat) (S : View ι g k) :
    Placed (bind G k S) G k 0 S := by
  refine ⟨rfl,?_,fun _ e => bindN _ _ e⟩
  intro i; cases i <;> simp [lower]

theorem Placed.later (h : Placed G H k c S) (z : Nat) :
    Placed (rise G z) (rise H z) k c (ParametricLive.later S z) := by
  refine ⟨congrArg (·+z) h.root,?_,?_⟩
  · intro i; simp only [rise,h.main]; split <;> rfl
  · intro l e; simp only [rise,h.side l e]

theorem Placed.bind (h : Placed G H k c S) (j : Nat) (U : View ι g j) :
    Placed (ParametricLive.bind G j U) (ParametricLive.bind H j U) k (raised k c j) S := by
  refine ⟨h.root,?_,?_⟩
  · intro i
    by_cases e : k = j
    · subst j
      cases i with
      | zero => simp [raised,lower]
      | succ i =>
        have p : lower (c+1) (i+1) = lower c i+1 := by unfold lower; split <;> split <;> omega
        simp [raised,p,h.main]
    · rw [bindN _ _ (Ne.symm e),bindN _ _ (Ne.symm e)]; simp [raised,e,h.main]
  · intro l hl
    by_cases e : j = l
    · subst l; funext i; cases i <;> simp [h.side j hl]
    · rw [bindN _ _ e,bindN _ _ e,h.side l hl]

theorem Placed.operand (h : Placed G H j c (arg b j a H)) (k : Nat) (Y : ObjAt ι g k) :
    Placed (plus G k Y) (plus H k Y) j (raised j c k)
      (arg b j (Tier.operand j k a) (plus H k Y)) := by
  rw [operandArg]; exact (h.later 1).bind _ _

end Aperture.Graded.ParametricLive
