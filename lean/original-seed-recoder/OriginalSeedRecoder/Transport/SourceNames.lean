import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceRows
import OriginalSeedRecoder.Transport.OmegaLogicM

/-! Source-level variables are absolute allocation slots. The printer uses
    their age, counted from the top of the current arithmetic context. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

def ago (l i : M) := l ⊖ₚ S i
def useN (l i : M) := varN (ago l i)
def localCert (l i : M) := varCert (ago l i)
def knowsN (g i t : M) :=
  both (BoolCode.lt i (width g)) (atSlot (ago (width g) i) g t)
def Var (g i t : M) := i <ₚ width g ∧ At (ago (width g) i) g t

def tidyN (g : M) := both (neatN g) (movableN g)
def Clean (g : M) := Neat g ∧ Movable g
def Good (t : M) := machine.normal t ∧ mobile Z t

theorem varIff {g i t : M} : knowsN g i t = O ↔ Var g i t := by
  rw [knowsN,BoolCode.both_iff,BoolCode.lt_iff,atSlot_iff,Var]
theorem cleanIff {g : M} : tidyN g = O ↔ Clean g := by
  rw [tidyN,BoolCode.both_iff,neatN_iff,Clean,Movable]

variable {B : Backend} {v d D g i t a b : M}

theorem Var.here (g t : M) : Var (consN t g) (width g) t := by
  rw [Var,widthCons,ago,subSelf]
  exact ⟨leR _,by rw [At,inBounds,widthCons,slotZ];exact ⟨leSucc (leZ _),rfl⟩⟩

theorem Var.extra (v : Var g i a) (t : M) : Var (consN t g) i a := by
  obtain ⟨h,ha,hb⟩ := v
  rw [Var,At,inBounds,widthCons,ago,subSS,ltDiff h,slotS]
  exact ⟨leTrans h (leStep _),leSucc ha,hb⟩

theorem Var.weaker (v : Var g i t) : Var (weak g) i (wk t) := by
  rw [Var,weakLength];exact ⟨v.1,inWeak v.2⟩

theorem Var.raised (v : Var g i t) : Var (lift g) i (ageShift Z t) := by
  rw [Var,liftLength];exact ⟨v.1,inLift v.2⟩

theorem Var.next (v : Var g i a) (t : M) :
    Var (consN t (weak g)) i (wk a) := v.weaker.extra t
theorem Var.poly (v : Var g i a) :
    Var (lift (weak g)) i (ageShift Z (wk a)) := v.weaker.raised

theorem Var.has (r : Var g i t) :
    Has B v d D g (useN (width g) i) t (localCert (width g) i) := Plain.here r.2

theorem Var.good (v : Var g i t) (e : Clean g) : Good t := by
  rw [← v.2.2,Good]
  exact ⟨neatIff.mp e.1 _ v.2.1,movableIff.mp e.2 _ v.2.1⟩

theorem ageMobile {z x : M} (h : mobile z x) (j : M) : mobile z (ageShift j x) := by
  refine byMobile (fun a k j => mobile k (ageShift j a))
    (by unfold mobile mobileN ageShift;cert_matrix)
    (fun t j => eqv t (tagAt 1 O) (S j) j)
    ⟨eqv (F sym) (tagAt 1 O) (S (G sym)) (G sym),by intro u;simp only [omega_quote]⟩ ?_ ?_ ?_ ?_ h j
  · intro a k j;rw [ageRigid];exact mobileRigid _ _
  · intro c i a k j w;rw [ageTagged,mobileTagged];exact w
  · intro a b k j _ _ u v
    rw [eqvMiss _ _ arU] at u v
    rw [ageArrow,mobileArrow];exact ⟨u,v⟩
  · intro a k j _ u
    rw [eqvHit _ _ rfl] at u
    rw [ageUni,mobileUni];exact (mobileSucc ..).mp u

theorem Good.validity (w : Good a) : valid a := mobileValid w.2
theorem Good.weaker (w : Good a) : Good (wk a) :=
  ⟨machine.normalShift a Z O,mobileShift w.2 Z O⟩
theorem Good.raised (w : Good a) : Good (ageShift Z a) := by
  refine ⟨?_,ageMobile w.2 _⟩
  change machine.shift (ageShift Z a) Z Z = _
  rw [ageDeBruijn w.2,w.1]

theorem Clean.weaker (w : Clean g) : Clean (weak g) := by
  refine ⟨neatIff.mpr ?_,w.2.weakOf⟩
  intro i h
  rw [weakLength] at h
  rw [slotWeak h]
  exact machine.normalShift _ _ _

theorem Clean.raised (w : Clean g) : Clean (lift g) := by
  have aux : ∀ i, i <ₚ width (lift g) → Good (slot i (lift g)) := by
    intro i h;rw [liftLength] at h
    rw [slotLift h]
    exact Good.raised ⟨neatIff.mp w.1 i h,movableIff.mp w.2 i h⟩
  exact ⟨neatIff.mpr (fun i h => (aux i h).1),movableIff.mpr (fun i h => (aux i h).2)⟩

theorem Clean.cons (w : Clean g) (r : Good a) : Clean (consN a g) := by
  have aux : ∀ i, i <ₚ width (consN a g) → Good (slot i (consN a g)) := by
    intro i h;rw [widthCons] at h
    by_cases hi : i = Z
    · rw [hi,slotZ];exact r
    · rw [← pos hi,slotS];rw [← pos hi] at h
      have he := lePred h
      exact ⟨neatIff.mp w.1 _ he,movableIff.mp w.2 _ he⟩
  exact ⟨neatIff.mpr (fun i h => (aux i h).1),movableIff.mpr (fun i h => (aux i h).2)⟩

theorem Clean.next (w : Clean g) (r : Good a) : Clean (consN a (weak g)) := w.weaker.cons r

declare_model_quote qSourceago for ago [a, b]

declare_model_quote qSourceuseN for useN [a, b]

declare_model_quote qSourcelocalCert for localCert [a, b]

declare_model_quote qSourceknowsN for knowsN [a, b, c]

declare_model_quote qSourcetidyN for tidyN [a]

#print axioms Var.has
#print axioms Clean.next
#print axioms Clean.raised
end Aperture.PRA.Finite.Expr.Plain
