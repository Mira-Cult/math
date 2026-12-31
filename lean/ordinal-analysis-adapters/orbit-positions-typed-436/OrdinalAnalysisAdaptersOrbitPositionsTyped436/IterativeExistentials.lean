import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativePackages
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A R : Ty}

def receiver (R : Ty) : Ty := .all .star (.all .star (.arr (M (.var 1) (.var 0)) (R.ren (·+2))))
theorem receiverG (hR : Graded g Δ R .star) : Graded g Δ (receiver R) .star := by
  have hs := allowedStar g
  unfold receiver
  apply Graded.all hs
  apply Graded.all hs
  exact .arr (MG (.var rfl hs) (.var rfl hs)) (hR.ren (·+2) (fun _ _ h => h))

theorem wSpecFirst (p : Ty) :
    (Ty.all .star (.arr (M (.var 1) (.var 0)) (.var 1))).plug p =
      .all .star (.arr (M (p.ren (·+1)) (.var 0)) (p.ren (·+1))) := by
  unfold Ty.plug
  simp [Ty.sub,mSub,Ty.upSub]
theorem wSpecSecond (p a : Ty) :
    (Ty.arr (M (p.ren (·+1)) (.var 0)) (p.ren (·+1))).plug a = .arr (M p a) p := by
  have h := Ty.plug_lift p a
  change Ty.arr ((M (p.ren (·+1)) (.var 0)).plug a) ((p.ren (·+1)).plug a) = _
  rw [h]
  unfold Ty.plug
  rw [mSub]
  change Ty.arr (M ((p.ren (·+1)).plug a) a) p = _
  rw [h]

def wApply (w : Tm g Δ Γ W) (m : Tm g Δ Γ (M P A))
    (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : Tm g Δ Γ P :=
  (((w.spec P hp).cast (wSpecFirst P)).spec A ha |>.cast (wSpecSecond P A)).app m

/-- The literal two proper binders followed by the package lambda. -/
def wAbstract (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (.var 1)) : Tm g Δ Γ W :=
  Tm.gen (Tm.gen (Tm.lam (MG (.var rfl (allowedStar g)) (.var rfl (allowedStar g))) f))

theorem shiftTwoPlug (r a : Ty) :
    (r.ren (·+2)).plug a = r.ren (·+1) := by
  unfold Ty.plug
  rw [Ty.sub_ren]
  have e := Ty.sub_ren r (·+1) Ty.var
  rw [Ty.sub_id] at e
  exact e.symm

theorem receiverSpecFirst (r p : Ty) :
    (Ty.all .star (.arr (M (.var 1) (.var 0)) (r.ren (·+2)))).plug p =
      .all .star (.arr (M (p.ren (·+1)) (.var 0)) (r.ren (·+1))) := by
  unfold Ty.plug
  simp only [Ty.sub,mSub,Ty.upSub]
  change Ty.all .star (.arr (M (p.ren (·+1)) (.var 0))
    ((r.ren (·+2)).sub (Ty.upSub (fun | 0 => p | n+1 => .var n)))) = _
  rw [Ty.sub_ren]
  have e := Ty.sub_ren r (·+1) Ty.var
  rw [Ty.sub_id] at e
  rw [e]
  congr 3

theorem receiverSpecSecond (r p a : Ty) :
    (Ty.arr (M (p.ren (·+1)) (.var 0)) (r.ren (·+1))).plug a = .arr (M p a) r := by
  change Ty.arr ((M (p.ren (·+1)) (.var 0)).plug a) ((r.ren (·+1)).plug a) = _
  rw [Ty.plug_lift]
  unfold Ty.plug
  rw [mSub]
  change Ty.arr (M ((p.ren (·+1)).plug a) a) r = _
  rw [Ty.plug_lift]

def receive (k : Tm g Δ Γ (receiver R)) (m : Tm g Δ Γ (M P A))
    (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : Tm g Δ Γ R :=
  (((k.spec P hp).cast (receiverSpecFirst R P)).spec A ha |>.cast (receiverSpecSecond R P A)).app m

theorem receiverVarZero : receiver (.var 0) = .all .star (.all .star (.arr (M (.var 1) (.var 0)) (.var 2))) := rfl

theorem uPlug (r : Ty) :
    (Ty.arr (receiver (.var 0)) (.var 0)).plug r = .arr (receiver r) r := by
  unfold receiver Ty.plug
  simp only [Ty.sub,mSub,Ty.upSub]
  congr 4
  change (r.ren (·+1)).ren (·+1) = r.ren (·+2)
  rw [Ty.ren_comp]

def uUnpack (u : Tm g Δ Γ U) (k : Tm g Δ Γ (receiver R)) (hr : Graded g Δ R .star) : Tm g Δ Γ R :=
  ((u.spec R hr).cast (uPlug R)).app k

/-- Packing a concrete lexical package existentially, at each answer type. -/
def uPack (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : Tm g Δ Γ U := by
  have v := varZeroG g Δ
  have hk := receiverG v
  let k : Tm g (.star::Δ) (receiver (.var 0)::Γ.map (fun x => x.ren (·+1))) (receiver (.var 0)) := Tm.var 0 rfl hk
  have hm : (M P A).ren (·+1) = M (P.ren (·+1)) (A.ren (·+1)) := by
    have eq (a : Ty) : a.ren (·+1) = a.sub (fun i => .var (i+1)) := by
      have h := Ty.sub_ren a (·+1) Ty.var
      rw [Ty.sub_id] at h
      exact h
    rw [eq,mSub,← eq,← eq]
  exact Tm.gen (Tm.lam hk (receive k (((m.weakType .star).cast hm).weak _) (hp.weak .star) (ha.weak .star)))

/-- A receiver closure keeps the hidden types lexical, returning the
fixed result type lifted by its two proper binders. -/
def receiverAbs (f : Tm g (.star::.star::Δ)
    (M (.var 1) (.var 0)::((Γ.map (fun a => a.ren (·+1))).map (fun a => a.ren (·+1)))) (R.ren (·+2))) :
    Tm g Δ Γ (receiver R) :=
  Tm.gen (Tm.gen (Tm.lam (MG (.var rfl (allowedStar g)) (.var rfl (allowedStar g))) f))
#print axioms receiverAbs

#print axioms wApply
#print axioms wAbstract
#print axioms receive
#print axioms uUnpack
#print axioms uPack
end NativeLongAsk.IterativeCollapseTerms
