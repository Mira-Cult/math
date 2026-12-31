import ParameterFreeReaders.ClosedLogic
import ParameterFreeReadersCoding.ScopedProofs

namespace ParameterFreeReaders.ObjectID

def shiftContext : Nat → List Formula → List Formula
  | 0,Γ => Γ
  | k+1,Γ => (shiftContext k Γ).map Formula.shift

def shiftedFormula (k : Nat) (p : Formula) : Formula := p.rename (fun i => i+k)

theorem shiftedFormulaSucc (k : Nat) (p : Formula) :
    (shiftedFormula k p).shift=shiftedFormula (k+1) p := by
  unfold shiftedFormula Formula.shift
  rw [Formula.rename_comp]
  rfl

def liftMany : Nat → (Nat → Nat) → Nat → Nat
  | 0,r => r
  | n+1,r => liftRen (liftMany n r)

theorem liftManyFixed (r : Nat → Nat) (n i : Nat) (h : i<n) :
    liftMany n r i=i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change liftMany n r i+1=i+1
      rw [ih i (by omega)]

theorem liftManyAbove (r : Nat → Nat) (n i : Nat) :
    liftMany n r (i+n)=r i+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change liftMany n r (i+n)+1=r i+n+1
    rw [ih]

theorem liftManyComp (n : Nat) (r s : Nat → Nat) :
    liftMany n (s ∘ r)=liftMany n s ∘ liftMany n r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [liftMany,ih,lift_comp]

theorem liftManyLift (n : Nat) (r : Nat → Nat) :
    liftMany n (liftRen r)=liftRen (liftMany n r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [liftMany,ih]

theorem allCloseRename (n : Nat) (p : Formula) (r : Nat → Nat) :
    (allClose n p).rename r=allClose n (p.rename (liftMany n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change Formula.all ((allClose n p).rename (liftRen r))=_
    rw [ih,liftManyLift]
    rfl

/-- Exact substitution of one universally bound variable beneath r
remaining binders; local numeric arguments are actual register reads. -/
def substOne (r v : Nat) : Nat → Nat := liftMany r (instRen v)

namespace ScopedProof

def shiftTimes {Γ p n} (h : ScopedProof Γ p n) (k : Nat) :
    ScopedProof (shiftContext k Γ) (shiftedFormula k p) (n+k) := by
  induction k with
  | zero =>
    have he : shiftedFormula 0 p=p := p.rename_id
    rw [he]
    exact h
  | succ k ih =>
    rw [← shiftedFormulaSucc]
    exact shift ih

def allCloseE {Γ p n r} (v : Nat) (hv : v<n)
    (h : ScopedProof Γ (allClose (r+1) p) n) :
    ScopedProof Γ (allClose r (p.rename (substOne r v))) n := by
  have h' := allE v hv (show ScopedProof Γ (.all (allClose r p)) n from h)
  unfold Formula.inst at h'
  rw [allCloseRename] at h'
  exact h'

end ScopedProof

def specializeMap : List Nat → Nat → Nat
  | [] => id
  | v::vs => specializeMap vs ∘ substOne vs.length v

theorem specializeMapAbove (vs : List Nat) (i : Nat) :
    specializeMap vs (i+vs.length)=i := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,show i+(vs.length+1)=(i+1)+vs.length by omega]
    change specializeMap vs (liftMany vs.length (instRen v) ((i+1)+vs.length))=i
    rw [liftManyAbove]
    exact ih

def shiftedSpecializeMap (k : Nat) (vs : List Nat) : Nat → Nat :=
  specializeMap vs ∘ liftMany vs.length (fun i => i+k)

theorem shiftedSpecializeAbove (k : Nat) (vs : List Nat) (i : Nat) :
    shiftedSpecializeMap k vs (i+vs.length)=i+k := by
  unfold shiftedSpecializeMap Function.comp
  rw [liftManyAbove,specializeMapAbove]

namespace ScopedProof

/-- Materialized successive universal elimination at a list of
in-scope local registers. The quantified body is specialized by an
explicit finite renaming, not by an ambient logical theorem. -/
def allCloseEs {Γ p n} (vs : List Nat) (hs : ∀ v∈vs,v<n)
    (h : ScopedProof Γ (allClose vs.length p) n) :
    ScopedProof Γ (p.rename (specializeMap vs)) n :=
  match vs with
  | [] => by
    change ScopedProof Γ (p.rename id) n
    rw [Formula.rename_id]
    exact h
  | v::vs => by
    have h1 := allCloseE v (hs v (by simp)) h
    have h2 := allCloseEs vs (fun w hw => hs w (by simp [hw])) h1
    rw [Formula.rename_comp] at h2
    exact h2

def specializeShifted {Γ p k} (vs : List Nat) (hs : ∀ v∈vs,v<k)
    (h : ScopedProof Γ (shiftedFormula k (allClose vs.length p)) k) :
    ScopedProof Γ (p.rename (shiftedSpecializeMap k vs)) k := by
  unfold shiftedFormula at h
  rw [allCloseRename] at h
  have h' := allCloseEs vs hs h
  rw [Formula.rename_comp] at h'
  exact h'

end ScopedProof

#print axioms ScopedProof.specializeShifted
#print axioms ScopedProof.shiftTimes
#print axioms ScopedProof.allCloseE

end ParameterFreeReaders.ObjectID
