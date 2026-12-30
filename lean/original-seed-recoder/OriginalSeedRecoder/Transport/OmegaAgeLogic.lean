import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroNumPorts
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]


/-! The physical cursor skips every name outside the insertion.
It also traverses positive sorts, unlike de Bruijn weakening, which
traverses all binders. -/

variable {z a b : M}

theorem mAny (h : mobile Z a) (z : M) : mobile z a := by
  rcases casesZS z with rfl|⟨t,rfl⟩
  · exact h
  · exact (mobileSucc ..).mpr (mobileValid h)

theorem mobArr (x : mobile z a) (y : mobile z b) : mobile z (arr a b) :=
  (mobileArrow ..).mpr ⟨mobileShift x Z O,mobileShift y Z O⟩
theorem mobNeg (x : mobile z a) : mobile z (neg a) := mobArr x (mobileRigid ..)
theorem mobDouble (x : mobile z a) : mobile z (double a) := mobNeg (mobNeg x)
theorem mobConj (x : mobile z a) (y : mobile z b) : mobile z (conj a b) :=
  mobNeg (mobArr x (mobNeg y))
theorem mobEquiv (x : mobile z a) (y : mobile z b) : mobile z (equiv a b) :=
  mobConj (mobArr x y) (mobArr y x)

theorem mobQuant (s : M) (x : mobile (more s z) a) : mobile z (quant s a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [moreZero] at x
    rw [quantZero,mobileArrow]
    refine ⟨?_,x⟩
    have e := vNumeral (M:=M) (variableN Z)
    unfold valid at e
    unfold numeral at *
    rw [mobileUni] at e ⊢
    exact e
  · rw [quantSucc,mobileUni];exact mobileValid x

theorem ageNeg (h : mobile z a) : ageShift z (neg a) = neg (ageShift z a) := by
  rw [neg,bot,Plain.ageArr h (mobileRigid ..),ageRigid];rfl
theorem ageDouble (h : mobile z a) : ageShift z (double a) = double (ageShift z a) := by
  rw [double,ageNeg (mobNeg h),ageNeg h];rfl
theorem ageConj (h : mobile z a) (k : mobile z b) :
    ageShift z (conj a b) = conj (ageShift z a) (ageShift z b) := by
  rw [conj,ageNeg (mobArr h (mobNeg k)),Plain.ageArr h (mobNeg k),ageNeg k];rfl
theorem ageDisj (h : mobile z a) (k : mobile z b) :
    ageShift z (disj a b) = disj (ageShift z a) (ageShift z b) := by
  rw [disj,Plain.ageArr (mobNeg h) (mobDouble k),ageNeg h,ageDouble k];rfl
theorem ageIff (h : mobile z a) (k : mobile z b) :
    ageShift z (equiv a b) = equiv (ageShift z a) (ageShift z b) := by
  rw [equiv,ageConj (mobArr h k) (mobArr k h),Plain.ageArr h k,Plain.ageArr k h];rfl
theorem ageQuant (z s a : M) :
    ageShift z (quant s a) = quant s (ageShift (more s z) a) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [quantZero,moreZero,quantZero,ageArrow,Plain.ageNumeral]
  · rw [quantSucc,moreSucc,quantSucc,ageUni]

def skip (z s p : M) := point (cond s (F p) (later z (F p))) (G p)
theorem skipZ (z p : M) : skip z Z p = p := by rw [skip,condZ];exact pair_decode _
theorem skipS (z t p : M) : skip z (S t) p = point (later z (F p)) (G p) := by rw [skip,condS] 
theorem skipFresh (z t : M) : skip (more t z) t fresh = fresh := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [skipZ]
  · simp only [moreSucc,skipS,fresh,point,fstPair,sndPair,laterNow]
theorem skipOver (z t u p : M) :
    skip (more t z) (S u) (over t p) = over t (skip z (S u) p) := by
  rcases casesZS t with rfl|⟨t,rfl⟩ <;>
    simp only [skipS,over,moreSucc,moreZero,point,fstPair,sndPair,laterBoth]

declare_model_quote qskip for skip [a, b, c] at v unfolding [skip, later]



#print axioms ageNeg
#print axioms ageQuant
#print axioms skipOver
end Aperture.PRA.Finite.View
