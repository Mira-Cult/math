import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCNFModel
import PRALogic.ModelAutomation.PackedInduction

/-! The exact raw CNF comparison is Boolean and trichotomous in every
PRA model, by bounded strong induction on actual paired numeric codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def pairOrderCheck : PR 1 :=
  let a:=one first (.proj 0)
  let b:=one second (.proj 0)
  let l:=two rawLess a b
  let r:=two rawLess b a
  let t:PR 1:=constant 1
  eqIf a b (eqIf l .zero (eqIf r .zero t .zero) .zero)
    (eqIf l t (eqIf r .zero t .zero) (eqIf l .zero (eqIf r t t .zero) .zero))

def PairOrder (a b:M) : Prop :=
  if a=b then lessM a b=Z∧lessM b a=Z
  else (lessM a b=O∧lessM b a=Z)∨(lessM a b=Z∧lessM b a=O)

theorem pairOrderCheckIff (a b:M) :
    at1 pairOrderCheck (pairN a b)=O↔PairOrder a b := by
  unfold at1 pairOrderCheck
  simp only [eqIfE',oneE,twoE,Equations.proj,Equations.zero,constE]
  change (if F (pairN a b)=G (pairN a b) then
      if lessM (F (pairN a b)) (G (pairN a b))=Z then
        if lessM (G (pairN a b)) (F (pairN a b))=Z then O else Z else Z
      else if lessM (F (pairN a b)) (G (pairN a b))=O then
        if lessM (G (pairN a b)) (F (pairN a b))=Z then O else Z
        else if lessM (F (pairN a b)) (G (pairN a b))=Z then
          if lessM (G (pairN a b)) (F (pairN a b))=O then O else Z else Z)=O↔_
  rw [fstPair,sndPair]
  unfold PairOrder
  have oz:(O:M)≠Z:=Equations.nz Z
  have zo:(Z:M)≠O:=fun e=>oz e.symm
  by_cases e:a=b
  · subst b
    by_cases z:lessM a a=Z <;> simp [z,zo]
  · simp only [e,ite_false]
    by_cases lo:lessM a b=O
    · have lz:lessM a b≠Z:=fun h=>oz (lo.symm.trans h)
      by_cases rz:lessM b a=Z <;> simp [lo,rz,zo,oz]
    · by_cases lz:lessM a b=Z
      · by_cases ro:lessM b a=O <;> simp [lz,ro,zo]
      · simp [lo,lz,zo]

theorem consInject (e r f s:M) (h:consN e r=consN f s) : e=f∧r=s := by
  have pairEq:=Equations.inj _ _ h
  exact ⟨by simpa only [fstPair] using congrArg F pairEq,
    by simpa only [sndPair] using congrArg G pairEq⟩

theorem consParts (a:M) (nz:a≠Z) : a=consN (F (P a)) (G (P a)) := by
  rw [consN,decodePair,pos nz]

theorem pairOrderM (a b:M) : PairOrder a b := by
  have all : ∀ q:M,at1 pairOrderCheck q=O := by
    apply strongBool1
    intro q ih
    let a:=F q
    let b:=G q
    have eq:pairN a b=q:=decodePair q
    rw [←eq]
    apply (pairOrderCheckIff a b).mpr
    by_cases az:a=Z
    · by_cases bz:b=Z
      · simp [az,bz,PairOrder,lessZeroRight]
      · have ab:a≠b:=fun e=>bz (e.symm.trans az)
        rw [PairOrder,ite_eq_right ab,az,lessZeroLeft b bz,lessZeroRight]
        exact Or.inl ⟨rfl,rfl⟩
    · by_cases bz:b=Z
      · have ab:a≠b:=fun e=>az (e.trans bz)
        rw [PairOrder,ite_eq_right ab,bz,lessZeroRight,lessZeroLeft a az]
        exact Or.inr ⟨rfl,rfl⟩
      · let e:=F (P a);let r:=G (P a)
        let f:=F (P b);let s:=G (P b)
        have ac:a=consN e r:=consParts a az
        have bc:b=consN f s:=consParts b bz
        have ec:e<ₚa:=by rw [ac];exact leSucc (fstSmall e r)
        have fc:f<ₚb:=by rw [bc];exact leSucc (fstSmall f s)
        have rc:r<ₚa:=by rw [ac];exact leSucc (sndSmall e r)
        have sc:s<ₚb:=by rw [bc];exact leSucc (sndSmall f s)
        have ep:PairOrder e f:=(pairOrderCheckIff e f).mp (ih _ (eq ▸ pairStrictBoth e f a b ec fc))
        have rp:PairOrder r s:=(pairOrderCheckIff r s).mp (ih _ (eq ▸ pairStrictBoth r s a b rc sc))
        rw [ac,bc,PairOrder,lessCons,lessCons]
        by_cases ef:e=f
        · have fe:f=e:=ef.symm
          rw [ite_eq_left ef,ite_eq_left fe]
          by_cases rs:r=s
          · have ab:consN e r=consN f s:=by rw [ef,rs]
            rw [ite_eq_left ab]
            unfold PairOrder at rp; rwa [ite_eq_left rs] at rp
          · have ab:consN e r≠consN f s:=fun h=>rs (consInject _ _ _ _ h).2
            rw [ite_eq_right ab]
            unfold PairOrder at rp
            rwa [ite_eq_right rs] at rp
        · have fe:f≠e:=Ne.symm ef
          have ab:consN e r≠consN f s:=fun h=>ef (consInject _ _ _ _ h).1
          rw [ite_eq_right ab,ite_eq_right ef,ite_eq_right fe]
          unfold PairOrder at ep
          rwa [ite_eq_right ef] at ep
  exact (pairOrderCheckIff a b).mp (all (pairN a b))

theorem lessIrreflexive (a:M) : lessM a a=Z := by
  have h:=pairOrderM a a
  unfold PairOrder at h
  exact ((ite_eq_left (rfl : a=a)) ▸ h).1

theorem lessBoolean (a b:M) : lessM a b=Z∨lessM a b=O := by
  have h:=pairOrderM a b
  unfold PairOrder at h
  by_cases e:a=b
  · rw [ite_eq_left e] at h;exact Or.inl h.1
  · rw [ite_eq_right e] at h
    exact h.elim (fun z=>Or.inr z.1) (fun z=>Or.inl z.1)

#print axioms pairOrderM
#print axioms lessBoolean
end BeeperPA.Ordinal.Coding.Model
