import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCNFModelOrder

/-! Transitivity of the unchanged native CNF comparator, in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def transCheck : PR 1 :=
  let a:=one first (.proj 0)
  let b:=one first (one second (.proj 0))
  let c:=one second (one second (.proj 0))
  let t:PR 1:=constant 1
  eqIf (two rawLess a b) t
    (eqIf (two rawLess b c) t (two rawLess a c) t) t

theorem transCheckIff (a b c:M) :
    at1 transCheck (pairN a (pairN b c))=O ↔
      (lessM a b=O → lessM b c=O → lessM a c=O) := by
  unfold at1 transCheck
  simp only [eqIfE',oneE,twoE,Equations.proj,constE]
  change (if lessM (F (pairN a (pairN b c))) (F (G (pairN a (pairN b c))))=O
    then if lessM (F (G (pairN a (pairN b c)))) (G (G (pairN a (pairN b c))))=O
      then lessM (F (pairN a (pairN b c))) (G (G (pairN a (pairN b c)))) else O
    else O)=O ↔ _
  simp only [fstPair,sndPair]
  by_cases h:lessM a b=O <;> by_cases k:lessM b c=O <;> simp [h,k]

theorem lessTrans (a b c:M) (ab:lessM a b=O) (bc:lessM b c=O) : lessM a c=O := by
  have oz:(O:M)≠Z:=Equations.nz Z
  have all : ∀ q:M, at1 transCheck q=O := by
    apply strongBool1
    intro q ih
    let a:=F q
    let b:=F (G q)
    let c:=G (G q)
    have eq:pairN a (pairN b c)=q:=by
      dsimp [a,b,c];rw [decodePair,decodePair]
    rw [←eq]
    apply (transCheckIff a b c).mpr
    intro ab bc
    have bn:b≠Z:=by
      intro bz;rw [bz,lessZeroRight] at ab;exact oz ab.symm
    have cn:c≠Z:=by
      intro cz;rw [cz,lessZeroRight] at bc;exact oz bc.symm
    by_cases az:a=Z
    · rw [az,lessZeroLeft c cn]
    · let e:=F (P a); let r:=G (P a)
      let f:=F (P b); let s:=G (P b)
      let g:=F (P c); let t:=G (P c)
      have ac:a=consN e r:=consParts a az
      have bb:b=consN f s:=consParts b bn
      have cc:c=consN g t:=consParts c cn
      have es:e<ₚa:=by rw [ac];exact leSucc (fstSmall e r)
      have fs:f<ₚb:=by rw [bb];exact leSucc (fstSmall f s)
      have gs:g<ₚc:=by rw [cc];exact leSucc (fstSmall g t)
      have rs:r<ₚa:=by rw [ac];exact leSucc (sndSmall e r)
      have ss:s<ₚb:=by rw [bb];exact leSucc (sndSmall f s)
      have ts:t<ₚc:=by rw [cc];exact leSucc (sndSmall g t)
      have exBound:pairN e (pairN f g)<ₚq:=eq ▸ pairStrictBoth e _ a _ es (pairStrictBoth f g b c fs gs)
      have tlBound:pairN r (pairN s t)<ₚq:=eq ▸ pairStrictBoth r _ a _ rs (pairStrictBoth s t b c ss ts)
      rw [ac,bb,lessCons] at ab
      rw [bb,cc,lessCons] at bc
      rw [ac,cc,lessCons]
      by_cases ef:e=f
      · rw [ite_eq_left ef] at ab
        by_cases fg:f=g
        · rw [ite_eq_left fg] at bc
          rw [ite_eq_left (ef.trans fg)]
          exact (transCheckIff r s t).mp (ih _ tlBound) ab bc
        · rw [ite_eq_right fg] at bc
          rw [ite_eq_right (fun eg=>fg (ef.symm.trans eg)),ef]
          exact bc
      · rw [ite_eq_right ef] at ab
        by_cases fg:f=g
        · rw [ite_eq_left fg] at bc
          rw [ite_eq_right (fun eg=>ef (eg.trans fg.symm)),←fg]
          exact ab
        · rw [ite_eq_right fg] at bc
          have eg:(lessM e g)=O :=(transCheckIff e f g).mp (ih _ exBound) ab bc
          have ne:e≠g:=by
            intro h;rw [h,lessIrreflexive] at eg;exact oz eg.symm
          rw [ite_eq_right ne];exact eg
  exact (transCheckIff a b c).mp (all _) ab bc

#print axioms lessTrans
end BeeperPA.Ordinal.Coding.Model
