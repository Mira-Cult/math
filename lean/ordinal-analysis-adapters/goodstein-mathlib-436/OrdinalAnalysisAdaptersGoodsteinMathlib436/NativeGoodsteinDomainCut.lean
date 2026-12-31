import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinDepthModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinObject

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def domainCutCheck : PR 1 :=
  let a:=one first (.proj 0)
  let j:=one second (.proj 0)
  let t:PR 1:=constant 1
  eqIf (one validCode a) t
    (eqIf (two rawLess a (one towerMarkerProgram j)) t (two domainCode j a) t) t

theorem domainCutCheckIff (a j:M):
    at1 domainCutCheck (pairN a j)=O↔
      (validM a=O → lessM a (towerMarkerM j)=O→domainM j a=O):=by
  unfold at1 domainCutCheck
  rw [eqIfE',oneE,oneE,eqIfE',twoE,oneE,twoE,constE]
  simp only [oneE,Equations.proj]
  change (if validM (F (pairN a j))=O then
      if lessM (F (pairN a j)) (towerMarkerM (G (pairN a j)))=O then domainM (G (pairN a j)) (F (pairN a j)) else O
      else O)=O ↔ _
  rw [fstPair,sndPair]
  by_cases h:validM a=O <;> by_cases g:lessM a (towerMarkerM j)=O <;> simp [h,g]

theorem zeroDomain (j:M):domainM j Z=O:=(domainCheckIff _ _).mpr ⟨validZero,by rw [depthZero];exact leZ _⟩

theorem cutImpliesDomain (a j:M)(va:validM a=O)(lt:lessM a (towerMarkerM j)=O):
    domainM j a=O:=by
  have all:∀ p:M,at1 domainCutCheck p=O:=by
    apply strongBool1
    intro p ih
    let a:=F p;let j:=G p
    have eq:pairN a j=p:=decodePair p
    rw [←eq]
    apply (domainCutCheckIff a j).mpr
    intro va lt
    by_cases az:a=Z
    · rw [az];exact zeroDomain _
    · let e:=F (P a);let r:=G (P a)
      have ac:a=consN e r:=consParts a az
      have vp:=validParts e r (ac ▸ va)
      have es:e<ₚa:=by rw [ac];exact leSucc (fstSmall _ _)
      have rs:r<ₚa:=by rw [ac];exact leSucc (sndSmall _ _)
      by_cases jz:j=Z
      · rw [jz,towerMarkerZero,ac,lessCons] at lt
        by_cases z:e=Z
        · rw [ite_eq_left z,lessZeroRight] at lt
          exact False.elim (Equations.nz _ lt.symm)
        · rw [ite_eq_right z,lessZeroRight] at lt
          exact False.elim (Equations.nz _ lt.symm)
      · let k:=P j
        have jc:j=S k:=(pos jz).symm
        have eh:lessM e (towerMarkerM k)=O:=(towerCutCons k e r).mp (by rw [←ac,←jc];exact lt)
        have tail:lessM r (towerMarkerM j)=O:=by
          by_cases rz:r=Z
          · rw [rz];exact lessZeroLeft _ (towerMarkerNZ _)
          · let f:=F (P r);let s:=G (P r)
            have rc:r=consN f s:=consParts r rz
            have le:lessM e f=Z:=vp.2.2.resolve_left rz
            have fh:lessM f (towerMarkerM k)=O:=by
              by_cases ef:e=f
              · rw [←ef];exact eh
              · have pp:=pairOrderM e f
                rw [PairOrder,ite_eq_right ef] at pp
                rcases pp with l|g
                · rw [le] at l;exact False.elim (Equations.nz _ l.1.symm)
                · exact lessTrans _ _ _ g.2 eh
            rw [rc,jc]
            exact (towerCutCons k f s).mpr fh
        have ek:pairN e k<ₚp:=eq ▸ pairStrictBoth e k a j es (jc ▸ leR _)
        have rk:pairN r j<ₚp:=eq ▸ pairStrictLeft r a j rs
        have ed:domainM k e=O:=(domainCutCheckIff e k).mp (ih _ ek) vp.1 eh
        have rd:domainM j r=O:=(domainCutCheckIff r j).mp (ih _ rk) vp.2.1 tail
        have edep:depthM e≤ₚk:=((domainCheckIff _ _).mp ed).2
        have rdep:depthM r≤ₚj:=((domainCheckIff _ _).mp rd).2
        apply (domainCheckIff j a).mpr
        refine ⟨va,?_⟩
        rw [ac,depthConsLe]
        exact ⟨jc ▸ leSucc edep,rdep⟩
  exact (domainCutCheckIff a j).mp (all (pairN a j)) va lt

theorem markerDomain (n i:M):domainM (S (S n)) (markerM n i)=O:=
  cutImpliesDomain _ _ (runMarkerValid n i) (markerCut n i)

end OrdinalProperties.Goodstein.Model

namespace OrdinalProperties.Goodstein
open Aperture.PRA.Object
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
def alphabetMatrix : Fm:=.eq (Tm.two domainCode (.succ (.succ (.var 0))) (markerTm (.var 0) (.var 1))) (.succ .zero)
theorem alphabetDerives : Derives plain [] alphabetMatrix:=by
  apply complete
  intro M _ _ _ ν _
  simp only [alphabetMatrix,Fm.holds,markerTm,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  exact markerDomain _ _

#print axioms Model.cutImpliesDomain
#print axioms alphabetDerives
end OrdinalProperties.Goodstein
