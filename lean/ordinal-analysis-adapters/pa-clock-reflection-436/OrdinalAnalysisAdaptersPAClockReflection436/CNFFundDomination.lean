import OrdinalAnalysisAdaptersPAClockReflection436.CNFCopiesDomination
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem dataConsRight (e r n:M)(hr:r≠Z):succM (consN e r) n=succM r n := by
  change F (dataM (consN e r) n)=succM r n
  rw [dataCons,ite_eq_right hr,fstPair]
theorem fundLimitNonzero (a n:M)(ha:a≠Z)(h:succM a n=Z):fundM a n≠Z := by
  obtain ⟨e,r,eq⟩:=(splitWord a).resolve_left ha
  rw [eq] at h ⊢
  change F (dataM (consN e r) n)=Z at h
  rw [dataCons] at h
  rw [fundCons]
  by_cases rz:r=Z
  · rw [ite_eq_left rz] at h ⊢
    by_cases ez:e=Z
    · rw [ite_eq_left ez,fstPair] at h
      exact False.elim (Equations.nz _ h)
    · rw [ite_eq_right ez]
      split <;> first | exact Equations.nz _ | rw [copiesSucc];exact Equations.nz _
  · rw [ite_eq_right rz];exact Equations.nz _
def fundBoundCheck : PR 2 :=
  let a:=one first (.proj 0)
  let b:=one second (.proj 0)
  let n:=PR.proj (1:Fin 2)
  let d:=two dataPR a n
  let u:=one second d
  let yes:=constant 1
  let goal:=eqIf (two rawLess b u) yes yes
    (eqIf (one first d) yes (eqIf b u yes .zero) .zero)
  eqIf (one validCode a) yes
    (eqIf (one validCode b) yes
      (eqIf (two rawLess b a) yes (ltIf n (one second (one normDataPR b)) yes goal) yes) yes) yes
theorem fundBoundCheckExact (a b n:M):at2 fundBoundCheck (pairN a b) n=O ↔
    (validM a=O→validM b=O→lessM b a=O→normM b≤ₚn→
      lessM b (fundM a n)=O∨(succM a n=O∧b=fundM a n)) := by
  unfold fundBoundCheck at2
  simp only [eqIfE',twoE,oneE,constE,Equations.proj,Equations.zero,fE,gE]
  -- isolate the only non-equality conditional by its exact model law
  have leq:eval (ltIf (.proj (1:Fin 2)) (one second (one normDataPR (one second (.proj 0))))
    (constant 1)
    (eqIf (two rawLess (one second (.proj 0)) (one second (two dataPR (one first (.proj 0)) (.proj 1)))) (constant 1) (constant 1)
      (eqIf (one first (two dataPR (one first (.proj 0)) (.proj 1))) (constant 1)
        (eqIf (one second (.proj 0)) (one second (two dataPR (one first (.proj 0)) (.proj 1))) (constant 1) .zero) .zero)))
    (push (pairN a b) (push n Fin.elim0)) =
    if n<ₚnormM b then O else
      if lessM b (fundM a n)=O then O else if succM a n=O then if b=fundM a n then O else Z else Z := by
    have nx:eval (one second (one normDataPR (one second (.proj 0:PR 2)))) (push (pairN a b) (push n Fin.elim0))=normM b:=by
      rw [oneE,oneE,oneE,Equations.proj,gE,gE];change G (normData (G (pairN a b)))=_;rw [sndPair];rfl
    have ny:eval (.proj (1:Fin 2)) (push (pairN a b) (push n Fin.elim0))=n:=by rw [Equations.proj];rfl
    rcases leOrLt (normM b) n with h|h
    · have h':¬n<ₚnormM b:=fun e=>notLT _ (leTrans e h)
      rw [ltIfNo _ _ _ _ _ (by rw [nx,ny];exact h),ite_eq_right h']
      simp only [eqIfE',twoE,oneE,constE,Equations.proj,Equations.zero,fE,gE]
      change (if lessM (G (pairN a b)) (fundM (F (pairN a b)) n)=O then O else
        if succM (F (pairN a b)) n=O then if G (pairN a b)=fundM (F (pairN a b)) n then O else Z else Z)=_
      rw [fstPair,sndPair]
    · rw [ltIfYes _ _ _ _ _ (by rw [nx,ny];exact h),ite_eq_left h,constE];rfl
  -- unfold the outer projections explicitly, keeping the ltIf branch literal
  change (if validM (F (pairN a b))=O then
    if validM (G (pairN a b))=O then if lessM (G (pairN a b)) (F (pairN a b))=O then _ else O else O else O)=O ↔ _
  rw [fstPair,sndPair,leq]
  by_cases ha:validM a=O <;> by_cases hb:validM b=O <;> by_cases hlt:lessM b a=O
  all_goals simp [ha,hb,hlt]
  rcases leOrLt (normM b) n with h|h
  · have hn:¬n<ₚnormM b:=fun e=>notLT _ (leTrans e h)
    simp only [hn,h,true_implies,false_or,not_false_eq_true]
    by_cases h1:lessM b (fundM a n)=O
    · simp [h1]
    · simp [h1]
      by_cases h2:succM a n=O <;> simp [h2,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
  · have hn:¬normM b≤ₚn:=fun e=>notLT _ (leTrans h e)
    simp [hn,h]

theorem fundBound (a b n:M)(va:validM a=O)(vb:validM b=O)(lt:lessM b a=O)(nb:normM b≤ₚn):
    lessM b (fundM a n)=O∨(succM a n=O∧b=fundM a n) := by
  have all:∀ w:M,at2 fundBoundCheck w n=O := by
    apply strongBool
    intro w ih
    let a:=F w
    let b:=G w
    have ew:pairN a b=w:=decodePair _
    rw [←ew]
    apply (fundBoundCheckExact _ _ _).mpr
    intro va vb lt nb
    have az:a≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
    obtain ⟨e,r,ea⟩:=(splitWord a).resolve_left az
    have ar:e<ₚa:=by rw [ea];exact leSucc (fstSmall _ _)
    have rr:r<ₚa:=by rw [ea];exact consGrows _ _
    rw [ea] at va
    obtain ⟨ve,vr,_⟩:=validParts _ _ va
    rcases splitWord b with bz|⟨f,t,eb⟩
    · rw [bz,ea,fundCons]
      by_cases rz:r=Z
      · rw [ite_eq_left rz]
        by_cases ez:e=Z
        · rw [ite_eq_left ez]
          apply Or.inr
          refine ⟨?_,rfl⟩
          change F (dataM (consN e r) n)=O
          rw [dataCons,ite_eq_left rz,ite_eq_left ez,fstPair]
        · rw [ite_eq_right ez]
          apply Or.inl
          apply lessZeroLeft
          split <;> first | exact Equations.nz _ | rw [copiesSucc];exact Equations.nz _
      · rw [ite_eq_right rz]
        exact .inl (lessZeroLeft _ (Equations.nz _))
    · have fr:f<ₚb:=by rw [eb];exact leSucc (fstSmall _ _)
      have tr:t<ₚb:=by rw [eb];exact consGrows _ _
      rw [eb] at vb nb
      obtain ⟨vf,vt,_⟩:=validParts _ _ vb
      obtain ⟨nc,nf,nt⟩:=(normConsLe _ _ _).mp nb
      rw [ea,eb,lessCons] at lt
      rw [ea,eb,fundCons]
      by_cases ef:f=e
      · rw [ite_eq_left ef] at lt
        have rz:r≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
        rw [ite_eq_right rz]
        have sub:lessM t (fundM r n)=O∨(succM r n=O∧t=fundM r n):=
          (fundBoundCheckExact r t n).mp (ih _ (ew ▸ pairStrictBoth r t a b rr tr)) vr vt lt nt
        rcases sub with h|⟨hs,ht⟩
        · exact .inl (by rw [lessCons,ite_eq_left ef];exact h)
        · exact .inr ⟨by rw [dataConsRight _ _ _ rz];exact hs,by rw [ef,ht]⟩
      · rw [ite_eq_right ef] at lt
        by_cases rz:r=Z
        · rw [ite_eq_left rz]
          have ez:e≠Z:=by intro z;rw [z,lessZeroRight] at lt;exact Equations.nz _ lt.symm
          rw [ite_eq_right ez]
          have sub:lessM f (fundM e n)=O∨(succM e n=O∧f=fundM e n):=
            (fundBoundCheckExact e f n).mp (ih _ (ew ▸ pairStrictBoth e f a b ar fr)) ve vf lt nf
          by_cases se:succM e n=Z
          · rw [ite_eq_left se]
            apply Or.inl
            apply headLower
            rcases sub with h|⟨hs,he⟩
            · exact h
            · rw [se] at hs;exact False.elim (Equations.nz _ hs.symm)
          · rw [ite_eq_right se]
            apply Or.inl
            apply copiesBound _ _ _ vb
            · rw [runCoeffCons];exact nc
            · right
              rw [headCons]
              exact sub.imp id And.right
        · rw [ite_eq_right rz]
          exact .inl (headLower _ _ _ _ lt)
  exact (fundBoundCheckExact _ _ _).mp (all (pairN a b)) va vb lt nb
#print axioms fundBound
end Aperture.PRA.LiteralDiagonal.Model
