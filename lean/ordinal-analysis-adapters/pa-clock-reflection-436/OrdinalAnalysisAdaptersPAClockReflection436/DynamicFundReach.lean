import OrdinalAnalysisAdaptersPAClockReflection436.DynamicBaseGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Aperture.PRA.LiteralDiagonal.Model.DynamicFund
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def missTest :PR 2:=eqIf hitTest (constant 1) .zero (constant 1)
def foundPR :PR 2:=chooseZero (two (every missTest) (inc (.proj 0)) (.proj 1)) (constant 1) .zero
theorem missExact (i a w b:M):at2 missTest i (key a w b)=O↔iter i a w≠b:=by
  unfold missTest at2
  rw [eqIfE',constE,Equations.zero]
  change (if at2 hitTest i (key a w b)=O then Z else (O:M))=O↔_
  rw [hitExact]
  split <;> simp_all [show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]
theorem foundExact (t a w b:M):at2 foundPR t (key a w b)=O↔∃i:M,i≤ₚt∧iter i a w=b:=by
  unfold foundPR at2
  simp only [chooseE,twoE,incE,Equations.proj,constE,Equations.zero]
  change cond (at2 (every missTest) (S t) (key a w b)) O Z=O↔_
  have no:at2 (every missTest) (S t) (key a w b)=O↔∀i:M,i≤ₚt→iter i a w≠b:=by
    rw [everyIff]
    simp only [missExact]
    exact ⟨fun h i hi=>h i (leSucc hi),fun h i hi=>h i (lePred hi)⟩
  by_cases h:∃ i:M,i≤ₚt∧iter i a w=b
  · have nz:at2 (every missTest) (S t) (key a w b)≠O:=by
      intro eq;obtain ⟨i,hi,x⟩:=h;exact (no.mp eq i hi) x
    by_cases z:at2 (every missTest) (S t) (key a w b)=Z
    · rw [z,condZ];simp [h]
    · -- every is a literal boolean
      have ee:at2 (every missTest) (S t) (key a w b)=O:=by
        unfold at2 every
        simp only [chooseE,twoE,Equations.proj,constE,Equations.zero]
        change cond (at2 (scan missTest) (S t) (key a w b)) O Z=O
        by_cases zz:at2 (scan missTest) (S t) (key a w b)=Z
        · rw [zz,condZ]
        · have e:=z;unfold at2 every at e;simp only [chooseE,twoE,Equations.proj,constE,Equations.zero] at e
          change cond (at2 (scan missTest) (S t) (key a w b)) O Z≠Z at e
          exact False.elim (e (condNZ zz O Z))
      exact False.elim (nz ee)
  · have eq:at2 (every missTest) (S t) (key a w b)=O:=no.mpr (fun i hi e=>h ⟨i,hi,e⟩)
    rw [eq,condNZ (show (O:M)≠Z from Equations.nz _)]
    simp [h,show (Z:M)≠(O:M) from fun h=>Equations.nz _ h.symm]

def fundCheck :PR 2:=
  let a:=one first (.proj 0)
  let t:=one first (one second (.proj 0))
  let w:=one second (one second (.proj 0))
  let m:=PR.proj (1:Fin 2)
  eqIf (leBit t (one widthCode w)) (constant 1)
    (eqIf (three baseOKPR t w m) (constant 1)
      (chooseZero (three iterPR t a w)
        (two foundPR t (pair a (pair w (one second (two dataPR a m))))) (constant 1))
      (constant 1)) (constant 1)
def indexKey (a t w:M):M:=pairN a (pairN t w)
theorem fundCheckExact (a t w m:M):at2 fundCheck (indexKey a t w) m=O↔
    (t≤ₚwidth w→BaseOK t w m→iter t a w=Z→∃ i:M,i≤ₚt∧iter i a w=fundM a m) := by
  unfold fundCheck at2 indexKey
  let v:=push (pairN a (pairN t w)) (push m Fin.elim0)
  let ap:=one first (PR.proj (0:Fin 2))
  let tp:=one first (one second (PR.proj (0:Fin 2)))
  let wp:=one second (one second (PR.proj (0:Fin 2)))
  have ea:eval ap v=a:=by unfold ap;rw [oneE,Equations.proj,fE];exact fstPair _ _
  have et:eval tp v=t:=by unfold tp;simp only [oneE,Equations.proj,fE,gE];change F (G (pairN a (pairN t w)))=t;rw [sndPair,fstPair]
  have ew:eval wp v=w:=by unfold wp;simp only [oneE,Equations.proj,gE];change G (G (pairN a (pairN t w)))=w;rw [sndPair,sndPair]
  have le:eval (leBit tp (one widthCode wp)) v=O↔t≤ₚwidth w:=by
    rw [leBitExact,et]
    rw [oneE,ew];rfl
  have ba:eval (three baseOKPR tp wp (.proj 1)) v=O↔BaseOK t w m:=by rw [threeE,et,ew,Equations.proj];exact baseOKExact _ _ _
  have te:eval (three iterPR tp ap wp) v=iter t a w:=by rw [threeE,et,ea,ew];rfl
  have fo:eval (two foundPR tp (pair ap (pair wp (one second (two dataPR ap (.proj 1)))))) v=O↔∃i:M,i≤ₚt∧iter i a w=fundM a m:=by
    rw [twoE,et,pairE,pairE,ea,ew,oneE,twoE,ea,Equations.proj,gE]
    exact foundExact _ _ _ _
  change eval (eqIf _ _ _ _) v=O↔_
  rw [eqIfE',constE]
  by_cases h:t≤ₚwidth w
  · rw [ite_eq_left (show eval (leBit tp (one widthCode wp)) v=lit 1 from le.mpr h),eqIfE',constE]
    by_cases hb:BaseOK t w m
    · rw [ite_eq_left (show eval (three baseOKPR tp wp (.proj 1)) v=lit 1 from ba.mpr hb),chooseE,te]
      by_cases hz:iter t a w=Z
      · rw [hz,condZ,fo];simp [h,hb,hz]
      · rw [condNZ hz,constE];simp [h,hb,hz];rfl
    · rw [ite_eq_right (show eval (three baseOKPR tp wp (.proj 1)) v≠lit 1 from fun e=>hb (ba.mp e))];simp [h,hb];rfl
  · rw [ite_eq_right (show eval (leBit tp (one widthCode wp)) v≠lit 1 from fun e=>h (le.mp e))];simp [h];rfl
private theorem smallerKey (a b t w u:M)(h:b<ₚa)(le:u≤ₚw):indexKey b t u<ₚindexKey a t w := by
  unfold indexKey
  rcases ltOrEq le with lt|eq
  · have ee:pairN t u<ₚpairN t w:=by
      unfold pairN
      have sum:=leAddLeft t (leTrans (leStep _) lt)
      change S (tri (t⊕ₚu)⊕ₚu)≤ₚtri (t⊕ₚw)⊕ₚw
      rw [←addS]
      exact leTrans (leAddRight (triMono sum) (S u)) (leAddLeft _ lt)
    exact pairStrictBoth _ _ _ _ h ee
  · rw [eq];exact pairStrictLeft _ _ _ h

theorem fundReach (a t w m:M)(ht:t≤ₚwidth w)(base:BaseOK t w m)(term:iter t a w=Z):
    let i:=hitWithin t a w (fundM a m)
    i≤ₚt∧iter i a w=fundM a m := by
  have all:∀ q:M,at2 fundCheck q m=O:=by
    apply strongBool
    intro q ih
    let a:=F q;let t:=F (G q);let w:=G (G q)
    have eq:indexKey a t w=q:=by unfold indexKey a t w;rw [decodePair,decodePair]
    rw [←eq]
    apply (fundCheckExact _ _ _ _).mpr
    intro ht base term
    rcases splitWord a with az|⟨e,r,ac⟩
    · exact ⟨Z,leZ _,by rw [iterZero,az,fundZero]⟩
    · have live:a≠Z:=by rw [ac];exact Equations.nz _
      by_cases rz:r=Z
      · have ae:a=consN e Z:=by rw [ac,rz]
        by_cases ez:e=Z
        · exact ⟨t,leR _,by rw [ae,ez,fundOneParam];rw [ae,ez] at term;exact term⟩
        · by_cases sn:succM e m=Z
          · have tm:iter t (consN e Z) w=Z:=ae ▸ term
            have h:=terminalProjection t e w tm
            let W:=projection t e w
            have Ww:W≤ₚw:=projectionBound _ _ _ ht
            have bound:t≤ₚwidth W:=by rw [show width W=t from projectionWidth _ _ _];exact leR _
            have bb:=baseProjection t e w m base
            obtain ⟨j,hj,jEq⟩:=(fundCheckExact e t W m).mp (ih _ (eq ▸ smallerKey a e t w W (ac ▸ consHeadGrows e r) Ww)) bound bb h
            obtain ⟨i,hi,he⟩:=singletonLift t j e (fundM e m) w hj tm jEq
            exact ⟨i,hi,by rw [ae,he,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,sn,ite_eq_left (show (Z:M)=Z from rfl)]⟩
          · obtain ⟨i,hi,nz,bn,step⟩:=firstActive t a w m base live term
            let n:=P (slot i w)
            let u:=t⊖ₚS i
            let v:=drop (S i) w
            have indep:=fundParameterIndependent e m n
            have sn':succM e n≠Z:=fun z=>sn (indep.1.trans z)
            have em:fundM e m=fundM e n:=indep.2 sn
            have fm:fundM a m=copiesM (S m) (fundM e n) Z:=by
              rw [ae,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,ite_eq_right sn,em]
            have fn:fundM a n=copiesM (S n) (fundM e n) Z:=by
              rw [ae,fundCons,ite_eq_left (show (Z:M)=Z from rfl),ite_eq_right ez,ite_eq_right sn']
            let p:=copiesM (S m) (fundM e n) Z
            let tail:=copiesM (n⊖ₚm) (fundM e n) Z
            have sum:m⊕ₚ(n⊖ₚm)=n:=invSub _ _ bn
            have ap:appendM p tail=copiesM (S n) (fundM e n) Z:=by dsimp [p,tail];rw [appendCopiesSelf,addComm,addSucc,sum]
            have et:S i⊕ₚu=t:=invSub _ _ hi
            have tm:iter u (appendM p tail) v=Z:=by
              rw [ap,←fn,←step]
              change iter u (iter (S i) a w) (drop (S i) w)=Z
              rw [←iterDrop,et];exact term
            have rest:=terminalAppendSuffix u p tail v tm
            obtain ⟨j,hj,he⟩:=prefixReceipt u tail Z p v rest
            refine ⟨S i⊕ₚj,by rw [←et];exact leAddLeft _ hj,?_⟩
            rw [iterDrop,step,fn,←ap]
            change iter j (appendM p tail) v=_
            rw [he,appendRightZero,fm]
      · have app:appendM (consN e Z) r=a:=by rw [appendCons,appendZero,ac]
        have tr:iter t r w=Z:=terminalAppendSuffix t _ _ w (app.symm ▸ term)
        obtain ⟨i,hi,h⟩:=(fundCheckExact r t w m).mp (ih _ (eq ▸ smallerKey a r t w w (ac ▸ consGrows e r) (leR _))) ht base tr
        obtain ⟨j,hj,he⟩:=prefixReceipt i r (fundM r m) (consN e Z) w h
        exact ⟨j,leTrans hj hi,by rw [←app,he,appendCons,appendZero,appendCons,appendZero,fundCons,ite_eq_right rz]⟩
  obtain ⟨i,hi,h⟩:=(fundCheckExact a t w m).mp (all _) ht base term
  exact (hitWithinExact _ _ _ _ _ hi h).1 |> fun h1=>⟨h1,(hitWithinExact _ _ _ _ _ hi h).2.1⟩
#print axioms fundReach
end Aperture.PRA.LiteralDiagonal.Model.DynamicFund
