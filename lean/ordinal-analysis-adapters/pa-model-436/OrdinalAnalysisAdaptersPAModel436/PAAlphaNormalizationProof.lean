import OrdinalAnalysisAdaptersPAModel436.PAAlphaProofCourse

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] termHeightPR formHeightPR termSubPR formSubPR safePR varPR freePR alphaRawPR alphaProofPR checkedPR

theorem alphaAtomAccepted (k : Nat) (a b o : M) (hk:k=0 ∨ k=1)
    (hv : at1 formHeightPR (pairN (lit k) (pairN a b))≠Z) :
    AlphaAccepted (pairN (lit k) (pairN a b)) o := by
  let v := pRow alphaProofStep (pairN (lit k) (pairN a b)) o
  have hp : VForm (eval (oldForm pI) v) := by
    rw [oldEval,canonFValid,show eval pI v=pairN (lit k) (pairN a b) from rowI _ _ _]
    exact hv
  have h := identityCodeValid (oldForm pI) v hp
  rw [impEval,oldEval,show eval pI v=pairN (lit k) (pairN a b) from rowI _ _ _,sndPair] at h
  unfold AlphaAccepted
  rw [alphaProofAtomEq _ _ _ _ hk,alphaAtom _ _ _ _ hk,alphaProofAtom,pairE,fstPair,sndPair]
  exact ⟨h,h⟩

theorem alphaImpAccepted (a b o : M)
    (ha : at1 formHeightPR a≠Z) (hb : at1 formHeightPR b≠Z)
    (ia : AlphaAccepted a o) (ib : AlphaAccepted b o) :
    AlphaAccepted (pairN (lit 3) (pairN a b)) o := by
  let v := pRow alphaProofStep (pairN (lit 3) (pairN a b)) o
  have la : eval pL v=a := rowPL _ _ _ _ _
  have rb : eval pR v=b := rowPR _ _ _ _ _
  have oo : eval pParam v=o := rowParam _ _ _
  have lp : eval (pLook pL) v=at2 alphaProofPR a o := by rw [alphaProofPR]; exact paramLookL alphaProofStep (lit 3) a b o (litNZ 3 (by decide))
  have rp : eval (pLook pR) v=at2 alphaProofPR b o := by rw [alphaProofPR]; exact paramLookR alphaProofStep (lit 3) a b o (litNZ 3 (by decide))
  let p := oldForm pL
  let q := oldForm pR
  let p' := newForm pL
  let q' := newForm pR
  have ep : eval p v=canonFN a := by unfold p; rw [oldEval,la]
  have eq : eval q v=canonFN b := by unfold q; rw [oldEval,rb]
  have ep' : eval p' v=canonFN (at2 alphaRawPR a o) := by unfold p'; rw [newEval,la,oo]
  have eq' : eval q' v=canonFN (at2 alphaRawPR b o) := by unfold q'; rw [newEval,rb,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact hb
  have hp' : VForm (eval p' v) := by rw [ep',canonFValid];exact alphaValidRaw o a ha
  have hq' : VForm (eval q' v) := by rw [eq',canonFValid];exact alphaValidRaw o b hb
  have af : VProof (eval (forwardAt pL) v) (eval (mkImp p p') v) := by
    rw [forwardAt,oneE,fE,lp,impEval,ep,ep',sndPair,sndPair];exact ia.1
  have ar : VProof (eval (backwardAt pL) v) (eval (mkImp p' p) v) := by
    rw [backwardAt,oneE,gE,lp,impEval,ep,ep',sndPair,sndPair];exact ia.2
  have bf : VProof (eval (forwardAt pR) v) (eval (mkImp q q') v) := by
    rw [forwardAt,oneE,fE,rp,impEval,eq,eq',sndPair,sndPair];exact ib.1
  have br : VProof (eval (backwardAt pR) v) (eval (mkImp q' q) v) := by
    rw [backwardAt,oneE,gE,rp,impEval,eq,eq',sndPair,sndPair];exact ib.2
  have h1 := impCongrValid p p' q q' _ _ v hp hp' hq hq' ar bf
  have h2 := impCongrValid p' p q' q _ _ v hp' hp hq' hq af br
  simp only [impEval,ep,ep',eq,eq',sndPair] at h1 h2
  unfold AlphaAccepted
  rw [alphaProofImpEq,alphaImp,alphaProofImp,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem alphaNegAccepted (a o : M) (ha : at1 formHeightPR a≠Z)
    (ia : AlphaAccepted a o) : AlphaAccepted (pairN (lit 4) a) o := by
  let v := pRow alphaProofStep (pairN (lit 4) a) o
  have la : eval pA v=a := rowPA alphaProofStep (lit 4) a o
  have oo : eval pParam v=o := rowParam _ _ _
  have lp : eval (pLook pA) v=at2 alphaProofPR a o := by rw [alphaProofPR]; exact paramLookA alphaProofStep (lit 4) a o (litNZ 4 (by decide))
  let p := oldForm pA
  let q := newForm pA
  have ep : eval p v=canonFN a := by unfold p; rw [oldEval,la]
  have eq : eval q v=canonFN (at2 alphaRawPR a o) := by unfold q; rw [newEval,la,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact alphaValidRaw o a ha
  have af : VProof (eval (forwardAt pA) v) (eval (mkImp p q) v) := by
    rw [forwardAt,oneE,fE,lp,impEval,ep,eq,sndPair,sndPair];exact ia.1
  have ar : VProof (eval (backwardAt pA) v) (eval (mkImp q p) v) := by
    rw [backwardAt,oneE,gE,lp,impEval,ep,eq,sndPair,sndPair];exact ia.2
  have h1 := negCongrValid q p _ v hq hp ar
  have h2 := negCongrValid p q _ v hp hq af
  simp only [impEval,negEval,ep,eq,sndPair] at h1 h2
  unfold AlphaAccepted
  rw [alphaProofNegEq,alphaNeg,alphaProofNeg,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem alphaAllAccepted (x a o : M) (ha : at1 formHeightPR a≠Z)
    (hx : x<ₚo) (ho : a<ₚo) (ia : AlphaAccepted a o) :
    AlphaAccepted (pairN (lit 5) (pairN x a)) o := by
  let n := pairN (lit 5) (pairN x a)
  let v := pRow alphaProofStep n o
  have la : eval pL v=x := rowPL _ _ _ _ _
  have rb : eval pR v=a := rowPR _ _ _ _ _
  have oo : eval pParam v=o := rowParam _ _ _
  have rp : eval (pLook pR) v=at2 alphaProofPR a o := by rw [alphaProofPR]; exact paramLookR alphaProofStep (lit 5) x a o (litNZ 5 (by decide))
  let y := o⊕ₚat1 formHeightPR n
  have ey : eval alphaName v=y := alphaNameEval _ _ _
  have hn : at1 formHeightPR n≠Z := by unfold n; rw [formAll];exact (uPos _).mpr ha
  have hy : o<ₚy := nameAbove _ _ hn
  have hxy : x≠y := ltNe (leTrans hx (leTrans (leStep _) hy))
  have hy' : o⊕ₚat1 formHeightPR a<ₚy := by
    apply ltAddLeft
    unfold n; rw [formAll]
    exact uHeight _ ha
  let p := oldForm pR
  let q := newForm pR
  have ep : eval p v=canonFN a := by unfold p; rw [oldEval,rb]
  have eq : eval q v=canonFN (at2 alphaRawPR a o) := by unfold q; rw [newEval,rb,oo]
  have hp : VForm (eval p v) := by rw [ep,canonFValid];exact ha
  have hq : VForm (eval q v) := by rw [eq,canonFValid];exact alphaValidRaw o a ha
  have af : VProof (eval (forwardAt pR) v) (eval (mkImp p q) v) := by
    rw [forwardAt,oneE,fE,rp,impEval,ep,eq,sndPair,sndPair];exact ia.1
  have ar : VProof (eval (backwardAt pR) v) (eval (mkImp q p) v) := by
    rw [backwardAt,oneE,gE,rp,impEval,ep,eq,sndPair,sndPair];exact ia.2
  have hf : at2 freePR (G (eval q v)) (eval alphaName v)=Z := by
    rw [eq,sndPair,ey]
    exact alphaFreeHigh o y (leTrans (leStep _) hy) a ho ha
  have hs : at2 safePR (G (eval q v)) (pairN (eval pL v) (G (eval (mkVar alphaName) v)))≠Z := by
    rw [eq,sndPair,rawVar,la,ey]
    change at2 safePR (at2 alphaRawPR a o) (pairN x (pairN Z y))≠Z
    rw [alphaSafeOutside o x y a ha (Or.inr hy')]
    exact Equations.nz _
  have ht : at2 safePR (G (eval q v)) (pairN (eval alphaName v) (G (eval (mkVar pL) v)))≠Z := by
    rw [eq,sndPair,rawVar,la,ey]
    change at2 safePR (at2 alphaRawPR a o) (pairN y (pairN Z x))≠Z
    rw [alphaSafeOutside o y x a ha (Or.inl (leTrans (leStep _) hx))]
    exact Equations.nz _
  obtain ⟨al,alr⟩ := alphaGuardedBoth pL alphaName q v hq hf hs (by rw [la,ey];exact hxy) ht
  have hvA := validAll pL p v hp
  have hvB := validAll pL q v hq
  have hvC := validAll alphaName (mkSubst q pL (mkVar alphaName)) v (validSubst q pL _ v hq (validVar _ v))
  have h1 := impChainValid _ _ _ _ _ v hvA hvB hvC (allLiftValid pL p q _ v hp hq af) al
  have h2 := impChainValid _ _ _ _ _ v hvC hvB hvA alr (allLiftValid pL q p _ v hq hp ar)
  simp only [impEval,allEval,rawSubst,rawVar,ep,eq,sndPair,la,ey] at h1 h2
  unfold AlphaAccepted
  rw [alphaProofAllEq,alphaAll,alphaProofAll,pairE,fstPair,sndPair]
  exact ⟨h1,h2⟩

theorem alphaAccepted (o : M) : ∀ n : M, n<ₚo → at1 formHeightPR n≠Z → AlphaAccepted n o := by
  refine strongQF (fun n : M=>n<ₚo → at1 formHeightPR n≠Z → AlphaAccepted n o)
    (by unfold AlphaAccepted VProof LTh LEq; pra_matrix) ?_
  intro n ih hn hv
  let k := F n
  let a := G n
  let b := F a
  let c := G a
  have hp : pairN k a=n := decodePair _
  have hd : pairN b c=a := decodePair _
  by_cases h0 : k=Z
  · rw [←hp,h0,←hd] at hv ⊢
    exact alphaAtomAccepted 0 b c o (Or.inl rfl) hv
  by_cases h1 : k=lit 1
  · rw [←hp,h1,←hd] at hv ⊢
    exact alphaAtomAccepted 1 b c o (Or.inr rfl) hv
  by_cases h3 : k=lit 3
  · have hb : b<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←hp,h3,←hd,formImp] at hv
    obtain ⟨hvb,hvc⟩ := (bPos _ _).mp hv
    rw [←hp,h3,←hd]
    exact alphaImpAccepted b c o hvb hvc
      (ih b hb (leTrans hb (leTrans (leStep _) hn)) hvb) (ih c hc (leTrans hc (leTrans (leStep _) hn)) hvc)
  by_cases h4 : k=lit 4
  · have ha : a<ₚ n := by rw [←hp];exact rightStrict _ _ h0
    rw [←hp,h4,formNeg] at hv
    have hva := (uPos _).mp hv
    rw [←hp,h4]
    exact alphaNegAccepted a o hva (ih a ha (leTrans ha (leTrans (leStep _) hn)) hva)
  by_cases h5 : k=lit 5
  · have hc : c<ₚ n := by rw [←hp,←hd];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have hbo : b<ₚo := ltOfLELT (by rw [←hp,←hd];exact leftNestedLE _ _ _) hn
    rw [←hp,h5,←hd,formAll] at hv
    have hvc := (uPos _).mp hv
    have hco := leTrans hc (leTrans (leStep _) hn)
    rw [←hp,h5,←hd]
    exact alphaAllAccepted b c o hvc hbo hco (ih c hc hco hvc)
  exact False.elim (hv (hp ▸ formOther k a h0 h1 h3 h4 h5))

#print axioms alphaAccepted
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
