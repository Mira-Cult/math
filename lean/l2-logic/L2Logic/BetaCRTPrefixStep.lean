import L2Logic.BetaCRTFresh
import L2Logic.BetaCRTInverseOps
import L2Logic.BetaCRTBase

/-! Literal preservation of all old beta rows and addition of the new
row by the proved modular promotion. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ Δ : List L2.Form}

def No11Ctx (Γ : List L2.Form) : Prop := ∀ f∈Γ,11∉f.freeNumVars

theorem no11Append {Γ : List L2.Form} {p : L2.Form} (h : No11Ctx Γ) (k : 11∉p.freeNumVars) :
    No11Ctx (Γ++[p]) := by
  intro f hf
  rcases List.mem_append.mp hf with e|e
  · exact h _ e
  · have ef : f=p:=by simpa using e
    subst f; exact k

theorem residueNo11 {F : CRTData} (ready : F.Ready) {i r : Term} (hi : F.IndexClean i) (hr : F.Clean r) :
    11∉(F.residueAt i r).freeNumVars := by
  obtain ⟨big,hb,hc,hn,hw,hC⟩:=ready
  simp [residueAt,residue,L2.Form.or,L2.Form.and,L2.Form.freeNumVars,index11 ⟨big,hb,hc,hn,hw,hC⟩ hi,
    no11 hn,no11 hw,no11 hr,betaFresh11 _ _ _ _ (no11 hb) (no11 hc) (index11 ⟨big,hb,hc,hn,hw,hC⟩ hi) (no11 hr)]

theorem rowBodyNo11 {F : CRTData} (ready : F.Ready) {A i r : Term} (ha : F.Clean A) (hi : F.IndexClean i) (hr : F.Clean r) :
    11∉(F.bodyRow A i r).freeNumVars := by
  simp [bodyRow,L2.Form.and,L2.Form.freeNumVars,residueNo11 ready hi hr,
    betaFresh11 _ _ _ _ (no11 ha) (no11 ready.2.2.2.2.2) (index11 ready hi) (no11 hr)]

theorem modIndexNo11 {F : CRTData} (ready : F.Ready) {i : Term} (hi : F.IndexClean i) :
    11∉(F.modulusAt i).vars := by
  simp [modulusAt,betaMod,betaProduct,Term.vars,Term.num,index11 ready hi,no11 ready.2.2.2.2.2]

theorem cleanPromote {F : CRTData} (ready : F.Ready) {A P X r k : Term}
    (hA : F.Clean A) (hP : F.Clean P) (hX : F.Clean X) (hr : F.Clean r) (hk : F.Clean k) :
    F.Clean (promoteSolution A P X r (betaProduct F.C k)) :=
  cleanAdd hA (cleanMul (cleanMul hP hX) (cleanAdd hr
    (cleanMul (cleanMul (cleanAdd hk (cleanNum 1)) ready.2.2.2.2.2) hA)))

theorem rowRewriteIndex {F : CRTData} (ready : F.Ready) {A i j : Term} (_ha : F.Clean A)
    (hi : F.IndexClean i) (hj : F.IndexClean j) (e : D T Γ (.eq i j))
    (d : D T Γ (F.row A i)) : D T Γ (F.row A j) := by
  let vars:=F.names++F.b.vars++F.c.vars++F.n.vars++F.w.vars++F.C.vars++A.vars
  let x:=freshVar vars
  have h : x∉vars := freshVar_not_mem vars
  have hx11 : x≠11:=by intro e'; exact h (by simp [vars,names,e'])
  have hxR : x≠F.rName:=by intro e'; exact h (by simp [vars,names,e'])
  have hb : x∉F.b.vars:=fun e=>h (by simp [vars,e])
  have hc : x∉F.c.vars:=fun e=>h (by simp [vars,e])
  have hn : x∉F.n.vars:=fun e=>h (by simp [vars,e])
  have hw : x∉F.w.vars:=fun e=>h (by simp [vars,e])
  have hC : x∉F.C.vars:=fun e=>h (by simp [vars,e])
  have hA : x∉A.vars:=fun e=>h (by simp [vars,e])
  let p:=F.row A (.var x)
  have sub (v : Term) : p.subst0 x v=F.row A v := by
    simp [p,row,bodyRow,residueAt,residue,L2.Form.ex0,L2.Form.and,L2.Form.or,L2.Form.subst0,
      betaSubst _ _ _ _ _ _ hx11,Term.subst,Ne.symm hxR,term_subst_of_not_mem F.b _ _ hb,
      term_subst_of_not_mem F.c _ _ hc,term_subst_of_not_mem F.n _ _ hn,term_subst_of_not_mem F.w _ _ hw,
      term_subst_of_not_mem F.C _ _ hC,term_subst_of_not_mem A _ _ hA]
  have safe (v : Term) (hv : F.IndexClean v) : SafeSubst0 x v p := by
    simp [p,row,bodyRow,residueAt,residue,L2.Form.ex0,L2.Form.and,L2.Form.or,SafeSubst0,indexR hv,
      betaSafe _ _ _ _ _ _ (index11 ready hv)]
  have s : D T Γ (.imp (.eq i j) (.imp (p.subst0 x i) (p.subst0 x j))) :=
    lift (.ax (.eqSubst x i j p (safe _ hi) (safe _ hj)))
  rw [sub,sub] at s
  exact mp (mp s e) d

theorem promotePrefix {F : CRTData} (ready : F.Ready) {A P X r k : Term}
    (hA : F.Clean A) (hP : F.Clean P) (hX : F.Clean X) (hr : F.Clean r) (hk : F.Clean k)
    (fresh : F.ContextClean Γ) (st : StateProof T Γ F A P k)
    (res : D T Γ (F.residueAt k r)) (rBound : D T Γ (.lt r (F.modulusAt k)))
    (inv : Congruence T Γ (F.modulusAt k) (.mul P X) (.num 1)) :
    D T Γ (F.prefixState (promoteSolution A P X r (betaProduct F.C k)) (.succ k)) := by
  let B:=promoteSolution A P X r (betaProduct F.C k)
  have hB : F.Clean B:=cleanPromote ready hA hP hX hr hk
  have hC:=ready.2.2.2.2.2
  let M:=F.modulusAt k
  let i:=Term.var F.iName
  have hi : F.IndexClean i:=indexSelf F
  have correct : Congruence T Γ M B r :=
    (promoteCorrect (A:=A) (r:=r) (inv.changeMod (betaModEq F.C k))).changeMod (eqSymm (betaModEq F.C k))
  have betaNew : D T Γ (betaL2 B F.C k r) :=
    betaFromCong (no11 hB) (no11 hC) (no11 hk) (no11 hr) (contextNo11 fresh) correct rBound
  have newRow : D T Γ (F.row B k) :=
    rowIntro ready hB (indexOfClean hk) (no11 hr) ((under T Γ).and_intro res betaNew)
  apply gen0
  · apply introImp
    let le:=L2.Form.lt i (.succ k)
    let Δ:=Γ++[le]
    let H:=under T Δ
    let old:=L2.Form.lt i k
    let equal:=L2.Form.eq i k
    let goal:=F.row B i
    have hl : D T Δ le:=hyp (by simp [Δ])
    have cases : D T Δ (.or old equal) := H.mp (H.iff_mp (lift (.ax (.ltSucc i k)))) hl
    have left : D T Δ (.imp old goal) := by
      apply introImp
      let Δ':=Δ++[old]
      have hOld : D T Δ' old:=hyp (by simp [Δ'])
      have st':StateProof T Δ' F A P k := st.weaken (by
        intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf))
      have row := rowAt ready hA hk hi st'.pref hOld
      have div := divisorAt ready hP hk hi st'.mult hOld
      have fr : No11Ctx Δ' := no11Append (no11Append (contextNo11 fresh)
        (by simp [le,L2.Form.freeNumVars,Term.vars,index11 ready hi,no11 hk]))
        (by simp [old,L2.Form.freeNumVars,index11 ready hi,no11 hk])
      apply withRow ready hA hi row []
      intro r0 _ hr0
      let rowBody:=F.bodyRow A i (.var r0)
      let D'':=Δ'++[rowBody]
      let K:=under T D''
      have hbody : D T D'' rowBody:=hyp (by simp [D''])
      have hres : D T D'' (F.residueAt i (.var r0)) := K.mp (K.and_left _ _) hbody
      have hbeta : D T D'' (betaL2 A F.C i (.var r0)) := K.mp (K.and_right _ _) hbody
      have hdiv : D T D'' (F.multipleAt P i):=weaken div (fun f hf=>List.mem_append_left _ hf)
      have fr' : No11Ctx D'' := no11Append fr (rowBodyNo11 ready hA hi hr0)
      apply withMultiple ready hP hi hdiv []
      intro l _ hlc
      let E:=L2.Form.eq P (.mul (F.modulusAt i) (.var l))
      let D3:=D''++[E]
      have he : D T D3 E:=hyp (by simp [D3])
      let cong : Congruence T D3 (F.modulusAt i) B A :=
        promotePreserves (A:=A) (inv:=X) (r:=r) (m0:=betaProduct F.C k) he
      have hbeta' := weaken (Δ:=D3) hbeta (fun f hf=>List.mem_append_left _ hf)
      have fr3 : No11Ctx D3 := no11Append fr' (by
        have hl11 : 11≠l := by simpa [Term.vars] using no11 hlc
        simp [E,L2.Form.freeNumVars,Term.vars,no11 hP,modIndexNo11 ready hi,hl11])
      apply withBetaCong (no11 hA) (no11 hC) (index11 ready hi) (no11 hr0) fr3 hbeta'
      intro q _ fq oldCong oldBound
      let Φ:=D3++[divBody A (.succ (betaProduct F.C i)) (.var q) (.var r0)]
      have fr4 : No11Ctx Φ := no11Append fr3 fq
      let promoted := (cong.weaken (Δ:=Φ) (fun f hf=>List.mem_append_left _ hf)).trans oldCong
      have br : D T Φ (betaL2 B F.C i (.var r0)) :=
        betaFromCong (no11 hB) (no11 hC) (index11 ready hi) (no11 hr0) fr4 promoted oldBound
      have rr : D T Φ (F.residueAt i (.var r0)) :=
        weaken hres (by intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf))
      exact rowIntro ready hB hi (no11 hr0) ((under T Φ).and_intro rr br)
    have right : D T Δ (.imp equal goal) := by
      apply introImp
      let Φ:=Δ++[equal]
      have e : D T Φ equal:=hyp (by simp [Φ])
      have rw0 : D T Φ (F.row B k):=weaken newRow (by
        intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf))
      exact rowRewriteIndex ready hB (indexOfClean hk) hi (eqSymm e) rw0
    exact H.mp (H.or_elim left right) cases
  · exact contextNoI fresh

#print axioms promotePrefix
end L2Logic.ACA0.Context.CRTData
