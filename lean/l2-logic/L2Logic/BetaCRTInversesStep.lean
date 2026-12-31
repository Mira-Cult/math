import L2Logic.BetaCRTMultiplesStep

/-! Future inverses are preserved when a newly covered modulus is
multiplied into the accumulated product. Pairwise inverses use the
literal common-multiple formula, not an external number-theory axiom. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem greaterFromNotLtSucc {i k : Term} (h : D T Γ (.neg (.lt i (.succ k)))) :
    D T Γ (.lt k i) := by
  let H:=under T Γ
  let goal:=L2.Form.lt k i
  have eqCase : D T Γ (.imp (.eq i k) goal) := by
    apply introImp
    let Δ:=Γ++[.eq i k]
    let J:=under T Δ
    have e : D T Δ (.eq i k):=hyp (by simp [Δ])
    exact J.mp (J.mp (J.ex_falso _ _) (weaken h (fun f hf=>List.mem_append_left _ hf))) (ltSuccFromEq e)
  have ltCase : D T Γ (.imp (.lt i k) goal) := by
    apply introImp
    let Δ:=Γ++[.lt i k]
    let J:=under T Δ
    have e : D T Δ (.lt i k):=hyp (by simp [Δ])
    exact J.mp (J.mp (J.ex_falso _ _) (weaken h (fun f hf=>List.mem_append_left _ hf))) (ltSuccRight e)
  exact H.mp (H.or_elim eqCase (H.or_elim ltCase (by apply introImp; exact hyp (by simp)))) (lift (compareTotal i k))

theorem notLtFromNotLtSucc {i k : Term} (h : D T Γ (.neg (.lt i (.succ k)))) :
    D T Γ (.neg (.lt i k)) := by
  have imp : D T Γ (.imp (.lt i k) (.lt i (.succ k))) := by
    apply introImp
    exact ltSuccRight (hyp (by simp))
  exact (under T Γ).mp ((under T Γ).contrapos imp) h

theorem addOneEqSucc (a : Term) : D T Γ (.eq (.add a (.num 1)) (.succ a)) :=
  eqTrans (lift (.ax (.pa4 a .zero))) (congrSucc (lift (.ax (.pa3 a))))

theorem addOneLt {a b : Term} (h : D T Γ (.lt a b)) :
    D T Γ (.lt (.add a (.num 1)) (.add b (.num 1))) := by
  exact mp (ltRwRight _ (eqSymm (addOneEqSucc b)))
    (mp (ltRwLeft _ (eqSymm (addOneEqSucc a))) (ltSuccCongr h))

theorem indexKCommon {F : CRTData} (r : F.CommonReady) {i : Term} (h : F.IndexClean i) :
    F.kCommon∉i.vars := by
  apply h _ (by simp [names])
  unfold iName
  have := r.2.1
  omega

theorem indexJCommon {F : CRTData} (r : F.CommonReady) {i : Term} (h : F.IndexClean i) :
    F.jCommon∉i.vars := by
  apply h _ (by simp [names])
  unfold iName
  have := r.1
  omega

theorem inverseContextExt {F : CRTData} (P i X U V : Term) :
    ∀ f∈Γ,f∈F.invContext Γ P i X U V := by
  intro f hf
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf))

def inverseRecord (F : CRTData) (P i X U V : Term) :
    Congruence T (F.invContext Γ P i X U V) (F.modulusAt i) (.mul P X) (.num 1) :=
  ⟨U,V,hyp (by simp [invContext,invBody])⟩

theorem inverseProductLeftClean {F : CRTData} {m P Q x y : Term}
    (p : Congruence T Γ m (.mul P x) (.num 1))
    (q : Congruence T Γ m (.mul Q y) (.num 1))
    (hp : F.Clean p.left) (hq : F.Clean q.left) (hQ : F.Clean Q) (hy : F.Clean y) :
    F.Clean (inverseProduct p q).left := by
  intro n hn
  simp [inverseProduct,Congruence.ofEq,Congruence.trans,Congruence.mul,Congruence.mulLeft,
    Congruence.mulRight,Term.vars,Term.num,hp n hn,hq n hn,hQ n hn,hy n hn]

theorem promoteInverses {F : CRTData} (ready : F.Ready) (common : F.CommonReady) {P k : Term}
    (hP : F.Clean P) (hk : F.Clean k) (fresh : F.ContextClean Γ)
    (st : D T Γ (F.inverses P k))
    (hc : D T Γ (allMultiples F.jCommon F.kCommon (.succ F.n) F.C)) :
    D T Γ (F.inverses (.mul P (F.modulusAt k)) (.succ k)) := by
  let Q:=F.modulusAt k
  have hQ : F.Clean Q:=modulusClean ready hk
  let i:=Term.var F.iName
  have hi : F.IndexClean i:=indexSelf F
  have hC:=ready.2.2.2.2.2
  have hn:=ready.2.2.2.1
  apply gen0
  · apply introImp
    apply introImp
    let neg:=L2.Form.neg (.lt i (.succ k))
    let bound:=L2.Form.lt i (.succ F.n)
    let Δ:=Γ++[neg]++[bound]
    have hneg : D T Δ neg := hyp (by simp [Δ])
    have hbound : D T Δ bound := hyp (by simp [Δ])
    have hst := weaken (Δ:=Δ) st (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
    have hcomm := weaken (Δ:=Δ) hc (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
    have old := futureAt ready hP hk hi hst (notLtFromNotLtSucc hneg) hbound
    have gap := addOneLt (greaterFromNotLtSucc hneg)
    have bd : D T Δ (.lt (.add i (.num 1)) (.succ (.succ F.n))) :=
      mp (ltRwLeft _ (eqSymm (addOneEqSucc i))) (ltSuccCongr hbound)
    have fK : ∀ f∈Δ,F.kCommon∉f.freeNumVars := by
      intro f hf
      rcases List.mem_append.mp hf with he|he
      · rcases List.mem_append.mp he with he'|he'
        · exact fresh f he' _ (by simp [names])
        · have e : f=neg:=by simpa using he'
          subst f
          simp [neg,L2.Form.freeNumVars,Term.vars,indexKCommon common hi,noKCommon hk]
      · have e : f=bound:=by simpa using he
        subst f
        simp [bound,L2.Form.freeNumVars,Term.vars,indexKCommon common hi,noKCommon hn]
    have new : D T Δ (F.inverseAt Q i) := by
      apply inverseFromMultiples (j:=F.jCommon) (k:=F.kCommon) (N:=.succ F.n)
      · exact common.2.2
      · unfold xName uName; omega
      · unfold xName vName; omega
      · unfold uName vName; omega
      · exact noJCommon hn
      · exact noJCommon hC
      · simp [Term.vars,Term.num,noKCommon hk,indexKCommon common hi,noKCommon hC]
      · simp [Term.vars,Term.num,noX hk,indexX hi,noX hC]
      · have e : F.uName≠F.kCommon:=by unfold uName; have := common.2.1; omega
        simp [Term.vars,Term.num,noU hk,indexU hi,noU hC,e]
      · have e : F.vName≠F.kCommon:=by unfold vName; have := common.2.1; omega
        simp [Term.vars,Term.num,noV hk,indexV hi,noV hC,e]
      · exact fK
      · exact hcomm
      · exact gap
      · exact bd
    apply withInverse ready hP hi old []
    intro x u v _ _ _ hx hu hv
    let E:=F.invContext Δ P i (.var x) (.var u) (.var v)
    let p:=inverseRecord (T:=T) (Γ:=Δ) F P i (.var x) (.var u) (.var v)
    have new' := weaken (Δ:=E) new (inverseContextExt P i (.var x) (.var u) (.var v))
    apply withInverse ready hQ hi new' []
    intro y s t _ _ _ hy hs ht
    let Φ:=F.invContext E Q i (.var y) (.var s) (.var t)
    let p' : Congruence T Φ (F.modulusAt i) (.mul P (.var x)) (.num 1) :=
      ⟨p.left,p.right,weaken p.eq (inverseContextExt Q i (.var y) (.var s) (.var t))⟩
    let q:=inverseRecord (T:=T) (Γ:=E) F Q i (.var y) (.var s) (.var t)
    let result := inverseProduct p' q
    exact inverseAtIntro ready (cleanMul hP hQ) hi (cleanMul hx hy) result
      (noV (inverseProductLeftClean p' q hu hs hQ hy))
  · exact contextNoI fresh

#print axioms promoteInverses
end L2Logic.ACA0.Context.CRTData
