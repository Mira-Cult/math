import L2Logic.BetaCRTPrefixStep

/-! The product update preserves all earlier divisibilities and adds
the modulus of the current row. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.CRTData
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem modulusEq (F : CRTData) {i j : Term} (e : D T Γ (.eq i j)) :
    D T Γ (.eq (F.modulusAt i) (F.modulusAt j)) :=
  congrAddRight (.num 1) (congrMulLeft F.C (congrAddLeft (.num 1) e))

theorem promoteMultiples {F : CRTData} (ready : F.Ready) {P k : Term}
    (hP : F.Clean P) (hk : F.Clean k) (fresh : F.ContextClean Γ)
    (st : D T Γ (F.multiples P k)) :
    D T Γ (F.multiples (.mul P (F.modulusAt k)) (.succ k)) := by
  let Q:=Term.mul P (F.modulusAt k)
  have hQ : F.Clean Q:=cleanMul hP (modulusClean ready hk)
  let i:=Term.var F.iName
  have hi : F.IndexClean i:=indexSelf F
  apply gen0
  · apply introImp
    let le:=L2.Form.lt i (.succ k)
    let Δ:=Γ++[le]
    let H:=under T Δ
    let old:=L2.Form.lt i k
    let equal:=L2.Form.eq i k
    let goal:=F.multipleAt Q i
    have hl : D T Δ le:=hyp (by simp [Δ])
    have cases : D T Δ (.or old equal):=H.mp (H.iff_mp (lift (.ax (.ltSucc i k)))) hl
    have left : D T Δ (.imp old goal) := by
      apply introImp
      let E:=Δ++[old]
      have hOld : D T E old:=hyp (by simp [E])
      have st' := weaken (Δ:=E) st (fun f hf=>List.mem_append_left _ (List.mem_append_left _ hf))
      apply withMultiple ready hP hi (divisorAt ready hP hk hi st' hOld) []
      intro d _ _
      let eq := L2.Form.eq P (.mul (F.modulusAt i) (.var d))
      let Φ:=E++[eq]
      have e : D T Φ eq:=hyp (by simp [Φ])
      have v := eqTrans (congrMulLeft (F.modulusAt k) e) (lift (mulAssoc (F.modulusAt i) (.var d) (F.modulusAt k)))
      exact multipleIntro ready hQ hi v
    have right : D T Δ (.imp equal goal) := by
      apply introImp
      let E:=Δ++[equal]
      have e : D T E equal:=hyp (by simp [E])
      have v := eqTrans (lift (mulComm P (F.modulusAt k))) (congrMulLeft P (modulusEq F (eqSymm e)))
      exact multipleIntro ready hQ hi v
    exact H.mp (H.or_elim left right) cases
  · exact contextNoI fresh
#print axioms promoteMultiples
end L2Logic.ACA0.Context.CRTData
