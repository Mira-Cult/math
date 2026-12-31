import L2Logic.PRRecFrameFunctional

/-! Base and successor proof of the literal two-trace agreement
invariant. Uses beta uniqueness and actual functional base/step graph
hypotheses, with all witnesses opened in the source calculus. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure AgreementScope (F : RecFrame) (A : AgreementData) : Prop where
  b : F.Clean A.b
  c : F.Clean A.c
  b' : F.Clean A.b'
  c' : F.Clean A.c'
  k : F.SlotClean A.k
  r : F.WitnessClean (.var A.r)
  s : F.WitnessClean (.var A.s)

theorem agreeBase {F : RecFrame} {A : AgreementData} (ready : F.Ready) (ar : A.Ready)
    (sc : AgreementScope F A) (fn : FrameFunctional T F)
    (fr : ∀ p∈Γ,A.r∉p.freeNumVars) (fs : ∀ p∈Γ,A.s∉p.freeNumVars)
    (st : StateProof T Γ F A.b A.c A.k) (st' : StateProof T Γ F A.b' A.c' A.k) :
    D T Γ (A.invariant .zero) := by
  apply A.introAgreement ar (by simp [Term.vars]) (by simp [Term.vars]) fr fs
  let Δ:=Γ++[.lt .zero (.succ A.k)]++[betaL2 A.b A.c .zero (.var A.r)]++
    [betaL2 A.b' A.c' .zero (.var A.s)]
  have ext : ∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  have h1 := weaken (Δ:=Δ) st.init ext
  have h2 := weaken (Δ:=Δ) st'.init ext
  have d1 : D T Δ (betaL2 A.b A.c .zero (.var A.r)):=hyp (by simp [Δ])
  have d2 : D T Δ (betaL2 A.b' A.c' .zero (.var A.s)):=hyp (by simp [Δ])
  apply withInit ready sc.b sc.c h1 []
  intro u _ hu betaU baseU
  let E:=Δ++[F.initAt A.b A.c (.var u)]
  apply withInit ready sc.b' sc.c' (weaken (Δ:=E) h2 (fun f h=>List.mem_append_left _ h)) []
  intro v _ hv betaV baseV
  let Φ:=E++[F.initAt A.b' A.c' (.var v)]
  have ext1 : ∀ p∈Δ,p∈Φ:=fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  have ext2 : ∀ p∈E,p∈Φ:=fun p h=>List.mem_append_left _ h
  have same := fn.initial Φ (.var u) (.var v) hu hv (weaken baseU ext2) baseV
  have left := betaValueEq (no11 sc.b) (no11 sc.c) (by simp [Term.vars]) (no11 sc.r.1) (no11 hu.1)
    (weaken d1 ext1) (weaken betaU ext2)
  have right := betaValueEq (no11 sc.b') (no11 sc.c') (by simp [Term.vars]) (no11 hv.1) (no11 sc.s.1)
    betaV (weaken d2 ext1)
  exact eqTrans (eqTrans left same) right

theorem agreeStep {F : RecFrame} {A : AgreementData} (ready : F.Ready) (ar : A.Ready)
    (sc : AgreementScope F A) (fn : FrameFunctional T F) {i : Term}
    (hi : F.WitnessClean i) (ri : A.r∉i.vars) (si : A.s∉i.vars)
    (fr : ∀ p∈Γ,A.r∉p.freeNumVars) (fs : ∀ p∈Γ,A.s∉p.freeNumVars)
    (st : StateProof T Γ F A.b A.c A.k) (st' : StateProof T Γ F A.b' A.c' A.k)
    (prev : D T Γ (A.invariant i)) :
    D T Γ (A.invariant (.succ i)) := by
  apply A.introAgreement (i:=.succ i) ar ri si fr fs
  let Δ:=Γ++[.lt (.succ i) (.succ A.k)]++[betaL2 A.b A.c (.succ i) (.var A.r)]++
    [betaL2 A.b' A.c' (.succ i) (.var A.s)]
  let H:=under T Δ
  have guard : D T Δ (.lt (.succ i) (.succ A.k)):=hyp (by simp [Δ])
  have lt : D T Δ (.lt i A.k):=H.mp (H.iff_mp (lift (succLtSucc i A.k))) guard
  have ext : ∀ p∈Γ,p∈Δ:=fun p hp=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  have mv := movesAt (slotI sc.k) hi (weaken st.moves ext) lt
  have mv' := movesAt (slotI sc.k) hi (weaken st'.moves ext) lt
  have d1 : D T Δ (betaL2 A.b A.c (.succ i) (.var A.r)):=hyp (by simp [Δ])
  have d2 : D T Δ (betaL2 A.b' A.c' (.succ i) (.var A.s)):=hyp (by simp [Δ])
  apply withMove ready sc.b sc.c hi mv [A.r,A.s]
  intro u v fu _ hu hv betaU betaV stepUV
  let E:=Δ++[F.moveInner A.b A.c i (.var u)]++[F.openedMove A.b A.c i (.var u) (.var v)]
  have extE : ∀ p∈Δ,p∈E:=fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  apply withMove ready sc.b' sc.c' hi (weaken (Δ:=E) mv' extE) [A.r,A.s]
  intro u' v' _ _ hu' hv' betaU' betaV' stepUV'
  let Φ:=E++[F.moveInner A.b' A.c' i (.var u')]++[F.openedMove A.b' A.c' i (.var u') (.var v')]
  have ext1 : ∀ p∈E,p∈Φ:=fun p h=>List.mem_append_left _ (List.mem_append_left _ h)
  have ext2 : ∀ p∈Δ,p∈Φ:=fun p h=>ext1 p (extE p h)
  have eq := A.atIndex ar ri si (no11 hu.1) (no11 hu'.1)
    (by
      intro mem
      have e : A.s=u:=by simpa [Term.vars] using mem
      exact fu (by simp [e]))
    (weaken prev (fun p h=>ext2 p (ext p h))) (ltSuccRight (weaken lt ext2))
    (weaken betaU ext1) betaU'
  have same := fn.step Φ i (.var u) (.var u') (.var v) (.var v') hi hu hu' hv hv' eq (weaken stepUV ext1) stepUV'
  have left := betaValueEq (i:=.succ i) (no11 sc.b) (no11 sc.c) (no11 hi.1) (no11 sc.r.1) (no11 hv.1)
    (weaken d1 ext2) (weaken betaV ext1)
  have right := betaValueEq (i:=.succ i) (no11 sc.b') (no11 sc.c') (no11 hi.1) (no11 hv'.1) (no11 sc.s.1)
    betaV' (weaken d2 ext2)
  exact eqTrans (eqTrans left same) right

#print axioms agreeBase
#print axioms agreeStep
end L2Logic.ACA0.Context.RecFrame
