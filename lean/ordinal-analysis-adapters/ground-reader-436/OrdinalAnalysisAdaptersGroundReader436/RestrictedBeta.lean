import OrdinalAnalysisAdaptersGroundReader436.RestrictedArithmetic
import L2Logic.BetaUnique

/-!
# Uniqueness of the published β graph in the restricted calculus

Search terms · RCA₀ | Gödel beta | bounded quotient | remainder
uniqueness | additive distance | prenex Σ₁ induction

The outer induction in `ACA0.Context.compareTotal` quantifies over all
comparison partners. Instead, fix one partner and produce a single
witness to the distance, in either direction. The matrix has no
quantifiers. Then use the cancellation step of
`ACA0.Context.divisionLessImpossible` directly at that distance.
-/
set_option autoImplicit false
namespace L2Logic.RCA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {Γ : List L2.Form}

private theorem splitNat (t : Term) {g : L2.Form}
    (zero : D (Γ ++ [.eq t .zero]) g)
    (step : ∀ z : Nat, D (Γ ++ [.eq t (.succ (.var z))]) g) : D Γ g := by
  let z := freshVar (t.vars ++ Γ.flatMap L2.Form.freeNumVars ++ g.freeNumVars)
  have f := freshVar_not_mem (t.vars ++ Γ.flatMap L2.Form.freeNumVars ++ g.freeNumVars)
  change z ∉ _ at f
  simp only [List.mem_append, not_or] at f
  let e := L2.Form.eq t (.succ (.var z))
  have b : D (Γ ++ [.ex0 z e]) g := by
    apply ex0Elim (x := z) (p := e) (hyp (by simp))
    · exact mp (more e (more (.ex0 z e) (introImp (step z)))) (hyp (by simp [e]))
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact fun hz => f.1.2 (List.mem_flatMap.mpr ⟨_, h, hz⟩)
      · have he : p = .ex0 z e := by simpa using h
        subst p
        simp [L2.Form.ex0, L2.Form.freeNumVars]
    · exact f.2
  exact mp ((under Γ).or_elim (introImp zero) (introImp b)) (lift (natCases t z f.1.1))

private def dist (t u d : Term) : L2.Form :=
  .or (.eq (.add t d) u) (.eq (.add u d) t)

private theorem distIntro {t u e : Term} {d : Nat} (ht : d∉t.vars) (hu : d∉u.vars)
    (h : D Γ (dist t u e)) : D Γ (.ex0 d (dist t u (.var d))) := by
  apply ex0Intro (s := e)
  · simp [dist, L2.Form.or, SafeSubst0]
  · simpa [dist,L2.Form.or,L2.Form.subst0,Term.subst,
      term_subst_of_not_mem t d e ht, term_subst_of_not_mem u d e hu] using h

private theorem distStep (x d : Nat) (u : Term) (hd : d∉u.vars) (ne : d ≠ x) :
    D [dist (.var x) u (.var d)] (.ex0 d (dist (.succ (.var x)) u (.var d))) := by
  let t := Term.var x
  let a := Term.var d
  let h := dist t u a
  let g := L2.Form.ex0 d (dist (.succ t) u a)
  have ht : d∉(Term.succ t).vars := by simp [t, Term.vars, ne]
  have l : D [h] (.imp (.eq (.add t a) u) g) := by
    apply introImp
    let Δ := [h] ++ [L2.Form.eq (.add t a) u]
    have e : D Δ (.eq (.add t a) u) := hyp (by simp [Δ])
    apply splitNat a
    · have z : D (Δ ++ [.eq a .zero]) (.eq a .zero) := hyp (by simp)
      have eu := eqTrans (eqSymm (more _ e))
        (eqTrans (congrAddRight t z) (lift (.ax (.pa3 t) trivial trivial)))
      have eq := eqTrans (lift (.ax (.pa4 u .zero) trivial trivial))
        (congrSucc (eqTrans (lift (.ax (.pa3 u) trivial trivial)) eu))
      exact distIntro (e:=.succ .zero) ht hd ((under _).or_inr eq)
    · intro z
      let Δ' := Δ ++ [L2.Form.eq a (.succ (.var z))]
      have es : D Δ' (.eq a (.succ (.var z))) := hyp (by simp [Δ'])
      have eq := eqTrans (lift (succ_add t (.var z)))
        (eqTrans (eqSymm (lift (.ax (.pa4 t (.var z)) trivial trivial)))
          (eqTrans (congrAddRight t (eqSymm es)) (more _ e)))
      exact distIntro (e:=.var z) ht hd ((under Δ').or_inl eq)
  have r : D [h] (.imp (.eq (.add u a) t) g) := by
    apply introImp
    let Δ := [h] ++ [L2.Form.eq (.add u a) t]
    have e : D Δ (.eq (.add u a) t) := hyp (by simp [Δ])
    have eq := eqTrans (lift (.ax (.pa4 u a) trivial trivial)) (congrSucc e)
    exact distIntro (e:=.succ a) ht hd ((under Δ).or_inr eq)
  exact mp ((under [h]).or_elim l r) (hyp (p:=h) (by simp [h,t,a]))

/-- A single existential followed by a disjunction of equations is enough
to compare any two quotients. Both free parameters may be arbitrary terms. -/
private theorem distance (t u : Term) (d : Nat) (ht : d∉t.vars) (hu : d∉u.vars) :
    Derives false (.ex0 d (dist t u (.var d))) := by
  let x := freshVar (d :: u.vars)
  have fx : x ∉ d :: u.vars := freshVar_not_mem _
  simp only [List.mem_cons, not_or] at fx
  have ne := Ne.symm fx.1
  let P (v : Term) := L2.Form.ex0 d (dist v u (.var d))
  let p := P (.var x)
  have sub (s : Term) : p.subst0 x s = P s := by
    simp [p,P,dist,L2.Form.ex0,L2.Form.or,L2.Form.subst0,Term.subst,
      ne,term_subst_of_not_mem u x s fx.2]
  have b : D [] (p.subst0 x .zero) := by
    rw [sub]
    exact distIntro (e:=u) (by simp [Term.vars]) hu ((under []).or_inl (lift (zero_add u)))
  have s : D [p] (p.subst0 x (.succ (.var x))) := by
    rw [sub]
    apply ex0Elim (x := d) (p := dist (.var x) u (.var d)) (hyp (by simp [p,P]))
    · exact weaken (distStep x d u hu ne) (by simp)
    · intro f hf
      have ef : f = p := by simpa using hf
      subst f
      simp [p,P,L2.Form.ex0,L2.Form.freeNumVars]
    · simp [P,L2.Form.ex0,L2.Form.freeNumVars]
  have h : D [] (.all0 x p) := ind
    (Or.inr (by simp [dist,L2.Form.or,SigmaOne,Bounded]))
    (by simp [p,P,dist,L2.Form.or,L2.Form.ex0,SafeSubst0,Term.vars])
    (by simp [p,P,dist,L2.Form.or,L2.Form.ex0,SafeSubst0,Term.vars,ne]) b s (by simp)
  have f := all0Elim h t (by simp [p,P,dist,L2.Form.or,L2.Form.ex0,SafeSubst0,ht])
  rw [sub] at f
  exact f

/-- The zero-distance case is cancellation. A positive distance forces
the first remainder to exceed or meet the modulus. -/
private theorem remOneWay {b m q p v w d : Term}
    (a : D Γ (.eq b (.add (.mul q m) v))) (l : D Γ (.lt v m))
    (a' : D Γ (.eq b (.add (.mul p m) w))) (e : D Γ (.eq (.add q d) p)) :
    D Γ (.eq v w) := by
  have eq := eqTrans (eqTrans (eqSymm a) a') (congrAddLeft w (congrMulLeft m (eqSymm e)))
  apply splitNat d
  · have z : D (Γ ++ [.eq d .zero]) (.eq d .zero) := hyp (by simp)
    have eq' := eqTrans (congrAddRight q z) (lift (.ax (.pa3 q) trivial trivial))
    exact addCancelLeft (eqTrans (more _ eq) (congrAddLeft w (congrMulLeft m eq')))
  · intro z
    let Δ := Γ ++ [L2.Form.eq d (.succ (.var z))]
    let u := Term.var z
    let k := Term.mul q m
    let c := Term.mul u m
    have h : D Δ (.eq d (.succ u)) := hyp (by simp [Δ,u])
    have prod : D Δ (.eq (.mul (.add q d) m) (.add k (.add c m))) :=
      eqTrans (congrMulLeft m (congrAddRight q h))
        (eqTrans (lift (addMul q (.succ u) m)) (congrAddRight k (lift (succMul u m))))
    have re : D Δ (.eq v (.add (.add c m) w)) :=
      addCancelLeft (eqTrans (eqTrans (more _ eq) (congrAddLeft w prod))
        (lift (addAssoc k (.add c m) w)))
    have re' : D Δ (.eq v (.add (.add c w) m)) :=
      eqTrans (eqTrans re (lift (addAssoc c m w)))
        (eqTrans (congrAddRight c (lift (addComm m w))) (eqSymm (lift (addAssoc c w m))))
    have bad := mp (ltRwLeft m re') (more _ l)
    let H := under Δ
    exact mp (H.mp (H.ex_falso _ _) (lift (ltAddImpossible (.add c w) m))) bad

private theorem remUnique {b m q p v w : Term}
    (a : D Γ (.eq b (.add (.mul q m) v))) (l : D Γ (.lt v m))
    (a' : D Γ (.eq b (.add (.mul p m) w))) (l' : D Γ (.lt w m)) :
    D Γ (.eq v w) := by
  let g := L2.Form.eq v w
  let vars := q.vars ++ p.vars ++ Γ.flatMap L2.Form.freeNumVars ++ g.freeNumVars
  let d := freshVar vars
  have fresh : d ∉ vars := freshVar_not_mem _
  simp only [vars, List.mem_append, not_or] at fresh
  let h := dist q p (.var d)
  let Δ := Γ ++ [h]
  apply ex0Elim (lift (distance q p d fresh.1.1.1 fresh.1.1.2))
  · have leftCase : D Δ (.imp (.eq (.add q (.var d)) p) g) := by
      apply introImp
      exact remOneWay (d:=.var d) (more _ (more h a)) (more _ (more h l))
        (more _ (more h a')) (hyp (by simp))
    have rightCase : D Δ (.imp (.eq (.add p (.var d)) q) g) := by
      apply introImp
      exact eqSymm (remOneWay (d:=.var d) (more _ (more h a')) (more _ (more h l'))
        (more _ (more h a)) (hyp (by simp)))
    exact mp ((under Δ).or_elim leftCase rightCase) (hyp (p:=h) (by simp [h]))
  · exact fun f hf e => fresh.1.2 (List.mem_flatMap.mpr ⟨f,hf,e⟩)
  · exact fresh.2

private def modSpec (b m v : Term) : L2.Form :=
  .and (.lt v m) (.ex0 11 (.and (.lt (.var 11) (.succ b))
    (.eq b (.add (.mul (.var 11) m) v))))

/-- Rename just the first quotient. The second existential can then
still be eliminated with the original binder 11. -/
private theorem uniqueMod (b m v w : Term)
    (hb : 11∉b.vars) (hm : 11∉m.vars) (hv : 11∉v.vars) (hw : 11∉w.vars) :
    Derives false (.imp (modSpec b m v) (.imp (modSpec b m w) (.eq v w))) := by
  change D [] (.imp (modSpec b m v) (.imp (modSpec b m w) (.eq v w)))
  apply introImp
  apply introImp
  let Γ := [modSpec b m v, modSpec b m w]
  have d₁ : D Γ (modSpec b m v) := hyp (by simp [Γ])
  have d₂ : D Γ (modSpec b m w) := hyp (by simp [Γ])
  let q := freshVar (11 :: (b.vars ++ m.vars ++ v.vars ++ w.vars))
  have hq : q ∉ 11 :: (b.vars ++ m.vars ++ v.vars ++ w.vars) := freshVar_not_mem _
  simp only [List.mem_cons, List.mem_append, not_or] at hq
  have freshΓ : ∀ f ∈ Γ, 11 ∉ f.freeNumVars := by
    simp [Γ,modSpec,L2.Form.and,L2.Form.freeNumVars,L2.Form.ex0,hb,hm,hv,hw]
  let Q := L2.Form.eq b (.add (.mul (.var q) m) v)
  have freshQ : 11 ∉ Q.freeNumVars := by
    simp [Q,L2.Form.freeNumVars,Term.vars,hb,hm,hv,Ne.symm hq.1]
  have obtainQ : D Γ (.ex0 q Q) := by
    apply ex0Elim (right d₁)
    · apply ex0Intro (s:=.var 11)
      · trivial
      · have he : Q.subst0 q (.var 11) = .eq b (.add (.mul (.var 11) m) v) := by
          simp [Q,L2.Form.subst0,Term.subst,term_subst_of_not_mem b q _ hq.2.1.1.1,
            term_subst_of_not_mem m q _ hq.2.1.1.2,term_subst_of_not_mem v q _ hq.2.1.2]
        rw [he]
        exact right (p:=.lt (.var 11) (.succ b)) (hyp (by simp))
    · exact freshΓ
    · simp [L2.Form.ex0,L2.Form.freeNumVars,freshQ]
  apply ex0Elim obtainQ
  · let Δ := Γ ++ [Q]
    have d₂' : D Δ (modSpec b m w) := more Q d₂
    apply ex0Elim (right d₂')
    · let W := L2.Form.and (.lt (.var 11) (.succ b)) (.eq b (.add (.mul (.var 11) m) w))
      have dw : D (Δ ++ [W]) W := hyp (by simp)
      exact remUnique (more W (hyp (p:=Q) (by simp [Δ]))) (more W (more Q (left d₁)))
        (right dw) (more W (left d₂'))
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact freshΓ f h
      · have e : f = Q := by simpa using h
        subst f
        exact freshQ
    · simp [L2.Form.freeNumVars,hv,hw]
  · simp [Γ,modSpec,L2.Form.and,L2.Form.freeNumVars,L2.Form.ex0,Term.vars,
      hq.1,hq.2.1.1.1,hq.2.1.1.2,hq.2.1.2,hq.2.2]
  · simp [L2.Form.freeNumVars,hq.2.1.2,hq.2.2]

end L2Logic.RCA0.Context

namespace L2Logic.RCA0
open PALogic.Spec.PA (Term)
open ACA0.Context (betaL2 betaProduct)

/-- Literal functionality of `PALogic.Spec.TraceEncoding.betaForm`
translated to L₂ and proved in the restricted RCA₀ calculus. -/
theorem betaUnique (b c i v w : Term) (hb : 11∉b.vars) (hc : 11∉c.vars)
    (hi : 11∉i.vars) (hv : 11∉v.vars) (hw : 11∉w.vars) :
    Derives false (.imp (betaL2 b c i v) (.imp (betaL2 b c i w) (.eq v w))) :=
  Context.uniqueMod b (.add (.num 1) (betaProduct c i)) v w hb
    (by simp [betaProduct,Term.vars,Term.num,hc,hi]) hv hw

end L2Logic.RCA0
