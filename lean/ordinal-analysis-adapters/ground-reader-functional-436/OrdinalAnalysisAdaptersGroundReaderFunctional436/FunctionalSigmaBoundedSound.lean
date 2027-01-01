import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaBoundedExact
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.KB

theorem bAllMatrix {p} (x : Nat) (t : NumTerm) (e : DEnvS) (fresh : x∉t.vars)
    (w : Values (shape (bAllForm x t p)).witness) (i : Nat) (c : Values (shape p).counter) :
    holds e (bAllForm x t p) w (.cons i c) ↔
      (i<t.eval e.num→holds (e.withNum x i) p (bAllRowV x t w i) c) := by
  change holds (e.withNum x i) (bAllBody x t p)
    (Values.call [.nat] (shape (bAllBody x t p)).witness w (.cons i .nil)) (Values.nil.append c)↔_
  erw [holdsImp]
  unfold bAllRowV
  have ev : (PALogic.Spec.PA.Term.var x).eval (e.withNum x i).num=i:=by
    simp [PALogic.Spec.PA.Term.eval,DEnvS.withNum]
  change ((PALogic.Spec.PA.Term.var x).eval (e.withNum x i).num<t.eval (e.withNum x i).num→_)↔_
  rw [ev,termFresh e t x i fresh]

theorem SigmaBridge.bAll_valid {Γ p} (d : SigmaBridge (.nat::Γ) p) (e : Env Γ)
    (x : Nat) (t : NumTerm) (fresh : x∉t.vars) (h : d.Valid (body0 e x)) :
    (d.bAll (term e t) x t).Valid e := by
  let N:=term e t
  constructor
  · intro f ρ
    have ev:N.den f ρ=t.eval (e.den f ρ).num:=term_den e t f ρ
    change (∃ k,(d.bAll N x t).test.den f ρ k=0)↔
      ∀ i:Nat, ((PALogic.Spec.PA.Term.var x).eval ((e.den f ρ).withNum x i).num<t.eval ((e.den f ρ).withNum x i).num→truth ((e.den f ρ).withNum x i) p)
    have vr (i:Nat) : (PALogic.Spec.PA.Term.var x).eval ((e.den f ρ).withNum x i).num=i:=by simp [PALogic.Spec.PA.Term.eval,DEnvS.withNum]
    have conv : (∀ i:Nat, ((PALogic.Spec.PA.Term.var x).eval ((e.den f ρ).withNum x i).num<t.eval ((e.den f ρ).withNum x i).num→truth ((e.den f ρ).withNum x i) p)) ↔
      (∀ i<N.den f ρ,truth ((e.den f ρ).withNum x i) p) := by
      apply forall_congr'
      intro i
      rw [vr,termFresh (e.den f ρ) t x i fresh,←ev]
    rw [conv]
    constructor
    · rintro ⟨k,hk⟩ i hi
      have hh:=(bAllTestExact d N x t f ρ k).mp hk i hi
      have q:=(h.truthExact f (extendD ρ i)).mp ⟨_,hh⟩
      rwa [body0Exact] at q
    · intro all
      have witnesses : ∀ i<N.den f ρ,∃ m,d.test.den f (extendD ρ i) m=0:=by
        intro i hi
        apply (h.truthExact f (extendD ρ i)).mpr
        rw [body0Exact]
        exact all i hi
      let g : Nat→Nat:=fun i=>if hi:i<N.den f ρ then Classical.choose (witnesses i hi) else 0
      refine ⟨pack (revTable g (N.den f ρ)),(bAllTestExact d N x t f ρ _).mpr ?_⟩
      intro i hi
      rw [tableLookupExact g _ i hi]
      unfold g
      rw [dite_eq_left hi]
      exact Classical.choose_spec (witnesses i hi)
  · intro f ρ w ok
    change (d.bAll N x t).test.den f ρ ((d.bAll N x t).answer f ρ w)=0
    rw [bAllExtractExact]
    apply (bAllTestExact d N x t f ρ _).mpr
    let g:=fun i=>d.answer f (extendD ρ i) (bAllRowV x t w i)
    let k:=pack (revTable g (N.den f ρ))
    let check:=fun i=>d.test.den f (extendD ρ i) (tableLookup k (N.den f ρ) i)
    change ∀ i<N.den f ρ,check i=0
    apply (scanZero check (N.den f ρ)).mp
    apply Classical.byContradiction
    intro bad
    let i:=scanVal check (N.den f ρ)-1
    have failure:=scanNonzero check (N.den f ρ) bad
    have hi:i<N.den f ρ:=failure.1
    have cEq:=bAllCounterExact d N x t f ρ w
    change holds (e.den f ρ) (bAllForm x t p) w ((d.bAll N x t).counter f ρ w) at ok
    rw [cEq] at ok
    change holds (e.den f ρ) (bAllForm x t p) w (.cons i (d.counter f (extendD ρ i) (bAllRowV x t w i))) at ok
    have hm:=(bAllMatrix x t (e.den f ρ) fresh w i _).mp ok
    have ev:N.den f ρ=t.eval (e.den f ρ).num:=term_den e t f ρ
    have good:=hm (ev ▸ hi)
    rw [←body0Exact e x i f ρ] at good
    have ht:=h.extractCorrect f (extendD ρ i) (bAllRowV x t w i) good
    have fail : check i≠0:=failure.2
    unfold check k at fail
    rw [tableLookupExact g _ i hi] at fail
    exact fail ht
  · intro f ρ k c test
    cases c with
    | cons i c=>
      change (d.bAll N x t).test.den f ρ k=0 at test
      have htests:=(bAllTestExact d N x t f ρ k).mp test
      change holds (e.den f ρ) (bAllForm x t p) ((d.bAll N x t).synthValue f ρ k) (.cons i c)
      refine (bAllMatrix (p:=p) x t (e.den f ρ) fresh ((d.bAll N x t).synthValue f ρ k) i c).mpr ?_
      intro hi
      have ev:N.den f ρ=t.eval (e.den f ρ).num:=term_den e t f ρ
      rw [bAllSynthExact]
      have good:=h.synthCorrect f (extendD ρ i) _ c (htests i (ev.symm ▸ hi))
      rwa [body0Exact] at good

#print axioms SigmaBridge.bAll_valid
end Ground.Elementary.Functional
