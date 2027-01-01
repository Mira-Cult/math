import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDecisionImp
/-! The bounded universal decision adapter. A failed test produces
the actual least offending numerical index and a counterexample to
the instantiated body. All witnesses are assembled by pointwise
lambda abstraction and bounded scalar recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2 Aperture.Code

def allReject {Γ p} (d : Decision (.nat::Γ) p) (n : Term Γ .nat) :
    Pack Γ ((forallShape .nat (shape p)).counter.map (arrows (forallShape .nat (shape p)).witness)) :=
  let W:=(shape p).witness.map (arrows [.nat])
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let idx:=failedIndex (n.rename r) ((Term.lam d.test).rename r)
  let wit:=Pack.call [.nat] (shape p).witness (Pack.args W Γ) (Pack.one idx)
  let row:=(d.rename r.under).subst (Sub.single idx)
  Pack.abstract W Γ (.cons idx (Pack.call (shape p).witness (shape p).counter row.reject wit))

def Decision.all0 {Γ p} (x : Nat) (d : Decision (.nat::Γ) p) (n : Term Γ .nat) : Decision Γ (.all0 x p) :=
  ⟨allScan n (.lam d.test),Pack.abstract [.nat] Γ d.witness,allReject d n⟩

theorem allRejectExact {Γ p} (d : Decision (.nat::Γ) p) (n : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (w : Values (forallShape .nat (shape p)).witness) :
    Values.call (forallShape .nat (shape p)).witness (forallShape .nat (shape p)).counter
      ((allReject d n).den f ρ) w =
      let i:=(failedIndex n (.lam d.test)).den f ρ
      Values.cons i (d.refute (Values.call [.nat] (shape p).witness w (.cons i .nil)) f (extendD ρ i)) := by
  change Values ((shape p).witness.map (arrows [.nat])) at w
  let W:=(shape p).witness.map (arrows [.nat])
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ w
  let idx:=failedIndex (n.rename r) ((Term.lam d.test).rename r)
  let wit:=Pack.call [.nat] (shape p).witness (Pack.args W Γ) (Pack.one idx)
  let row:=(d.rename r.under).subst (Sub.single idx)
  change Values.call W (.nat::(shape p).counter)
    ((Pack.abstract W Γ (.cons idx (Pack.call (shape p).witness (shape p).counter row.reject wit))).den f ρ) w=_
  rw [Pack.abstract_den]
  change (Pack.cons idx (Pack.call (shape p).witness (shape p).counter row.reject wit)).den f δ=_
  have nr:=Term.rename_den r n f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)
  have gr:=Term.rename_den r (.lam d.test) f ρ δ (fun {_} i=>liftRen_den W Γ ρ w i)
  have hi : idx.den f δ=(failedIndex n (.lam d.test)).den f ρ := by
    unfold idx failedIndex
    rw [unary_den,unary_den,runPred,runPred,scanExact,scanExact,nr,gr]
  have hw : wit.den f δ=Values.call [.nat] (shape p).witness w (.cons (idx.den f δ) .nil) := by
    unfold wit
    rw [Pack.den_call,Pack.args_den]
    rfl
  have hr : row.reject.den f δ=d.reject.den f (extendD ρ (idx.den f δ)) := by
    unfold row Decision.subst Decision.rename
    rw [Pack.subst_den _ _ f (extendD δ (idx.den f δ)) δ (fun {_} i=>Sub.single_den idx f δ i)]
    apply Pack.rename_den
    intro B i
    cases i with
    | here=>rfl
    | there j=>exact liftRen_den W Γ ρ w j
  simp only [Pack.den,Pack.den_call,hw,hr,Decision.refute]
  rw [hi]

theorem Decision.all0_valid {Γ p} (e : Env Γ) (x : Nat) (d : Decision (.nat::Γ) p) (n : Term Γ .nat)
    (h : d.Valid (body0 e x))
    (outside : ∀ f ρ i,n.den f ρ≤i→truth ((e.den f ρ).withNum x i) p) :
    (d.all0 x n).Valid e := by
  constructor
  · intro f ρ
    change (scan n (.lam d.test)).den f ρ=0↔∀ i,truth ((e.den f ρ).withNum x i) p
    rw [scanExact,scanZero]
    constructor
    · intro all i
      by_cases k:i<n.den f ρ
      · have hi:=all i k
        change d.test.den f (extendD ρ i)=0 at hi
        have j:=(h.exact f (extendD ρ i)).mp hi
        rwa [body0Exact] at j
      · exact outside f ρ i (Nat.le_of_not_gt k)
    · intro all i _
      change d.test.den f (extendD ρ i)=0
      apply (h.exact f (extendD ρ i)).mpr
      rw [body0Exact]
      exact all i
  · intro f ρ c ht
    cases c with
    | cons i rest=>
      change (scan n (.lam d.test)).den f ρ=0 at ht
      rw [scanExact,scanZero] at ht
      have te : d.test.den f (extendD ρ i)=0 := by
        by_cases k:i<n.den f ρ
        · exact ht i k
        · apply (h.exact f (extendD ρ i)).mpr
          rw [body0Exact]
          exact outside f ρ i (Nat.le_of_not_gt k)
      have u:=h.good f (extendD ρ i) rest te
      rw [body0Exact] at u
      change holds ((e.den f ρ).withNum x i) p
        (Values.call [.nat] (shape p).witness ((Pack.abstract [.nat] Γ d.witness).den f ρ)
          (.cons i .nil)) rest
      have eq:=Pack.abstract_den [.nat] Γ d.witness f ρ (.cons i .nil)
      rw [eq]
      exact u
  · intro f ρ w ht hv
    change (allScan n (.lam d.test)).den f ρ≠0 at ht
    let i:=(failedIndex n (.lam d.test)).den f ρ
    have fail:=failedIndexExact n (.lam d.test) f ρ ht
    have bad : d.test.den f (extendD ρ i)≠0:=fail.2
    have v:=h.bad f (extendD ρ i) (Values.call [.nat] (shape p).witness w (.cons i .nil)) bad
    rw [body0Exact] at v
    change holds (e.den f ρ) (.all0 x p) w
      (Values.call (forallShape .nat (shape p)).witness (forallShape .nat (shape p)).counter
        ((allReject d n).den f ρ) w) at hv
    have eq:=allRejectExact d n f ρ w
    have hv' := Eq.mp (congrArg (fun c : Values (shape (.all0 x p)).counter=>
      holds (e.den f ρ) (.all0 x p) w c) eq) hv
    exact v hv'

#print axioms Decision.all0
#print axioms Decision.all0_valid
end Ground.Elementary.Functional
