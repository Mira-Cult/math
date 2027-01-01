import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalBetaCodes
/-! Compile the original quantified composition roster, with a fixed
list of chosen numerical binder values. The caller supplies actual
typed expressions for the values (not existential truth witnesses). -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 PALogic.Spec PALogic.PRRepresentation PALogic.PATrace
open Aperture.Bridge Aperture.Batch

abbrev PForm := PALogic.Spec.PA.Form
abbrev PEnv := PALogic.Spec.PA.Env

def PositiveReceipt.cast {Γ p q} (h : p=q) (a : PositiveReceipt Γ p) : PositiveReceipt Γ q := h ▸ a
theorem PositiveReceipt.cast_bridge {Γ p q} (h : p=q) (a : PositiveReceipt Γ p) (e : Env Γ) :
    a.bridge.Valid e→(a.cast h).bridge.Valid e := by cases h; exact id
theorem PositiveReceipt.cast_pass {Γ p q} (h : p=q) (a : PositiveReceipt Γ p) (f : Nat→Nat) (ρ : DEnv Γ) :
    a.passes f ρ→(a.cast h).passes f ρ := by cases h; exact id

abbrev ReceiptBuilder (p : PForm) := (Γ : List Ty)→Env Γ→PositiveReceipt Γ (L2.ofPA p)

def quantifyReceipt {Γ m} (lo : Nat) (p : PForm) (e : Env Γ) (vs : Fin m→Term Γ .nat)
    (build : ReceiptBuilder p) : PositiveReceipt Γ (L2.ofPA (quantify lo m p)) :=
  match m with
  | 0=>build Γ e
  | _m+1=>PositiveReceipt.ex lo (vs 0)
    (quantifyReceipt (lo+1) p (body0 e lo) (fun i=>(vs i.succ).rename (fun {_} j=>.there j)) build)

theorem quantifyReceipt_bridge {Γ m} (lo : Nat) (p : PForm) (e : Env Γ) (vs : Fin m→Term Γ .nat)
    (build : ReceiptBuilder p) (valid : ∀ Δ (e' : Env Δ),(build Δ e').bridge.Valid e') :
    (quantifyReceipt lo p e vs build).bridge.Valid e := by
  induction m generalizing Γ lo with
  | zero=>exact valid Γ e
  | succ m ih=>
    exact SigmaBridge.ex_valid _ e lo (ih (lo+1) (body0 e lo) _)

theorem quantifyReceipt_pass {Γ m} (lo : Nat) (p : PForm) (e : Env Γ) (vs : Fin m→Term Γ .nat)
    (build : ReceiptBuilder p) (f : Nat→Nat) (ρ : DEnv Γ)
    (ok : ∀ Δ (e' : Env Δ) (δ : DEnv Δ),
      (e'.den f δ).num=assign (e.den f ρ).num lo (fun i=>(vs i).den f ρ)→(build Δ e').passes f δ) :
    (quantifyReceipt lo p e vs build).passes f ρ := by
  induction m generalizing Γ lo with
  | zero=>
    apply ok Γ e ρ
    rw [assignZero]
  | succ m ih=>
    let n:=vs 0
    let δ : DEnv (.nat::Γ):=extendD ρ (n.den f ρ)
    let r : Ren Γ (.nat::Γ):=fun {_} j=>.there j
    let zs : Fin m→Term (.nat::Γ) .nat:=fun i=>(vs i.succ).rename r
    change (PositiveReceipt.ex lo n (quantifyReceipt (lo+1) p (body0 e lo) zs build)).passes f ρ
    apply PositiveReceipt.ex_pass
    apply ih (lo+1) (body0 e lo) zs δ
    intro Δ e' ρ' hh
    apply ok Δ e' ρ'
    rw [hh,body0Exact]
    have envE : ((e.den f ρ).withNum lo (n.den f ρ)).num=PA.Env.update (e.den f ρ).num lo (n.den f ρ):=by
      funext j
      by_cases a:lo=j
      · subst j; simp [DEnvS.withNum,PA.Env.update]
      · simp [DEnvS.withNum,PA.Env.update,a,Ne.symm a]
    rw [envE,assignSucc]
    congr
    funext i
    refine Fin.cases rfl (fun i=>?_ ) i
    change ((vs i.succ).rename r).den f δ=_
    exact Term.rename_den r (vs i.succ) f ρ δ (fun {_} _=>rfl)

def conjunctionReceipt {Γ m} (e : Env Γ) (ps : Fin m→PForm)
    (a : ∀ i,PositiveReceipt Γ (L2.ofPA (ps i))) :
    PositiveReceipt Γ (L2.ofPA (TraceEncoding.conjList (List.ofFn ps))) :=
  match m with
  | 0=>PositiveReceipt.bounded e _ (by simp [List.ofFn,TraceEncoding.conjList,PA.Form.top,L2.ofPA,RCA0.Bounded])
  | 1=> (a 0).cast (by simp [List.ofFn_succ,TraceEncoding.conjList])
  | m+2=>
    ((a 0).and (conjunctionReceipt e (fun i=>ps i.succ) (fun i=>a i.succ))).cast
      (by simp [List.ofFn_succ,TraceEncoding.conjList,PA.Form.and,L2.ofPA,Form.and])

theorem conjunctionReceipt_bridge {Γ m} (e : Env Γ) (ps : Fin m→PForm)
    (a : ∀ i,PositiveReceipt Γ (L2.ofPA (ps i)))
    (h : ∀ i,(a i).bridge.Valid e) : (conjunctionReceipt e ps a).bridge.Valid e := by
  induction m with
  | zero=>exact (PositiveReceipt.bounded_valid e _ _).bridgeValid
  | succ m ih=>
    cases m with
    | zero=>exact PositiveReceipt.cast_bridge _ _ e (h 0)
    | succ m=>exact PositiveReceipt.cast_bridge _ _ e (SigmaBridge.and_valid _ _ e (h 0) (ih _ _ (fun i=>h i.succ)))

theorem conjunctionReceipt_pass {Γ m} (e : Env Γ) (ps : Fin m→PForm)
    (a : ∀ i,PositiveReceipt Γ (L2.ofPA (ps i))) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : ∀ i,(a i).passes f ρ) : (conjunctionReceipt e ps a).passes f ρ := by
  induction m with
  | zero=>
    exact (PositiveReceipt.bounded_valid e _ _).receiptCorrect f ρ (by simp [TraceEncoding.conjList,PA.Form.top,L2.ofPA,truth,PA.Term.eval])
  | succ m ih=>
    cases m with
    | zero=>exact PositiveReceipt.cast_pass _ _ f ρ (h 0)
    | succ m=>exact PositiveReceipt.cast_pass _ _ f ρ (PositiveReceipt.and_pass _ _ f ρ (h 0) (ih _ _ (fun i=>h i.succ)))

#print axioms quantifyReceipt_bridge
#print axioms quantifyReceipt_pass
#print axioms conjunctionReceipt_pass
end Ground.Elementary.Functional
