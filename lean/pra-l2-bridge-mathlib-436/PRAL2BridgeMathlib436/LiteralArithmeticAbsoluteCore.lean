import PRAL2BridgeMathlib436.LiteralReadbackContext
import PRAL2BridgeMathlib436.LiteralFixedTermLaws

/-! Full literal arithmetic readback to the original PA formula under
the numeric assignment, up to an explicit capture-safe alpha-renaming. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
variable {T : L2.Form→Prop}

def TermReadback (T : L2.Form→Prop) : Prop :=
  ∀ {m : Nat} {Γ : List L2.Form} (a : PR m) (t : PALogic.Spec.PA.Term) (ts : Fin m→Term)
    (ρ : Nat→Term), (∀ x∈t.vars,D T Γ (graph (lookupPR a (constant x)) ts (ρ x)))→
      D T Γ (graph (fixedEval a t) ts (renameTerm ρ t))

theorem arithmeticReadAlphaCore (termRead : TermReadback T) (p : PALogic.Spec.PA.Form) :
    ∀ {m : Nat} {Γ : List L2.Form} (a : PR m) (ts : Fin m→Term) (ρ : Nat→Term) (n : Nat),
    TermsBelow ts n→EnvBelow ρ n→ContextBelow Γ n→
    (∀ i,D T Γ (graph (lookupPR a (constant i)) ts (ρ i)))→
    (D T Γ ((arithmeticRead p a).compile ts) ↔ D T Γ (alphaEnv ρ (ofPA p) n)) := by
  induction p with
  | eq t u=>
    intro m Γ a ts ρ n bt be bc look
    have dt:=termRead a t ts ρ (fun i _=>look i)
    have du:=termRead a u ts ρ (fun i _=>look i)
    exact eqFlagRead (fixedEval a t) (fixedEval a u) ts _ _ dt du
  | lt t u=>
    intro m Γ a ts ρ n bt be bc look
    have dt:=termRead a t ts ρ (fun i _=>look i)
    have du:=termRead a u ts ρ (fun i _=>look i)
    exact ltFlagRead (fixedEval a t) (fixedEval a u) ts _ _ dt du
  | imp p q ip iq=>
    intro m Γ a ts ρ n bt be bc look
    constructor
    · intro d
      apply introImp
      let P:=alphaEnv ρ (ofPA p) n
      let Δ:=Γ++[P]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have bΔ:=extendBelow P bc (alphaEnvBelow (ofPA p) ρ n be)
      have lu:∀ i,D T Δ (graph (lookupPR a (constant i)) ts (ρ i)):=fun i=>weaken (look i) E
      have pRead:D T Δ ((arithmeticRead p a).compile ts):=(ip a ts ρ n bt be bΔ lu).mpr
        (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
      exact (iq a ts ρ n bt be bΔ lu).mp (mp (weaken d E) pRead)
    · intro d
      apply introImp
      let P:=(arithmeticRead p a).compile ts
      let Δ:=Γ++[P]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      have bΔ:=extendBelow P bc (relationBelow (arithmeticRead p a) ts n bt)
      have lu:∀ i,D T Δ (graph (lookupPR a (constant i)) ts (ρ i)):=fun i=>weaken (look i) E
      have pRead:D T Δ (alphaEnv ρ (ofPA p) n):=(ip a ts ρ n bt be bΔ lu).mp
        (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
      exact (iq a ts ρ n bt be bΔ lu).mpr (mp (weaken d E) pRead)
  | neg p ih=>
    intro m Γ a ts ρ n bt be bc look
    let P:=(arithmeticRead p a).compile ts
    let Q:=alphaEnv ρ (ofPA p) n
    have pToQ:D T Γ (.imp P Q):=by
      apply introImp
      let Δ:=Γ++[P]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      exact (ih a ts ρ n bt be (extendBelow P bc (relationBelow (arithmeticRead p a) ts n bt)) (fun i=>weaken (look i) E)).mp
        (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    have qToP:D T Γ (.imp Q P):=by
      apply introImp
      let Δ:=Γ++[Q]
      have E:∀ f∈Γ,f∈Δ:=fun f hf=>List.mem_append_left _ hf
      exact (ih a ts ρ n bt be (extendBelow Q bc (alphaEnvBelow (ofPA p) ρ n be)) (fun i=>weaken (look i) E)).mpr
        (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
    let H:=under T Γ
    exact ⟨fun d=>mp (H.contrapos qToP) d,fun d=>mp (H.contrapos pToQ) d⟩
  | all x p ih=>
    intro m Γ a ts ρ n bt be bc look
    let r:=arithmeticRead p (quantA 5 a (constant x))
    let us : Fin (m+1)→Term:=Fin.cases (.var n) ts
    have ctx:ContextBelow Γ (n+1):=fun f hf v hv=>Nat.lt_succ_of_lt (bc f hf v hv)
    have noTS : ∀ i,n∉(ts i).vars:=fun i h=>Nat.lt_irrefl _ (bt i n h)
    have noΓ : ∀ f∈Γ,n∉f.freeNumVars:=fun f hf h=>Nat.lt_irrefl _ (bc f hf n h)
    have read: D T Γ (r.compile us) ↔ D T Γ (alphaEnv (updateEnv ρ x (.var n)) (ofPA p) (n+1)):=
      ih (quantA 5 a (constant x)) us (updateEnv ρ x (.var n)) (n+1)
        (consTermsBelow ts n bt) (updateEnvBelow ρ n x be) ctx (updatedLookupGraph a ts ρ x n look)
    constructor
    · intro d
      have q:=Relation.allCompileElim r ts (.var n) d
      exact gen0 (read.mp q) noΓ
    · intro d
      have q:=read.mpr (all0Self d)
      exact (Relation.compileAllRename r ts n noTS).mp (gen0 q noΓ)

#print axioms arithmeticReadAlphaCore
end L2Logic.CodedOmega.Literal.L2Transfer
