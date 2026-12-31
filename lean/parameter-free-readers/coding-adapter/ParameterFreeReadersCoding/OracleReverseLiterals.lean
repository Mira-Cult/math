import ParameterFreeReadersCoding.OracleReverseClauses
import ParameterFreeReadersCoding.OracleLiteralNoReplace
set_option autoImplicit false
set_option maxRecDepth 1024
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates.ND (Derives hyp impElim imp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}
variable {Γ : Sequent}

noncomputable def OracleReverseBank.otherLiteral (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x : NTerm) (tag : Nat) (C : Formula) (ht : (tag,C)∈oracleTasks 1 F)
    (hc : ⟨[(.var 1,.var 2)],imp (keyGraph tag (.var 0) (.var 1))
      (imp (active lt (.var 2)) (envEval C (.var 0)))⟩∈oracleNodeClauses lt eq oracle tag C)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x))
    (ha : Derives B truth Γ (active lt x)) : Derives B truth Γ (envEval C e) := by
  let c : OracleClause := ⟨[(.var 1,.var 2)],imp (keyGraph tag (.var 0) (.var 1))
    (imp (active lt (.var 2)) (envEval C (.var 0)))⟩
  let τ : Nat→NTerm:=fun | 0=>e | 1=>k | 2=>x | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ):=b.node r hr hl tag C ht c hc τ (fun p hp=>by
    have hh:p=tableCell i lt b.rel r k x:=List.mem_singleton.mp hp
    subst p; exact hx)
  unfold c at d
  simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst] at d
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (active lt x) (envEval C e))) at d
  exact impElim (impElim d hK) ha

noncomputable def OracleReverseBank.oracleLiteral (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x a l y : NTerm) (tag : Nat) (t : NTerm) (sign : Bool) (ht : (tag,.row oracle t sign)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph 0 a l))
    (hG : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (ha : Derives B truth Γ (active lt x)) :
    Derives B truth Γ (if sign then active lt y else .arith eq [y,.num 0] true) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 4,.var 5)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (graphAtom (envTermPR t) [.var 0] (.var 3))
      (imp (keyGraph 0 (.var 3) (.var 4)) (imp (active lt (.var 2))
        (if sign then active lt (.var 5) else .arith eq [.var 5,.num 0] true))))⟩
  let τ : Nat→NTerm:=fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>l | 5=>y | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ):=b.node r hr hl tag (.row oracle t sign) ht c
    (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
      change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y] at hp
      by_cases he:p=tableCell i lt b.rel r k x
      · subst p; exact hx
      · have he':p=tableCell i lt b.rel r l y:=by simpa [he] using hp
        subst p; exact hy)
  cases sign <;>
    change Derives B truth Γ (imp (keyGraph tag e k) (imp (graphAtom (envTermPR t) [e] a) (imp (keyGraph 0 a l) (imp (active lt x) _)))) at d <;>
    exact impElim (impElim (impElim (impElim d hK) hG) hL) ha

noncomputable def OracleReverseBank.rootActive (b : OracleReverseBank B truth i j lt eq oracle F)
    (r a e k z : NTerm) (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hG : Derives B truth Γ (graphAtom pathSingletonPR [a] e)) (hK : Derives B truth Γ (keyGraph 1 e k))
    (hA : Derives B truth Γ (tableCell i lt b.rel r (.num 0) a))
    (hZ : Derives B truth Γ (tableCell i lt b.rel r k z)) :
    Derives B truth Γ (active lt z) := by
  let τ : Nat→NTerm:=fun | 0=>a | 1=>e | 2=>k | 3=>z | _=>.num 0
  have d : Derives B truth Γ ((rootClause lt).result.subst τ):=b.clause r hr hl (rootClause lt)
    List.mem_cons_self τ (fun p hp=>by
      change p∈[tableCell i lt b.rel r (.num 0) a,tableCell i lt b.rel r k z] at hp
      by_cases he:p=tableCell i lt b.rel r (.num 0) a
      · subst p; exact hA
      · have he':p=tableCell i lt b.rel r k z:=by simpa [he] using hp
        subst p; exact hZ)
  change Derives B truth Γ (imp (graphAtom pathSingletonPR [a] e) (imp (keyGraph 1 e k) (active lt z))) at d
  exact impElim (impElim d hG) hK

#print axioms OracleReverseBank.oracleLiteral
#print axioms OracleReverseBank.rootActive
end ParameterFreeReaders.Buchholz.ID.ND
