import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProof
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleCell
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskTotal
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskTruth
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ParameterFreeReaders.PackedWords (lengthPR)
structure ReadyOracleReverseBank (B : Bank) (history : PR 2) (op : PR 3)
    (i j oracle : Nat) (F : Formula) where
  base : OracleReverseBank B (runtimeTruth history op) i j ltSymbol eqSymbol oracle F
  withEntry : ∀ (r e : NTerm) (tag : Nat) {Γ : Sequent} {q : Formula}
    (_ : .row i r false∈Γ),
    ReadyProof.D B history op (tableCell i ltSymbol base.rel (shiftT2 r) (.var 1) (.var 0)::
      keyGraph tag (shiftT2 e) (.var 1)::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      ((q.rename Nat.succ).rename Nat.succ) → ReadyProof.D B history op Γ q
  clause : ∀ (r : NTerm) {Γ : Sequent} (_ : .row i r false∈Γ)
    (_ : graphAtom lengthPR [r] (.num 1)∈Γ) (c : OracleClause) (_ : c∈analyticClauses ltSymbol eqSymbol oracle F)
    (τ : Nat→NTerm),
    (∀ p∈cellRoster i ltSymbol base.rel r (c.cells.subst τ),ReadyProof.D B history op Γ p) →
    ReadyProof.D B history op Γ (c.result.subst τ)
  header : ∀ r a,ReadyProof.D B history op [.row i r false,graphAtom pathSingletonPR [a] r]
    (tableCell i ltSymbol base.rel r (.num 0) a)
  zeroTask : ∀ r e k tag,ReadyProof.D B history op [keyGraph tag e k,tableCell i ltSymbol base.rel r k (.num 0)]
    (canonicalTask i ltSymbol base.rel r tag e).neg
  cellTransport : ∀ r j x y,ReadyProof.D B history op [tableCell i ltSymbol base.rel r j x,.arith eqSymbol [x,y] true]
    (tableCell i ltSymbol base.rel r j y)
namespace ReadyOracleReverseBank
variable {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}
abbrev rel (b : ReadyOracleReverseBank B history op i j oracle F) := b.base.rel
theorem relScope (b : ReadyOracleReverseBank B history op i j oracle F) : ∀ n∈b.rel.free,n<2 := b.base.relScope
abbrev parity (b : ReadyOracleReverseBank B history op i j oracle F) : GraphParity (runtimeTruth history op) := b.base.parity
theorem hLt (b : ReadyOracleReverseBank B history op i j oracle F) : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y := b.base.hLt
theorem hEq (b : ReadyOracleReverseBank B history op i j oracle F) : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y := b.base.hEq
end ReadyOracleReverseBank
variable {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}
abbrev reverseBaseR (b : ReadyOracleReverseBank B history op i j oracle F) (r e k x : NTerm) (tag : Nat) : Sequent :=
  reverseBase b.base r e k x tag
abbrev ReverseValidR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (C : Formula) : Type :=
  ∀ r e k x, ReadyProof.D B history op (reverseBaseR b r e k x tag) (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r) e)
theorem reverseBaseRenameR (b : ReadyOracleReverseBank B history op i j oracle F) (r e k x : NTerm) (tag : Nat) :
    (reverseBaseR b r e k x tag).map (Formula.rename Nat.succ)=
      reverseBaseR b (r.rename Nat.succ) (e.rename Nat.succ) (k.rename Nat.succ) (x.rename Nat.succ) tag :=
  reverseBaseRename b.base r e k x tag
theorem reverseEvalShiftR (b : ReadyOracleReverseBank B history op i j oracle F) (C : Formula) (r e : NTerm) :
    (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r) e).rename Nat.succ=
      envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel (r.rename Nat.succ)) (e.rename Nat.succ) :=
  reverseEvalShift b.base C r e

section
open Candidates.ND (imp)
variable {Γ : Sequent}
noncomputable def ReadyOracleReverseBank.node (b : ReadyOracleReverseBank B history op i j oracle F)
    (r : NTerm) (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (tag : Nat) (C : Formula) (ht : (tag,C)∈oracleTasks 1 F)
    (c : OracleClause) (hc : c∈oracleNodeClauses ltSymbol eqSymbol oracle tag C) (τ : Nat→NTerm)
    (h : ∀ p∈cellRoster i ltSymbol b.rel r (c.cells.subst τ),ReadyProof.D B history op Γ p) :
    ReadyProof.D B history op Γ (c.result.subst τ) :=
  b.clause r hr hl c (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(tag,C),ht,hc⟩)) τ h

noncomputable def ReadyOracleReverseBank.conjLeft (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x l y : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,Formula.conj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph (tag+1) e l))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) : ReadyProof.D B history op Γ (active ltSymbol y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3))
      (imp (active ltSymbol (.var 2)) (active ltSymbol (.var 4))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ) := b.node r hr hl tag (.conj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y] at hp
    by_cases he:p=tableCell i ltSymbol b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i ltSymbol b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l) (imp (active ltSymbol x) (active ltSymbol y)))) at d
  exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hL) ha

noncomputable def ReadyOracleReverseBank.conjRight (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x l y : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,Formula.conj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph (tag+1+oracleNodeCount A) e l))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) : ReadyProof.D B history op Γ (active ltSymbol y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 3))
      (imp (active ltSymbol (.var 2)) (active ltSymbol (.var 4))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ) := b.node r hr hl tag (.conj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y] at hp
    by_cases he:p=tableCell i ltSymbol b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i ltSymbol b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1+oracleNodeCount A) e l) (imp (active ltSymbol x) (active ltSymbol y)))) at d
  exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hL) ha


noncomputable def ReadyOracleReverseBank.disjBranch (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x l y m z : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,.disj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph (tag+1) e l))
    (hM : ReadyProof.D B history op Γ (keyGraph (tag+1+oracleNodeCount A) e m))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (hz : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r m z))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) :
    ReadyProof.D B history op Γ (.disj (.conj (.arith eqSymbol [x,.num 1] true) (active ltSymbol y)) (.conj (.arith eqSymbol [x,.num 2] true) (active ltSymbol z))) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3))
      (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 5))
        (imp (active ltSymbol (.var 2)) (.disj (.conj (.arith eqSymbol [.var 2,.num 1] true) (active ltSymbol (.var 4)))
          (.conj (.arith eqSymbol [.var 2,.num 2] true) (active ltSymbol (.var 6)))))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | 5=>m | 6=>z | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ) := b.node r hr hl tag (.disj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y,tableCell i ltSymbol b.rel r m z] at hp
    by_cases he:p=tableCell i ltSymbol b.rel r k x
    · subst p; exact hx
    by_cases he':p=tableCell i ltSymbol b.rel r l y
    · subst p; exact hy
    have he'':p=tableCell i ltSymbol b.rel r m z := by simpa [he,he'] using hp
    subst p; exact hz)
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l)
    (imp (keyGraph (tag+1+oracleNodeCount A) e m) (imp (active ltSymbol x)
      (.disj (.conj (.arith eqSymbol [x,.num 1] true) (active ltSymbol y)) (.conj (.arith eqSymbol [x,.num 2] true) (active ltSymbol z))))))) at d
  exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hL) hM) ha

noncomputable def ReadyOracleReverseBank.allChild (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x a e' l y : NTerm) (tag : Nat) (C : Formula) (ht : (tag,.all C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph (tag+1) e' l))
    (hG : ReadyProof.D B history op Γ (graphAtom envConsPR [a,e] e'))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) : ReadyProof.D B history op Γ (active ltSymbol y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 4) (.var 5))
      (imp (graphAtom envConsPR [.var 3,.var 0] (.var 4)) (imp (active ltSymbol (.var 2)) (active ltSymbol (.var 6)))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>e' | 5=>l | 6=>y | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ) := b.node r hr hl tag (.all C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y] at hp
    by_cases he:p=tableCell i ltSymbol b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i ltSymbol b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l) (imp (graphAtom envConsPR [a,e] e') (imp (active ltSymbol x) (active ltSymbol y))))) at d
  exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hL) hG) ha

noncomputable def ReadyOracleReverseBank.exChild (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x a e' l y : NTerm) (tag : Nat) (C : Formula) (ht : (tag,.ex C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph (tag+1) e' l))
    (hG : ReadyProof.D B history op Γ (graphAtom envConsPR [a,e] e'))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (ha : ReadyProof.D B history op Γ (.arith eqSymbol [x,a.succ] true)) : ReadyProof.D B history op Γ (active ltSymbol y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 4) (.var 5))
      (imp (graphAtom envConsPR [.var 3,.var 0] (.var 4)) (imp (Formula.arith eqSymbol [.var 2,(.var 3 : NTerm).succ] true) (active ltSymbol (.var 6)))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>e' | 5=>l | 6=>y | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ) := b.node r hr hl tag (.ex C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y] at hp
    by_cases he:p=tableCell i ltSymbol b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i ltSymbol b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l) (imp (graphAtom envConsPR [a,e] e') (imp (.arith eqSymbol [x,a.succ] true) (active ltSymbol y))))) at d
  exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hL) hG) ha


end

section
open Candidates.ND (imp)
variable {Γ : Sequent}
noncomputable def ReadyOracleReverseBank.otherLiteral (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x : NTerm) (tag : Nat) (C : Formula) (ht : (tag,C)∈oracleTasks 1 F)
    (hc : ⟨[(.var 1,.var 2)],imp (keyGraph tag (.var 0) (.var 1))
      (imp (active ltSymbol (.var 2)) (envEval C (.var 0)))⟩∈oracleNodeClauses ltSymbol eqSymbol oracle tag C)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) : ReadyProof.D B history op Γ (envEval C e) := by
  let c : OracleClause := ⟨[(.var 1,.var 2)],imp (keyGraph tag (.var 0) (.var 1))
    (imp (active ltSymbol (.var 2)) (envEval C (.var 0)))⟩
  let τ : Nat→NTerm:=fun | 0=>e | 1=>k | 2=>x | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ):=b.node r hr hl tag C ht c hc τ (fun p hp=>by
    have hh:p=tableCell i ltSymbol b.rel r k x:=List.mem_singleton.mp hp
    subst p; exact hx)
  unfold c at d
  simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst] at d
  change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (active ltSymbol x) (envEval C e))) at d
  exact ReadyProof.impElim (ReadyProof.impElim d hK) ha

noncomputable def ReadyOracleReverseBank.oracleLiteral (b : ReadyOracleReverseBank B history op i j oracle F)
    (r e k x a l y : NTerm) (tag : Nat) (t : NTerm) (sign : Bool) (ht : (tag,.row oracle t sign)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hL : ReadyProof.D B history op Γ (keyGraph 0 a l))
    (hG : ReadyProof.D B history op Γ (graphAtom (envTermPR t) [e] a))
    (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x)) (hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r l y))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) :
    ReadyProof.D B history op Γ (if sign then active ltSymbol y else .arith eqSymbol [y,.num 0] true) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 4,.var 5)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (graphAtom (envTermPR t) [.var 0] (.var 3))
      (imp (keyGraph 0 (.var 3) (.var 4)) (imp (active ltSymbol (.var 2))
        (if sign then active ltSymbol (.var 5) else .arith eqSymbol [.var 5,.num 0] true))))⟩
  let τ : Nat→NTerm:=fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>l | 5=>y | _=>.num 0
  have d : ReadyProof.D B history op Γ (c.result.subst τ):=b.node r hr hl tag (.row oracle t sign) ht c
    (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
      change p∈[tableCell i ltSymbol b.rel r k x,tableCell i ltSymbol b.rel r l y] at hp
      by_cases he:p=tableCell i ltSymbol b.rel r k x
      · subst p; exact hx
      · have he':p=tableCell i ltSymbol b.rel r l y:=by simpa [he] using hp
        subst p; exact hy)
  cases sign <;>
    change ReadyProof.D B history op Γ (imp (keyGraph tag e k) (imp (graphAtom (envTermPR t) [e] a) (imp (keyGraph 0 a l) (imp (active ltSymbol x) _)))) at d <;>
    exact ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim (ReadyProof.impElim d hK) hG) hL) ha

noncomputable def ReadyOracleReverseBank.rootActive (b : ReadyOracleReverseBank B history op i j oracle F)
    (r a e k z : NTerm) (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hG : ReadyProof.D B history op Γ (graphAtom pathSingletonPR [a] e)) (hK : ReadyProof.D B history op Γ (keyGraph 1 e k))
    (hA : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r (.num 0) a))
    (hZ : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k z)) :
    ReadyProof.D B history op Γ (active ltSymbol z) := by
  let τ : Nat→NTerm:=fun | 0=>a | 1=>e | 2=>k | 3=>z | _=>.num 0
  have d : ReadyProof.D B history op Γ ((rootClause ltSymbol).result.subst τ):=b.clause r hr hl (rootClause ltSymbol)
    List.mem_cons_self τ (fun p hp=>by
      change p∈[tableCell i ltSymbol b.rel r (.num 0) a,tableCell i ltSymbol b.rel r k z] at hp
      by_cases he:p=tableCell i ltSymbol b.rel r (.num 0) a
      · subst p; exact hA
      · have he':p=tableCell i ltSymbol b.rel r k z:=by simpa [he] using hp
        subst p; exact hZ)
  change ReadyProof.D B history op Γ (imp (graphAtom pathSingletonPR [a] e) (imp (keyGraph 1 e k) (active ltSymbol z))) at d
  exact ReadyProof.impElim (ReadyProof.impElim d hG) hK


end

section
open Candidates.ND (imp)
variable {Γ : Sequent}
noncomputable def reverseUseR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (C : Formula)
    (d : ReverseValidR b tag C) (r e k x : NTerm) {Γ : Sequent}
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : ReadyProof.D B history op Γ (keyGraph tag e k)) (hx : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r k x))
    (ha : ReadyProof.D B history op Γ (active ltSymbol x)) :
    ReadyProof.D B history op Γ (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r) e) := by
  apply ReadyProof.useSequent (reverseBaseR b r e k x tag) (d r e k x)
  intro p hp
  by_cases he:p=.row i r false
  · subst p; exact ReadyProof.hyp hr
  by_cases he':p=graphAtom lengthPR [r] (.num 1)
  · subst p; exact ReadyProof.hyp hl
  by_cases he'':p=keyGraph tag e k
  · subst p; exact hK
  by_cases he''':p=tableCell i ltSymbol b.rel r k x
  · subst p; exact hx
  have h:p=active ltSymbol x:=by simpa [reverseBaseR,reverseBase,he,he',he'',he'''] using hp
  subst p; exact ha


end

#print axioms ReadyOracleReverseBank.exChild
end ParameterFreeReaders.Buchholz.ID.ND
