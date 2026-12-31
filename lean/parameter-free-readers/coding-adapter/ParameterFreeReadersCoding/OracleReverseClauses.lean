import ParameterFreeReadersCoding.OracleReverseContext
set_option autoImplicit false
set_option maxRecDepth 1024
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (envConsPR)
open Candidates.ND (Derives hyp impElim imp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}
variable {Γ : Sequent}

noncomputable def OracleReverseBank.node (b : OracleReverseBank B truth i j lt eq oracle F)
    (r : NTerm) (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (tag : Nat) (C : Formula) (ht : (tag,C)∈oracleTasks 1 F)
    (c : OracleClause) (hc : c∈oracleNodeClauses lt eq oracle tag C) (τ : Nat→NTerm)
    (h : ∀ p∈cellRoster i lt b.rel r (c.cells.subst τ),Derives B truth Γ p) :
    Derives B truth Γ (c.result.subst τ) :=
  b.clause r hr hl c (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(tag,C),ht,hc⟩)) τ h

noncomputable def OracleReverseBank.conjLeft (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x l y : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,Formula.conj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph (tag+1) e l))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (ha : Derives B truth Γ (active lt x)) : Derives B truth Γ (active lt y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3))
      (imp (active lt (.var 2)) (active lt (.var 4))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ) := b.node r hr hl tag (.conj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y] at hp
    by_cases he:p=tableCell i lt b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i lt b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l) (imp (active lt x) (active lt y)))) at d
  exact impElim (impElim (impElim d hK) hL) ha

noncomputable def OracleReverseBank.conjRight (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x l y : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,Formula.conj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph (tag+1+oracleNodeCount A) e l))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (ha : Derives B truth Γ (active lt x)) : Derives B truth Γ (active lt y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 3))
      (imp (active lt (.var 2)) (active lt (.var 4))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ) := b.node r hr hl tag (.conj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y] at hp
    by_cases he:p=tableCell i lt b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i lt b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1+oracleNodeCount A) e l) (imp (active lt x) (active lt y)))) at d
  exact impElim (impElim (impElim d hK) hL) ha


noncomputable def OracleReverseBank.disjBranch (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x l y m z : NTerm) (tag : Nat) (A C : Formula)
    (ht : (tag,.disj A C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph (tag+1) e l))
    (hM : Derives B truth Γ (keyGraph (tag+1+oracleNodeCount A) e m))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (hz : Derives B truth Γ (tableCell i lt b.rel r m z))
    (ha : Derives B truth Γ (active lt x)) :
    Derives B truth Γ (.disj (.conj (.arith eq [x,.num 1] true) (active lt y)) (.conj (.arith eq [x,.num 2] true) (active lt z))) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3))
      (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 5))
        (imp (active lt (.var 2)) (.disj (.conj (.arith eq [.var 2,.num 1] true) (active lt (.var 4)))
          (.conj (.arith eq [.var 2,.num 2] true) (active lt (.var 6)))))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>l | 4=>y | 5=>m | 6=>z | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ) := b.node r hr hl tag (.disj A C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y,tableCell i lt b.rel r m z] at hp
    by_cases he:p=tableCell i lt b.rel r k x
    · subst p; exact hx
    by_cases he':p=tableCell i lt b.rel r l y
    · subst p; exact hy
    have he'':p=tableCell i lt b.rel r m z := by simpa [he,he'] using hp
    subst p; exact hz)
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l)
    (imp (keyGraph (tag+1+oracleNodeCount A) e m) (imp (active lt x)
      (.disj (.conj (.arith eq [x,.num 1] true) (active lt y)) (.conj (.arith eq [x,.num 2] true) (active lt z))))))) at d
  exact impElim (impElim (impElim (impElim d hK) hL) hM) ha

noncomputable def OracleReverseBank.allChild (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x a e' l y : NTerm) (tag : Nat) (C : Formula) (ht : (tag,.all C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph (tag+1) e' l))
    (hG : Derives B truth Γ (graphAtom envConsPR [a,e] e'))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (ha : Derives B truth Γ (active lt x)) : Derives B truth Γ (active lt y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 4) (.var 5))
      (imp (graphAtom envConsPR [.var 3,.var 0] (.var 4)) (imp (active lt (.var 2)) (active lt (.var 6)))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>e' | 5=>l | 6=>y | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ) := b.node r hr hl tag (.all C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y] at hp
    by_cases he:p=tableCell i lt b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i lt b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l) (imp (graphAtom envConsPR [a,e] e') (imp (active lt x) (active lt y))))) at d
  exact impElim (impElim (impElim (impElim d hK) hL) hG) ha

noncomputable def OracleReverseBank.exChild (b : OracleReverseBank B truth i j lt eq oracle F)
    (r e k x a e' l y : NTerm) (tag : Nat) (C : Formula) (ht : (tag,.ex C)∈oracleTasks 1 F)
    (hr : .row i r false∈Γ) (hl : graphAtom lengthPR [r] (.num 1)∈Γ)
    (hK : Derives B truth Γ (keyGraph tag e k)) (hL : Derives B truth Γ (keyGraph (tag+1) e' l))
    (hG : Derives B truth Γ (graphAtom envConsPR [a,e] e'))
    (hx : Derives B truth Γ (tableCell i lt b.rel r k x)) (hy : Derives B truth Γ (tableCell i lt b.rel r l y))
    (ha : Derives B truth Γ (.arith eq [x,a.succ] true)) : Derives B truth Γ (active lt y) := by
  let c : OracleClause:=⟨[(.var 1,.var 2),(.var 5,.var 6)],
    imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 4) (.var 5))
      (imp (graphAtom envConsPR [.var 3,.var 0] (.var 4)) (imp (Formula.arith eq [.var 2,(.var 3 : NTerm).succ] true) (active lt (.var 6)))))⟩
  let τ : Nat→NTerm := fun | 0=>e | 1=>k | 2=>x | 3=>a | 4=>e' | 5=>l | 6=>y | _=>.num 0
  have d : Derives B truth Γ (c.result.subst τ) := b.node r hr hl tag (.ex C) ht c (by simp [oracleNodeClauses,c]) τ (fun p hp=>by
    change p∈[tableCell i lt b.rel r k x,tableCell i lt b.rel r l y] at hp
    by_cases he:p=tableCell i lt b.rel r k x
    · subst p; exact hx
    · have he':p=tableCell i lt b.rel r l y:=by simpa [he] using hp
      subst p; exact hy)
  change Derives B truth Γ (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l) (imp (graphAtom envConsPR [a,e] e') (imp (.arith eq [x,a.succ] true) (active lt y))))) at d
  exact impElim (impElim (impElim (impElim d hK) hL) hG) ha

#print axioms OracleReverseBank.disjBranch
#print axioms OracleReverseBank.exChild
end ParameterFreeReaders.Buchholz.ID.ND
