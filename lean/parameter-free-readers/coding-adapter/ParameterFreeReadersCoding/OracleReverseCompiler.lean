import ParameterFreeReadersCoding.OracleReverseAtom
import ParameterFreeReadersCoding.OracleReverseHeader
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

/-- Actual finite source truth extraction follows the fixed formula's
syntax. Every induction step reads only actual definitive entries and
the already checked local table clauses. -/
noncomputable def reverseCompiler (b : OracleReverseBank B truth i j lt eq oracle F)
    (C : Formula) (tag : Nat) (h : (tag,C)∈oracleTasks 1 F) : ReverseValid b tag C := by
  induction C generalizing tag with
  | arith s ts p=>exact reverseOther b tag _ h (by simp [oracleNodeClauses]) (fun W e=>envArithNoReplace s ts p e oracle W)
  | row k t p=>
    by_cases he:k=oracle
    · subst k; exact reverseOracle b tag t p h
    · exact reverseOther b tag _ h (by simp [oracleNodeClauses,he]) (fun W e=>envRowNoReplace k oracle he W t e p)
  | conj A C ihA ihC=>
    exact reverseConj b tag A C h (ihA _ (oracleTaskLeft 1 F A C tag true h))
      (ihC _ (oracleTaskRight 1 F A C tag true h))
  | disj A C ihA ihC=>
    exact reverseDisj b tag A C h (ihA _ (oracleTaskLeft 1 F A C tag false h))
      (ihC _ (oracleTaskRight 1 F A C tag false h))
  | all C ih=>exact reverseAll b tag C h (ih _ (oracleTaskQuant 1 F C tag true h))
  | ex C ih=>exact reverseEx b tag C h (ih _ (oracleTaskQuant 1 F C tag false h))

/-- A missing row member at the singleton root directly supplies an
arithmetic witness oracle whose finite formula is true. -/
noncomputable def analyticRootTruth (b : OracleReverseBank B truth i j lt eq oracle F) (r a : NTerm) :
    Derives B truth [.row i r false,graphAtom pathSingletonPR [a] r]
      (envEvalOracle F oracle (canonicalOracle i lt b.rel r) r) := by
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  change Derives B truth Γ _
  apply b.withEntry r r 1 List.mem_cons_self
  rw [reverseEvalShift,reverseEvalShift]
  simp only [List.map_cons,List.map_nil,Formula.rename,graphRename]
  let r₂:=shiftT2 r; let a₂:=shiftT2 a
  let k : NTerm:=.var 1; let z : NTerm:=.var 0
  let Δ:=[tableCell i lt b.rel r₂ k z,keyGraph 1 r₂ k,.row i r₂ false,graphAtom pathSingletonPR [a₂] r₂]
  change Derives B truth Δ (envEvalOracle F oracle (canonicalOracle i lt b.rel r₂) r₂)
  have hr : .row i r₂ false∈Δ:=by simp [Δ]
  have hg : Derives B truth Δ (graphAtom pathSingletonPR [a₂] r₂):=hyp (by simp [Δ])
  have hl : Derives B truth Δ (graphAtom lengthPR [r₂] (.num 1)) :=
    useSequent [graphAtom pathSingletonPR [a₂] r₂] (pathSingletonLength b.parity a₂ r₂) (fun p hp=>by
      have he:=List.mem_singleton.mp hp; subst p; exact hg)
  -- Use a source cut to add the actual length fact needed by the
  -- canonical local clause rule.
  let L:=graphAtom lengthPR [r₂] (.num 1)
  apply Candidates.discharge [L] _ (fun p hp=>by have he:=List.mem_singleton.mp hp; subst p; exact hl)
  let Δ':=L::Δ
  change Derives B truth Δ' (envEvalOracle F oracle (canonicalOracle i lt b.rel r₂) r₂)
  have hG : Derives B truth Δ' (graphAtom pathSingletonPR [a₂] r₂):=hyp (by simp [Δ',Δ])
  have hA:=useTwo (b.header r₂ a₂) (hyp (Γ:=Δ') (by simp [Δ',Δ])) hG
  have hK : Derives B truth Δ' (keyGraph 1 r₂ k):=hyp (by simp [Δ',Δ])
  have hZ : Derives B truth Δ' (tableCell i lt b.rel r₂ k z):=hyp (by simp [Δ',Δ])
  have ha:=b.rootActive r₂ a₂ r₂ k z (Γ:=Δ') (by simp [Δ',Δ]) (by simp [Δ',L]) hG hK hA hZ
  exact reverseUse b 1 F (reverseCompiler b F 1 (oracleTaskSelf 1 F)) r₂ r₂ k z
    (by simp [Δ',Δ]) (by simp [Δ',L]) hK hZ ha

#print axioms reverseCompiler
#print axioms analyticRootTruth
end ParameterFreeReaders.Buchholz.ID.ND
