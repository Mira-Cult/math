import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseBuilders
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge Aperture.Code PRSource
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank} {history : PR 2} {op : PR 3} {i j oracle : Nat} {F : Formula}

noncomputable def reverseConjLeftR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (d : ReverseValidR b (tag+1) A)
    (r e k x : NTerm) :
    ReadyProof.D B history op (reverseBaseR b r e k x tag) (envEvalOracle A oracle (canonicalOracle i ltSymbol b.rel r) e) := by
  apply b.withEntry r e (tag+1) (by simp [reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR,reverseBaseRenameR,reverseBaseRenameR]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₂ l y::keyGraph (tag+1) e₂ l::reverseBaseR b r₂ e₂ k₂ x₂ tag
  change ReadyProof.D B history op Γ (envEvalOracle A oracle (canonicalOracle i ltSymbol b.rel r₂) e₂)
  have ha := b.conjLeft r₂ e₂ k₂ x₂ l y tag A C ht
    (Γ:=Γ) (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp List.mem_cons_self) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  exact reverseUseR b (tag+1) A d r₂ e₂ l y (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ReadyProof.hyp List.mem_cons_self) ha

noncomputable def reverseConjRightR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (d : ReverseValidR b (tag+1+oracleNodeCount A) C)
    (r e k x : NTerm) :
    ReadyProof.D B history op (reverseBaseR b r e k x tag) (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r) e) := by
  apply b.withEntry r e (tag+1+oracleNodeCount A) (by simp [reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR,reverseBaseRenameR,reverseBaseRenameR]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₂ l y::keyGraph (tag+1+oracleNodeCount A) e₂ l::reverseBaseR b r₂ e₂ k₂ x₂ tag
  change ReadyProof.D B history op Γ (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r₂) e₂)
  have ha := b.conjRight r₂ e₂ k₂ x₂ l y tag A C ht
    (Γ:=Γ) (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp List.mem_cons_self) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  exact reverseUseR b (tag+1+oracleNodeCount A) C d r₂ e₂ l y (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ReadyProof.hyp List.mem_cons_self) ha

noncomputable def reverseConjR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (dA : ReverseValidR b (tag+1) A)
    (dC : ReverseValidR b (tag+1+oracleNodeCount A) C) : ReverseValidR b tag (.conj A C) :=
  fun r e k x=>ReadyProof.andIntro (reverseConjLeftR b tag A C ht dA r e k x)
    (reverseConjRightR b tag A C ht dC r e k x)


noncomputable def reverseDisjR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.disj A C)∈oracleTasks 1 F) (dA : ReverseValidR b (tag+1) A)
    (dC : ReverseValidR b (tag+1+oracleNodeCount A) C) : ReverseValidR b tag (.disj A C) := by
  intro r e k x
  apply b.withEntry r e (tag+1) (by simp [reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR,reverseBaseRenameR,reverseBaseRenameR]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let Γ₁:=tableCell i ltSymbol b.rel r₂ (.var 1) (.var 0)::keyGraph (tag+1) e₂ (.var 1)::reverseBaseR b r₂ e₂ k₂ x₂ tag
  change ReadyProof.D B history op Γ₁ (envEvalOracle (.disj A C) oracle (canonicalOracle i ltSymbol b.rel r₂) e₂)
  apply b.withEntry r₂ e₂ (tag+1+oracleNodeCount A) (by simp [Γ₁,reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR]
  simp only [Γ₁,List.map_cons,tableCellRename _ _ _ b.relScope,keyRename,reverseBaseRenameR]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let l : NTerm:=.var 3; let y : NTerm:=.var 2
  let m : NTerm:=.var 1; let z : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₄ m z::keyGraph (tag+1+oracleNodeCount A) e₄ m::
    tableCell i ltSymbol b.rel r₄ l y::keyGraph (tag+1) e₄ l::reverseBaseR b r₄ e₄ k₄ x₄ tag
  change ReadyProof.D B history op Γ (envEvalOracle (.disj A C) oracle (canonicalOracle i ltSymbol b.rel r₄) e₄)
  have hd:=b.disjBranch r₄ e₄ k₄ x₄ l y m z tag A C ht (Γ:=Γ)
    (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp List.mem_cons_self)
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  rw [envOracleDisj]
  apply ReadyProof.orElim hd
  · apply ReadyProof.orLeft
    exact reverseUseR b (tag+1) A dA r₄ e₄ l y (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
      (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.andRight (ReadyProof.hyp List.mem_cons_self))
  · apply ReadyProof.orRight
    exact reverseUseR b (tag+1+oracleNodeCount A) C dC r₄ e₄ m z (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
      (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.andRight (ReadyProof.hyp List.mem_cons_self))


noncomputable def reverseAllR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,.all C)∈oracleTasks 1 F) (d : ReverseValidR b (tag+1) C) : ReverseValidR b tag (.all C) := by
  intro r e k x
  apply oracleAllIntroR
  rw [canonicalOracleShift _ _ _ b.relScope,canonicalOracleShift _ _ _ b.relScope,
    reverseBaseRenameR,reverseBaseRenameR]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let Γ₁:=graphAtom envConsPR [.var 1,e₂] (.var 0)::reverseBaseR b r₂ e₂ k₂ x₂ tag
  change ReadyProof.D B history op Γ₁ (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r₂) (.var 0))
  apply b.withEntry r₂ (.var 0) (tag+1) (by simp [Γ₁,reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRenameR]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let a : NTerm:=.var 3; let e' : NTerm:=.var 2
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₄ l y::keyGraph (tag+1) e' l::
    graphAtom envConsPR [a,e₄] e'::reverseBaseR b r₄ e₄ k₄ x₄ tag
  change ReadyProof.D B history op Γ (envEvalOracle C oracle (canonicalOracle i ltSymbol b.rel r₄) e')
  have ha:=b.allChild r₄ e₄ k₄ x₄ a e' l y tag C ht (Γ:=Γ)
    (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase]) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp List.mem_cons_self) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  exact reverseUseR b (tag+1) C d r₄ e' l y (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ReadyProof.hyp List.mem_cons_self) ha


noncomputable def reverseExR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,.ex C)∈oracleTasks 1 F) (d : ReverseValidR b (tag+1) C) : ReverseValidR b tag (.ex C) := by
  intro r e k x
  apply withGraphR b.parity pred [x] rfl
  rw [reverseEvalShiftR,reverseBaseRenameR]
  let r₁:=r.rename Nat.succ; let e₁:=e.rename Nat.succ; let k₁:=k.rename Nat.succ; let x₁:=x.rename Nat.succ
  let Γ₁:=graphAtom pred [x₁] (.var 0)::reverseBaseR b r₁ e₁ k₁ x₁ tag
  change ReadyProof.D B history op Γ₁ (envEvalOracle (.ex C) oracle (canonicalOracle i ltSymbol b.rel r₁) e₁)
  apply withGraphR b.parity envConsPR [.var 0,e₁] rfl
  rw [reverseEvalShiftR]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRenameR]
  let r₂:=r₁.rename Nat.succ; let e₂:=e₁.rename Nat.succ; let k₂:=k₁.rename Nat.succ; let x₂:=x₁.rename Nat.succ
  let Γ₂:=graphAtom envConsPR [.var 1,e₂] (.var 0)::graphAtom pred [x₂] (.var 1)::reverseBaseR b r₂ e₂ k₂ x₂ tag
  change ReadyProof.D B history op Γ₂ (envEvalOracle (.ex C) oracle (canonicalOracle i ltSymbol b.rel r₂) e₂)
  apply b.withEntry r₂ (.var 0) (tag+1) (by simp [Γ₂,reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR]
  simp only [Γ₂,List.map_cons,graphRename,reverseBaseRenameR]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let a : NTerm:=.var 3; let e' : NTerm:=.var 2; let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₄ l y::keyGraph (tag+1) e' l::graphAtom envConsPR [a,e₄] e'::
    graphAtom pred [x₄] a::reverseBaseR b r₄ e₄ k₄ x₄ tag
  change ReadyProof.D B history op Γ (envEvalOracle (.ex C) oracle (canonicalOracle i ltSymbol b.rel r₄) e₄)
  have he : ReadyProof.D B history op Γ (.arith eqSymbol [x₄,a.succ] true) :=
    useTwoR ⟨selectedNumeral b.parity ltSymbol eqSymbol b.hLt b.hEq x₄ a,by apply PRAReady.selectedNumeral⟩ (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  have hG : ReadyProof.D B history op Γ (graphAtom envConsPR [a,e₄] e'):=ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])
  have ha:=b.exChild r₄ e₄ k₄ x₄ a e' l y tag C ht (Γ:=Γ)
    (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) hG
    (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) (ReadyProof.hyp List.mem_cons_self) he
  have hC:=reverseUseR b (tag+1) C d r₄ e' l y (Γ:=Γ) (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase])
    (ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ReadyProof.hyp List.mem_cons_self) ha
  let W:=canonicalOracle i ltSymbol b.rel r₄
  have hS:=taskExIntroR oracle W C e₄ x₄ a e' Γ he hG hC
  exact ReadyProof.useSequent [taskActiveSpec eqSymbol oracle W (.ex C) e₄ x₄] ⟨taskActiveTruth eqSymbol oracle W (.ex C) e₄ x₄,by apply taskActiveTruth_ready⟩
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact hS)


noncomputable def reverseOtherR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,C)∈oracleTasks 1 F)
    (hc : ⟨[(.var 1,.var 2)], Candidates.ND.imp (keyGraph tag (.var 0) (.var 1))
      (Candidates.ND.imp (active ltSymbol (.var 2)) (envEval C (.var 0)))⟩∈oracleNodeClauses ltSymbol eqSymbol oracle tag C)
    (h : ∀ W e,envEvalOracle C oracle W e=envEval C e) : ReverseValidR b tag C := by
  intro r e k x
  rw [h]
  exact b.otherLiteral r e k x tag C ht hc (by simp [reverseBaseR,reverseBase]) (by simp [reverseBaseR,reverseBase])
    (ReadyProof.hyp (by simp [reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [reverseBaseR,reverseBase])) (ReadyProof.hyp (by simp [reverseBaseR,reverseBase]))

noncomputable def reverseOracleR (b : ReadyOracleReverseBank B history op i j oracle F) (tag : Nat) (t : NTerm) (sign : Bool)
    (ht : (tag,.row oracle t sign)∈oracleTasks 1 F) : ReverseValidR b tag (.row oracle t sign) := by
  intro r e k x
  apply withGraphR b.parity (envTermPR t) [e] rfl
  rw [reverseEvalShiftR,reverseBaseRenameR]
  let r₁:=r.rename Nat.succ; let e₁:=e.rename Nat.succ; let k₁:=k.rename Nat.succ; let x₁:=x.rename Nat.succ
  let Γ₁:=graphAtom (envTermPR t) [e₁] (.var 0)::reverseBaseR b r₁ e₁ k₁ x₁ tag
  change ReadyProof.D B history op Γ₁ (envEvalOracle (.row oracle t sign) oracle (canonicalOracle i ltSymbol b.rel r₁) e₁)
  apply b.withEntry r₁ (.var 0) 0 (by simp [Γ₁,reverseBaseR,reverseBase])
  rw [reverseEvalShiftR,reverseEvalShiftR]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRenameR]
  let r₃:=shiftT2 r₁; let e₃:=shiftT2 e₁; let k₃:=shiftT2 k₁; let x₃:=shiftT2 x₁
  let a : NTerm:=.var 2; let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i ltSymbol b.rel r₃ l y::keyGraph 0 a l::graphAtom (envTermPR t) [e₃] a::reverseBaseR b r₃ e₃ k₃ x₃ tag
  change ReadyProof.D B history op Γ (envEvalOracle (.row oracle t sign) oracle (canonicalOracle i ltSymbol b.rel r₃) e₃)
  have hG : ReadyProof.D B history op Γ (graphAtom (envTermPR t) [e₃] a):=ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])
  have hL : ReadyProof.D B history op Γ (keyGraph 0 a l):=ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hy : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r₃ l y):=ReadyProof.hyp List.mem_cons_self
  have hd:=b.oracleLiteral r₃ e₃ k₃ x₃ a l y tag t sign ht (Γ:=Γ)
    (by simp [Γ,reverseBaseR,reverseBase]) (by simp [Γ,reverseBaseR,reverseBase]) (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
    hL hG (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase])) hy (ReadyProof.hyp (by simp [Γ,reverseBaseR,reverseBase]))
  apply oracleAtomIntroR b.parity b.hEq _ oracle t e₃ a sign hG
  cases sign
  · have hz : ReadyProof.D B history op Γ (tableCell i ltSymbol b.rel r₃ l (.num 0)) :=
      useTwoR (b.cellTransport r₃ l y (.num 0)) hy hd
    have hn:=useTwoR (b.zeroTask r₃ a l 0) hL hz
    simp only [Formula.replace,ite_true]
    rw [canonicalOracleAt _ _ _ b.relScope]
    exact hn
  · have hp:=canonicalTaskIntroR i b.rel b.relScope r₃ a l y 0 hL hy hd
    simp only [Formula.replace,ite_true]
    rw [canonicalOracleAt _ _ _ b.relScope]
    exact hp


noncomputable def reverseCompilerR (b : ReadyOracleReverseBank B history op i j oracle F)
    (C : Formula) (tag : Nat) (h : (tag,C)∈oracleTasks 1 F) : ReverseValidR b tag C := by
  induction C generalizing tag with
  | arith s ts p=>exact reverseOtherR b tag _ h (by simp [oracleNodeClauses]) (fun W e=>envArithNoReplace s ts p e oracle W)
  | row k t p=>
    by_cases he:k=oracle
    · subst k; exact reverseOracleR b tag t p h
    · exact reverseOtherR b tag _ h (by simp [oracleNodeClauses,he]) (fun W e=>envRowNoReplace k oracle he W t e p)
  | conj A C ihA ihC=>
    exact reverseConjR b tag A C h (ihA _ (oracleTaskLeft 1 F A C tag true h))
      (ihC _ (oracleTaskRight 1 F A C tag true h))
  | disj A C ihA ihC=>
    exact reverseDisjR b tag A C h (ihA _ (oracleTaskLeft 1 F A C tag false h))
      (ihC _ (oracleTaskRight 1 F A C tag false h))
  | all C ih=>exact reverseAllR b tag C h (ih _ (oracleTaskQuant 1 F C tag true h))
  | ex C ih=>exact reverseExR b tag C h (ih _ (oracleTaskQuant 1 F C tag false h))

/-- A missing row member at the singleton root directly supplies an
arithmetic witness oracle whose finite formula is true. -/
noncomputable def analyticRootTruthR (b : ReadyOracleReverseBank B history op i j oracle F) (r a : NTerm) :
    ReadyProof.D B history op [.row i r false,graphAtom pathSingletonPR [a] r]
      (envEvalOracle F oracle (canonicalOracle i ltSymbol b.rel r) r) := by
  let Γ:=[.row i r false,graphAtom pathSingletonPR [a] r]
  change ReadyProof.D B history op Γ _
  apply b.withEntry r r 1 List.mem_cons_self
  rw [reverseEvalShiftR,reverseEvalShiftR]
  simp only [List.map_cons,List.map_nil,Formula.rename,graphRename]
  let r₂:=shiftT2 r; let a₂:=shiftT2 a
  let k : NTerm:=.var 1; let z : NTerm:=.var 0
  let Δ:=[tableCell i ltSymbol b.rel r₂ k z,keyGraph 1 r₂ k,.row i r₂ false,graphAtom pathSingletonPR [a₂] r₂]
  change ReadyProof.D B history op Δ (envEvalOracle F oracle (canonicalOracle i ltSymbol b.rel r₂) r₂)
  have hr : .row i r₂ false∈Δ:=by simp [Δ]
  have hg : ReadyProof.D B history op Δ (graphAtom pathSingletonPR [a₂] r₂):=ReadyProof.hyp (by simp [Δ])
  have hl : ReadyProof.D B history op Δ (graphAtom lengthPR [r₂] (.num 1)) :=
    ReadyProof.useSequent [graphAtom pathSingletonPR [a₂] r₂] ⟨pathSingletonLength b.parity a₂ r₂,by apply PRAReady.pathSingletonLength⟩ (fun p hp=>by
      have he:=List.mem_singleton.mp hp; subst p; exact hg)
  -- Use a source cut to add the actual length fact needed by the
  -- canonical local clause rule.
  let L:=graphAtom lengthPR [r₂] (.num 1)
  apply dischargeR [L] _ (fun p hp=>by have he:=List.mem_singleton.mp hp; subst p; exact hl)
  let Δ':=L::Δ
  change ReadyProof.D B history op Δ' (envEvalOracle F oracle (canonicalOracle i ltSymbol b.rel r₂) r₂)
  have hG : ReadyProof.D B history op Δ' (graphAtom pathSingletonPR [a₂] r₂):=ReadyProof.hyp (by simp [Δ',Δ])
  have hA:=useTwoR (b.header r₂ a₂) (ReadyProof.hyp (Γ:=Δ') (by simp [Δ',Δ])) hG
  have hK : ReadyProof.D B history op Δ' (keyGraph 1 r₂ k):=ReadyProof.hyp (by simp [Δ',Δ])
  have hZ : ReadyProof.D B history op Δ' (tableCell i ltSymbol b.rel r₂ k z):=ReadyProof.hyp (by simp [Δ',Δ])
  have ha:=b.rootActive r₂ a₂ r₂ k z (Γ:=Δ') (by simp [Δ',Δ]) (by simp [Δ',L]) hG hK hA hZ
  exact reverseUseR b 1 F (reverseCompilerR b F 1 (oracleTaskSelf 1 F)) r₂ r₂ k z
    (by simp [Δ',Δ]) (by simp [Δ',L]) hK hZ ha


#print axioms analyticRootTruthR
end ParameterFreeReaders.Buchholz.ID.ND
