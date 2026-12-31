import ParameterFreeReadersCoding.CandidateBaseCases
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol prGraphTotal bindGraphClosed GraphParity)
open ND (mergeDisj)
variable {B : Bank}

def goodNatAt (i : Nat) (k : NTerm) : Formula :=
  .all (.disj (.arith 1 [.var 0] false) (retOK (codedRuntimeSymbols i) (.var 0) (k.rename Nat.succ)))

theorem goodNatAtIsGood (i : Nat) (k : NTerm) :
    (good (codedRuntimeSymbols i) (.arith 1 [.var 0] true)).at k=goodNatAt i k := by
  cases k <;> rfl

theorem retOK_rename (s : RuntimeSymbols) (v k : NTerm) (ρ : Nat→Nat) :
    (retOK s v k).rename ρ=retOK s (v.rename ρ) (k.rename ρ) := by
  rw [Formula.rename_as_subst,retOK_subst,NTerm.rename_as_subst,NTerm.rename_as_subst]

theorem goodNatRename (i : Nat) (k : NTerm) (ρ : Nat→Nat) :
    (goodNatAt i k).rename ρ=goodNatAt i (k.rename ρ) := by
  simp only [goodNatAt,Formula.rename,retOK_rename,List.map_cons,List.map_nil,NTerm.rename_comp]
  rfl

/-- Every actual draw output is a numeral return.  All replies appear
through the universal configuration-row label, not a chosen test run. -/
def drawBackGraph (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(graphOK i 21 [k]).neg,evalOK (codedRuntimeSymbols i) (.num (pack [6])) e k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 21 [k]).neg,graphOK i 11 [.num (pack [6]),e,k]]
  apply backwardGraph i stepSymbol 11 21 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 11 [pack [6],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 21 [k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,drawEvalRaw] at h2
  have hd : d=pack [1,pack [0,l],k.eval env] := by omega
  rw [truthNumReturn,hd]
  simp [unpack_pack]

/-- Exact finite source proof of the arithmetic implication from the
literal extracted return-value graph and numeral-return predicate. -/
def retValueClause (history : PR 2) (p : PR 3) (v k c : NTerm) :
    StandardProof B (runtimeTruth history p)
      [.arith 1 [v] true,.arith 21 [k,c] false,(graphAtom (field 1 (.proj 0 : PR 1)) [c] v).neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl|rfl <;> trivial
  · intro env
    let f := field 1 (.proj 0 : PR 1)
    cases hg : runtimeTruth history p (graphSymbol f) [v.eval env,c.eval env]
    · exact ⟨graphSymbol f,[v,c],false,by simp [f,graphAtom,Formula.neg],hg⟩
    · cases hn : runtimeTruth history p 21 [k.eval env,c.eval env]
      · exact ⟨21,[k,c],false,by simp,hn⟩
      · have hv := (runtimeParity history p f _ [_] rfl).mp hg
        change v.eval env=(field 1 (.proj 0 : PR 1)).eval (cons (c.eval env) Fin.elim0) at hv
        rw [fieldEval] at hv
        change v.eval env=((unpack (c.eval env))[1]?).getD 0 at hv
        exact ⟨1,[v],true,by simp,(truthNumeral _ _ _).mpr (by rw [hv];exact (truthNumReturn _ _ _ _ |>.mp hn).2)⟩

def retGraphClause (history : PR 2) (p : PR 3) (v k c : NTerm) :
    StandardProof B (runtimeTruth history p)
      [.arith 7 [v,k,c] true,.arith 21 [k,c] false,(graphAtom (field 1 (.proj 0 : PR 1)) [c] v).neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl|rfl <;> trivial
  · intro env
    let f := field 1 (.proj 0 : PR 1)
    cases hg : runtimeTruth history p (graphSymbol f) [v.eval env,c.eval env]
    · exact ⟨graphSymbol f,[v,c],false,by simp [f,graphAtom,Formula.neg],hg⟩
    · cases hn : runtimeTruth history p 21 [k.eval env,c.eval env]
      · exact ⟨21,[k,c],false,by simp,hn⟩
      · have hv := (runtimeParity history p f _ [_] rfl).mp hg
        change v.eval env=(field 1 (.proj 0 : PR 1)).eval (cons (c.eval env) Fin.elim0) at hv
        rw [fieldEval] at hv
        change v.eval env=((unpack (c.eval env))[1]?).getD 0 at hv
        exact ⟨7,[v,k,c],true,by simp,(truthRet _ _ _ _ _).mpr (by rw [hv];exact (truthNumReturn _ _ _ _ |>.mp hn).1)⟩

/-- Source derivation that a good numeral continuation accepts every
numeral return, including arbitrary internal numerical codes in a
nonstandard model. The extracted value is bound via the actual
uniform PR-graph totality theorem. -/
def goodToNumReturn (history : PR 2) (p : PR 3) (i : Nat) (k : NTerm) :
    StandardProof B (runtimeTruth history p) [(goodNatAt i k).neg,graphOK i 21 [k]] := by
  refine .weaken ?_ (StandardProof.all [(goodNatAt i k).neg] (.disj (.arith 21 [k.rename Nat.succ,.var 0] false) (.row i (.var 0) true)) ?_)
  · change Sequent.Sub [graphOK i 21 [k],(goodNatAt i k).neg] _
    simp [Sequent.Sub]
  · change StandardProof B (runtimeTruth history p)
      [.disj (.arith 21 [k.rename Nat.succ,.var 0] false) (.row i (.var 0) true),((goodNatAt i k).neg).rename Nat.succ]
    apply mergeDisj
    let Γ : Sequent := [.row i (.var 0) true,.arith 21 [k.rename Nat.succ,.var 0] false,((goodNatAt i k).neg).rename Nat.succ]
    change StandardProof B (runtimeTruth history p) Γ
    let f := field 1 (.proj 0 : PR 1)
    apply bindGraphClosed f [.var 0] Γ (prGraphTotal (runtimeParity history p) f [.var 0] rfl)
    let v := NTerm.var 0
    let c := NTerm.var 1
    let k' := k.rename (fun n=>n+2)
    let G := (graphAtom f [c] v).neg
    let P := Formula.row i c true
    let R := Formula.arith 21 [k',c] false
    have hshift : (k.rename Nat.succ).rename Nat.succ=k' := by cases k <;> rfl
    simp only [Γ,List.map_cons,List.map_nil,Formula.neg_rename,goodNatRename,Formula.rename,hshift]
    change StandardProof B (runtimeTruth history p) [G,P,R,(goodNatAt i k').neg]
    let Δ : Sequent := [G,P,R]
    have d : StandardProof B (runtimeTruth history p) ((goodNatAt i k').neg::Δ) := by
      simp only [goodNatAt,Formula.neg]
      apply StandardProof.ex _ _ v
      simp only [Formula.at,Formula.subst,Formula.neg_subst,retOK_subst,List.map_cons,List.map_nil]
      rw [show (k'.rename Nat.succ).subst (argSub v)=k' from by
        rw [NTerm.rename_subst]; exact NTerm.subst_var k']
      change StandardProof B (runtimeTruth history p)
        (.conj (.arith 1 [v] true) (retOK (codedRuntimeSymbols i) v k').neg::Δ)
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Δ,G,P,R,f]) (retValueClause history p v k' c)
      · change StandardProof B (runtimeTruth history p) ((graphOK i 7 [v,k']).neg::Δ)
        rw [graphBad]
        apply StandardProof.ex _ _ c
        rw [graphBadBodyAt]
        apply StandardProof.conj
        · exact .weaken (by simp [Sequent.Sub,Δ,G,P,R,f]) (retGraphClause history p v k' c)
        · exact .weaken (by simp [Sequent.Sub,Δ,P,Formula.neg]) (.identity P.neg)
    exact .weaken (by simp [Sequent.Sub,Δ]) d

/-- Actual arbitrary-stack draw fundamental lemma, not merely closed
terminal example. Every possible numerical reply is covered. -/
def drawFundamental (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (e k : NTerm) : StandardProof B (runtimeTruth history p)
      [(goodNatAt i k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [6])) e k] := by
  apply StandardProof.cut _ (graphOK i 21 [k])
  · exact .weaken (by simp [Sequent.Sub]) (goodToNumReturn history p i k)
  · exact .weaken (by simp [Sequent.Sub]) (drawBackGraph history p i hB hi e k)

#print axioms drawFundamental
#print axioms drawBackGraph
#print axioms goodToNumReturn
end ParameterFreeReaders.Buchholz.ID.Candidates
