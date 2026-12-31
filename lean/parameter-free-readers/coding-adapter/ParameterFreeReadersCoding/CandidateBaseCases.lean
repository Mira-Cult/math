import ParameterFreeReadersCoding.CandidateTruth
import ParameterFreeReadersCoding.RawRuntimeClauses
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Exact source proof that a graph naming terminal configurations is
accessible. This is the zero-child instance of the configuration row. -/
def terminalGraph (i step src : Nat) (as : List NTerm)
    (hB : B.operator i=configOperator i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, truth src (as.map (NTerm.eval env)++[c])=true → truth step [d,c,l]≠true) :
    StandardProof B truth [graphOK i src as] := by
  unfold graphOK
  apply StandardProof.all [] _
  apply mergeDisj
  apply StandardProof.closure _ i (.var 0) hi
  rw [hB]
  apply StandardProof.all _ _
  apply StandardProof.all _ _
  apply mergeDisj
  let sh := as.map (NTerm.rename (fun n=>n+3))
  have he : ((as.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh := by
    simp only [sh,List.map_map]
    congr 1
    funext t
    simp only [Function.comp_def,NTerm.rename_comp]
  simp only [List.map_cons,List.map_nil,Formula.rename,List.map_append,NTerm.rename,he]
  let P := Formula.row i (.var 0) true
  let S := Formula.arith step [.var 0,.var 2,.var 1] false
  let R := Formula.arith src (sh++[.var 2]) false
  change StandardProof B truth [P,S,R]
  have d : StandardProof B truth [S,R] := by
    apply StandardProof.arithmeticClause
    · intro q hq; simp at hq; rcases hq with rfl|rfl <;> trivial
    · intro env
      have hmap : sh.map (NTerm.eval env)=as.map (NTerm.eval (fun n=>env (n+3))) := by
        simp only [sh,List.map_map]
        congr 1
        funext t
        exact NTerm.evalRename t (fun n=>n+3) env
      by_cases hr : truth src (as.map (NTerm.eval (fun n=>env (n+3)))++[env 2])=true
      · refine ⟨step,[.var 0,.var 2,.var 1],false,by simp [S],?_⟩
        change truth step [env 0,env 2,env 1]=false
        cases hs:truth step [env 0,env 2,env 1] with
        | false=>rfl
        | true=>exact False.elim (h _ _ _ _ hr hs)
      · refine ⟨src,sh++[.var 2],false,by simp [R],?_⟩
        rw [List.map_append,hmap]
        cases er:truth src (as.map (NTerm.eval (fun n=>env (n+3)))++[env 2]) <;> simp_all [NTerm.eval]
  exact .weaken (by simp [Sequent.Sub]) d

/-- Actual terminal continuation source proof, for every numerical
value code, not merely values accepted by a selected candidate. -/
def terminalDone (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (v : NTerm) :
    StandardProof B (runtimeTruth history p) [retOK (codedRuntimeSymbols i) v (.num (pack [0]))] := by
  change StandardProof B (runtimeTruth history p) [graphOK i 7 [v,.num (pack [0])]]
  apply terminalGraph i stepSymbol 7 _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 7 [v.eval env,pack [0],c]=true at h1
  rw [truthRet] at h1
  rw [truthStep,h1,terminalRaw] at h2
  omega

/-- Literal numeral-evaluation step source proof, uniformly in every
raw environment/continuation code. -/
def numeralBack (history : PR 2) (p : PR 3) (i n : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) (.num (pack [0,n])) k).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [1,n])) e k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 7 [.num (pack [0,n]),k]).neg,graphOK i 11 [.num (pack [1,n]),e,k]]
  apply backwardGraph i stepSymbol 11 7 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 11 [pack [1,n],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [pack [0,n],k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,numeralEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  split at h2 <;> omega

#print axioms terminalDone
#print axioms numeralBack
end ParameterFreeReaders.Buchholz.ID.Candidates
