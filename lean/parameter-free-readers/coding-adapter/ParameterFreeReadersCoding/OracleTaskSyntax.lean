import ParameterFreeReadersCoding.OracleGoodIntro
import ParameterFreeReadersCoding.EnvEvalOracleEquivalence
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open Candidates (envConsPR)
open Candidates.ND (imp)

/-- Static subformula roster, independent of all proofs and arithmetic
witnesses. Subformula tags are consecutive positive numbers; tag zero
is reserved for the unary oracle. -/
def oracleNodeCount : Formula→Nat
  | .arith .. | .row ..=>1
  | .conj A C | .disj A C=>1+oracleNodeCount A+oracleNodeCount C
  | .all C | .ex C=>1+oracleNodeCount C

def oracleTasks (base : Nat) : Formula→List (Nat×Formula)
  | F@(.arith ..) | F@(.row ..)=>[(base,F)]
  | F@(.conj A C) | F@(.disj A C)=>
    (base,F)::oracleTasks (base+1) A++oracleTasks (base+1+oracleNodeCount A) C
  | F@(.all C) | F@(.ex C)=>(base,F)::oracleTasks (base+1) C

theorem oracleNodeCountPos (F : Formula) : 0<oracleNodeCount F := by
  cases F <;> simp [oracleNodeCount] <;> omega

theorem oracleTasksLength (base : Nat) (F : Formula) :
    (oracleTasks base F).length=oracleNodeCount F := by
  induction F generalizing base with
  | arith | row=>rfl
  | conj A C ihA ihC | disj A C ihA ihC=>simp [oracleTasks,oracleNodeCount,ihA,ihC]; omega
  | all C ih | ex C ih=>simp [oracleTasks,oracleNodeCount,ih]; omega

theorem oracleTaskRange (base : Nat) (F : Formula) (t : Nat) (C : Formula)
    (h : (t,C)∈oracleTasks base F) : base≤t ∧ t<base+oracleNodeCount F := by
  induction F generalizing base t C with
  | arith | row=>
    simp only [oracleTasks,List.mem_singleton,Prod.mk.injEq,oracleNodeCount] at h ⊢
    omega
  | conj A C ihA ihC | disj A C ihA ihC=>
    simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append,oracleNodeCount] at h ⊢
    rcases h with h|h|h
    · have e:=congrArg Prod.fst h; simp at e; omega
    · have h:=ihA _ _ _ h; omega
    · have h:=ihC _ _ _ h; omega
  | all A ih | ex A ih=>
    simp only [oracleTasks,List.mem_cons,oracleNodeCount] at h ⊢
    rcases h with h|h
    · have e:=congrArg Prod.fst h; simp at e; omega
    · have h:=ih _ _ _ h; omega

theorem oracleTaskUnique (base : Nat) (F : Formula) (t : Nat) (A C : Formula)
    (hA : (t,A)∈oracleTasks base F) (hC : (t,C)∈oracleTasks base F) : A=C := by
  induction F generalizing base t A C with
  | arith | row=>simp [oracleTasks] at hA hC; exact hA.2.trans hC.2.symm
  | conj X Y ihX ihY | disj X Y ihX ihY=>
    simp only [oracleTasks,List.cons_append,List.mem_cons,List.mem_append] at hA hC
    rcases hA with ha|ha|ha <;> rcases hC with hc|hc|hc
    · exact congrArg Prod.snd (ha.trans hc.symm)
    · have e:=congrArg Prod.fst ha; have h:=oracleTaskRange _ _ _ _ hc; simp at e; omega
    · have e:=congrArg Prod.fst ha; have h:=oracleTaskRange _ _ _ _ hc; simp at e; omega
    · have e:=congrArg Prod.fst hc; have h:=oracleTaskRange _ _ _ _ ha; simp at e; omega
    · exact ihX _ _ _ _ ha hc
    · have h₁:=oracleTaskRange _ _ _ _ ha; have h₂:=oracleTaskRange _ _ _ _ hc; omega
    · have e:=congrArg Prod.fst hc; have h:=oracleTaskRange _ _ _ _ ha; simp at e; omega
    · have h₁:=oracleTaskRange _ _ _ _ ha; have h₂:=oracleTaskRange _ _ _ _ hc; omega
    · exact ihY _ _ _ _ ha hc
  | all X ih | ex X ih=>
    simp only [oracleTasks,List.mem_cons] at hA hC
    rcases hA with ha|ha <;> rcases hC with hc|hc
    · exact congrArg Prod.snd (ha.trans hc.symm)
    · have e:=congrArg Prod.fst ha; have h:=oracleTaskRange _ _ _ _ hc; simp at e; omega
    · have e:=congrArg Prod.fst hc; have h:=oracleTaskRange _ _ _ _ ha; simp at e; omega
    · exact ih _ _ _ _ ha hc

/-- A true parent entry is nonzero; an existential entry is one plus
its selected number. For disjunction the values one and two select
the two branches. False entries are exactly zero. -/
def active (lt : Nat) (z : NTerm) : Formula := .arith lt [.num 0,z] true

def keyGraph (tag : Nat) (e k : NTerm) : Formula :=
  graphAtom tableKeyPR [.num tag,e] k

/-- Parent/child clauses use only numerical graph guards and cells.
The oracle itself is represented by cells with tag zero, never by a
row predicate in the table-check formula. -/
def oracleNodeClauses (lt eq oracle tag : Nat) (F : Formula) : List OracleClause :=
  match F with
  | .conj A C=>
    let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
    let l:=NTerm.var 3; let y:=NTerm.var 4
    [⟨[(k,x),(l,y)],imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l) (imp (active lt x) (active lt y)))⟩,
     ⟨[(k,x),(l,y)],imp (keyGraph tag e k) (imp (keyGraph (tag+1+oracleNodeCount A) e l) (imp (active lt x) (active lt y)))⟩]
  | .disj A C=>
    let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
    let l:=NTerm.var 3; let y:=NTerm.var 4
    let m:=NTerm.var 5; let z:=NTerm.var 6
    [⟨[(k,x),(l,y),(m,z)],imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l)
      (imp (keyGraph (tag+1+oracleNodeCount A) e m) (imp (active lt x)
        (.disj (.conj (.arith eq [x,.num 1] true) (active lt y))
          (.conj (.arith eq [x,.num 2] true) (active lt z))))))⟩]
  | .all C=>
    let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
    let a:=NTerm.var 3; let e':=NTerm.var 4; let l:=NTerm.var 5; let y:=NTerm.var 6
    [⟨[(k,x),(l,y)],imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l)
      (imp (graphAtom envConsPR [a,e] e') (imp (active lt x) (active lt y))))⟩]
  | .ex C=>
    let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
    let a:=NTerm.var 3; let e':=NTerm.var 4; let l:=NTerm.var 5; let y:=NTerm.var 6
    [⟨[(k,x),(l,y)],imp (keyGraph tag e k) (imp (keyGraph (tag+1) e' l)
      (imp (graphAtom envConsPR [a,e] e') (imp (.arith eq [x,a.succ] true)
        (active lt y))))⟩]
  | .row i t b=>
    if i=oracle then
      let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
      let a:=NTerm.var 3; let l:=NTerm.var 4; let y:=NTerm.var 5
      [⟨[(k,x),(l,y)],imp (keyGraph tag e k) (imp (graphAtom (envTermPR t) [e] a)
        (imp (keyGraph 0 a l) (imp (active lt x) (if b then active lt y else .arith eq [y,.num 0] true))))⟩]
    else
      let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
      [⟨[(k,x)],imp (keyGraph tag e k) (imp (active lt x) (envEval F e))⟩]
  | .arith ..=>
    let e:=NTerm.var 0; let k:=NTerm.var 1; let x:=NTerm.var 2
    [⟨[(k,x)],imp (keyGraph tag e k) (imp (active lt x) (envEval F e))⟩]

def rootClause (lt : Nat) : OracleClause :=
  let r:=NTerm.var 0; let e:=NTerm.var 1; let k:=NTerm.var 2; let z:=NTerm.var 3
  ⟨[(.num 0,r),(k,z)],imp (graphAtom pathSingletonPR [r] e)
    (imp (keyGraph 1 e k) (active lt z))⟩

def analyticClauses (lt eq oracle : Nat) (F : Formula) : List OracleClause :=
  rootClause lt :: (oracleTasks 1 F).flatMap (fun (t,C)=>oracleNodeClauses lt eq oracle t C)

def analyticGood (lt eq oracle : Nat) (F : Formula) : Formula :=
  oracleGood lt eq (analyticClauses lt eq oracle F)

#print axioms oracleTaskUnique
end ParameterFreeReaders.Buchholz.ID.ND
