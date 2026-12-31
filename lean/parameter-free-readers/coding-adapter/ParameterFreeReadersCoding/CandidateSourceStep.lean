import ParameterFreeReadersCoding.CandidateRuntimeCode
import ParameterFreeReaders.BuchholzIDSourceAxioms
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Any graph's output is required to belong to the actual
configuration accessibility row. Inputs are ordinary numerical terms. -/
def graphOK (i sym : Nat) (args : List NTerm) : Formula :=
  .all (.disj (.arith sym ((args.map (NTerm.rename Nat.succ))++[.var 0]) false)
    (.row i (.var 0) true))

theorem graphOK_shift (i sym : Nat) (args : List NTerm) :
    (graphOK i sym args).rename Nat.succ=graphOK i sym (args.map (NTerm.rename Nat.succ)) := by
  simp only [graphOK,Formula.rename,List.map_append,List.map_cons,List.map_nil,List.map_map]
  congr 5
  funext t
  change (t.rename Nat.succ).rename (renLift Nat.succ)=(t.rename Nat.succ).rename Nat.succ
  rw [NTerm.rename_comp,NTerm.rename_comp]
  rfl

theorem graphOK_at (i sym : Nat) (args : List NTerm) (t : NTerm) :
    match graphOK i sym args with
    | .all q=>q.at t=.disj (.arith sym (args++[t]) false) (.row i t true)
    | _=>False := by
  simp only [graphOK,Formula.at,Formula.subst,List.map_append,List.map_cons,List.map_nil,List.map_map]
  have h : (NTerm.subst (argSub t)) ∘ NTerm.rename Nat.succ=id := by
    funext v
    change (v.rename Nat.succ).subst (argSub t)=v
    rw [NTerm.rename_subst]
    exact NTerm.subst_var v
  rw [h,List.map_id]
  rfl

def graphBadBody (i sym : Nat) (args : List NTerm) : Formula :=
  .conj (.arith sym ((args.map (NTerm.rename Nat.succ))++[.var 0]) true)
    (.row i (.var 0) false)

theorem graphBad (i sym : Nat) (args : List NTerm) :
    (graphOK i sym args).neg=.ex (graphBadBody i sym args) := rfl

theorem graphBadBodyAt (i sym : Nat) (args : List NTerm) (t : NTerm) :
    (graphBadBody i sym args).at t=.conj (.arith sym (args++[t]) true) (.row i t false) := by
  simp only [graphBadBody,Formula.at,Formula.subst,List.map_append,List.map_cons,List.map_nil,List.map_map]
  have h : (NTerm.subst (argSub t)) ∘ NTerm.rename Nat.succ=id := by
    funext v
    change (v.rename Nat.succ).subst (argSub t)=v
    rw [NTerm.rename_subst]
    exact NTerm.subst_var v
  rw [h,List.map_id]
  rfl

/-- Exact source derivation of backwards closure through one graph
transition. The only premise is a universally true finite arithmetic
clause about the actual graph and transition symbols. -/
def backwardGraph (i step src dst : Nat) (as bs : List NTerm)
    (hB : B.operator i=configOperator i step) (hi : i<B.operators.length)
    (h : ∀ env c d l, truth src (as.map (NTerm.eval env)++[c])=true →
      truth step [d,c,l]=true → truth dst (bs.map (NTerm.eval env)++[d])=true) :
    StandardProof B truth [(graphOK i dst bs).neg,graphOK i src as] := by
  refine .weaken ?_ (StandardProof.all [(graphOK i dst bs).neg]
    (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false) (.row i (.var 0) true)) ?_)
  · simp [Sequent.Sub,graphOK]
  · change StandardProof B truth (.disj (.arith src ((as.map (NTerm.rename Nat.succ))++[.var 0]) false)
      (.row i (.var 0) true)::[((graphOK i dst bs).neg).rename Nat.succ])
    apply mergeDisj
    apply StandardProof.closure _ i (.var 0) hi
    rw [hB]
    apply StandardProof.all _ _
    apply StandardProof.all _ _
    apply mergeDisj
    let sh (xs : List NTerm) := xs.map (NTerm.rename (fun n=>n+3))
    have he : ∀ xs : List NTerm, ((xs.map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)).map (NTerm.rename Nat.succ)=sh xs := by
      intro xs
      simp only [sh,List.map_map]
      congr 1
      funext t
      simp only [Function.comp_def,NTerm.rename_comp]
    simp only [List.map_cons,List.map_nil,Formula.neg_rename,graphOK_shift,Formula.rename,List.map_append]
    -- graphOK_shift consumes the three successively added binders.
    simp only [NTerm.rename,he]
    let P := Formula.row i (.var 0) true
    let S := Formula.arith step [.var 0,.var 2,.var 1] false
    let R := Formula.arith src (sh as++[.var 2]) false
    change StandardProof B truth [P,S,R,(graphOK i dst (sh bs)).neg]
    let Γ : Sequent := [P,S,R]
    have e : StandardProof B truth ((graphOK i dst (sh bs)).neg::Γ) := by
      rw [graphBad]
      apply StandardProof.ex _ _ (.var 0)
      rw [graphBadBodyAt]
      apply StandardProof.conj
      · let D := Formula.arith dst (sh bs++[.var 0]) true
        have d : StandardProof B truth [D,S,R] := by
          apply StandardProof.arithmeticClause
          · intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> trivial
          · intro e
            have hmap (xs : List NTerm) : (sh xs).map (NTerm.eval e)=xs.map (NTerm.eval (fun n=>e (n+3))) := by
              simp only [sh,List.map_map]
              congr 1
              funext t
              exact NTerm.evalRename t (fun n=>n+3) e
            by_cases hs : truth step [e 0,e 2,e 1]=true
            · by_cases hr : truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2])=true
              · refine ⟨dst,sh bs++[.var 0],true,by simp [D],?_⟩
                rw [List.map_append,hmap]
                exact h _ _ _ _ hr hs
              · refine ⟨src,sh as++[.var 2],false,by simp [R],?_⟩
                rw [List.map_append,hmap]
                cases er:truth src (as.map (NTerm.eval (fun n=>e (n+3)))++[e 2]) <;> simp_all [NTerm.eval]
            · refine ⟨step,[.var 0,.var 2,.var 1],false,by simp [S],?_⟩
              change truth step [e 0,e 2,e 1]=false
              cases er:truth step [e 0,e 2,e 1] <;> simp_all
        exact .weaken (by simp [Sequent.Sub,D,Γ]) d
      · exact .weaken (by simp [Sequent.Sub,P,Γ,Formula.neg]) (.identity P.neg)
    exact .weaken (by simp [Sequent.Sub,Γ]) e
#print axioms backwardGraph
end ParameterFreeReaders.Buchholz.ID.Candidates
