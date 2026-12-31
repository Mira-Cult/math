import ParameterFreeReadersCoding.EnvEvalEquivalence
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody)
open Candidates (envConsPR)

theorem memFreeShift (t : NTerm) (n : Nat) : n+1∈(t.rename Nat.succ).free ↔ n∈t.free := by
  rw [NTerm.free_rename,List.mem_map]
  constructor
  · intro ⟨j,hj,he⟩
    have hjn : j=n:=by omega
    exact hjn ▸ hj
  · intro h; exact ⟨n,h,rfl⟩

private theorem literalFree (l : EnvLiteral) (b : Bool) (acc : List NTerm) {n : Nat}
    (h : n∈(l.form b acc).free) : n∈acc.flatMap NTerm.free := by
  cases l with
  | arith=>exact h
  | row i=>cases acc with
    | nil=>cases h
    | cons t ts=>exact List.mem_append.mpr (Or.inl h)

private theorem envBindFree (l : EnvLiteral) (b : Bool) (ts : List NTerm) (e : NTerm) (acc : List NTerm) {n : Nat}
    (h : n∈(envBind l b ts e acc).free) : n∈e.free ∨ n∈acc.flatMap NTerm.free := by
  induction ts generalizing e acc n with
  | nil=>exact Or.inr (literalFree l b acc h)
  | cons t ts ih=>
    let e':=e.rename Nat.succ
    let a':=acc.map (NTerm.rename Nat.succ)++[.var 0]
    have hh : n+1∈(graphBody (envTermPR t) [e]).free++(envBind l b ts e' a').free := by
      cases b <;> simpa [envBind,Formula.free,Formula.free_neg,mem_bindFree,e',a'] using h
    rcases List.mem_append.mp hh with hG|hR
    · change n+1∈[0]++(e.rename Nat.succ).free++[] at hG
      simp only [List.singleton_append,List.append_nil,List.mem_cons] at hG
      rcases hG with he|he
      · omega
      · exact Or.inl ((memFreeShift e n).mp he)
    · rcases ih e' a' hR with he|ha
      · exact Or.inl ((memFreeShift e n).mp he)
      · obtain ⟨z,hz,hn⟩ := List.mem_flatMap.mp ha
        rcases List.mem_append.mp hz with hz|hz
        · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hz
          exact Or.inr (List.mem_flatMap.mpr ⟨u,hu,(memFreeShift u n).mp hn⟩)
        · have he:=List.mem_singleton.mp hz; subst z
          simp only [NTerm.free,List.mem_singleton] at hn
          omega

/-- The sole external numeric parameter of the translated formula is
its supplied packed environment. All introduced graph values and
witnesses are correctly bound by the explicit NNF translation. -/
theorem envEvalFree (F : Formula) (e : NTerm) {n : Nat} (h : n∈(envEval F e).free) : n∈e.free := by
  induction F generalizing e n with
  | arith s args b =>
    exact (envBindFree (.arith s) b args e [] h).resolve_right (fun h=>List.not_mem_nil h)
  | row i t b =>
    exact (envBindFree (.row i) b [t] e [] h).resolve_right (fun h=>List.not_mem_nil h)
  | conj P Q ihP ihQ | disj P Q ihP ihQ=>
    rcases List.mem_append.mp h with hp|hq
    · exact ihP e hp
    · exact ihQ e hq
  | all P ih | ex P ih=>
    have hh : n+1+1∈(graphAtom envConsPR [.var 1,(e.rename Nat.succ).rename Nat.succ] (.var 0)).free++(envEval P (.var 0)).free := by
      all_goals simpa only [envEval,Formula.free,Formula.free_neg,mem_bindFree] using h
    rcases List.mem_append.mp hh with hG|hR
    · have he : n+1+1∈((e.rename Nat.succ).rename Nat.succ).free := by
        simpa [graphAtom,Formula.free,NTerm.free] using hG
      exact (memFreeShift e n).mp ((memFreeShift (e.rename Nat.succ) (n+1)).mp he)
    · have hh:=ih (.var 0) hR
      simp only [NTerm.free,List.mem_singleton] at hh
      omega

theorem envEvalUnary (F : Formula) : ∀ n∈(envEval F (.var 0)).free,n=0 := by
  intro n hn
  have h:=envEvalFree F (.var 0) hn
  simpa [NTerm.free] using h

#print axioms envEvalFree
#print axioms envEvalUnary
end ParameterFreeReaders.Buchholz.ID.ND
