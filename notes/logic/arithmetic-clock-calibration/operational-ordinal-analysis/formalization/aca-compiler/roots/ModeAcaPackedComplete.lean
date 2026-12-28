import ModeAcaPackedPrefix
import ModeAcaParseComplete

/-! The packed parser enumerates both polarities rather than greedily
choosing one. This theorem shows that every formula in the indexed
source grammar is recognized at or below its prescribed level. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Subclock.FiniteType.Extract
open Subclock.Deduction Subclock.Deduction.Aca
variable {n r : Nat}

def PackedParse.ofFormula (a : Formula n r) : List (PackedParse a) :=
  PackedParse.candidates a.val a.property

theorem PackedParse.matrixSubset {a : Formula n r} {p : PackedParse a}
    (hp : p∈PackedParse.matrixCandidates a) : p∈PackedParse.ofFormula a := by
  rcases a with ⟨a,h⟩
  cases a <;> try exact hp
  case allN b =>
    unfold ofFormula
    cases b <;> first
      | rw [candidates.eq_1]; exact List.mem_append_left _ hp
      | rw [candidates.eq_2 _ _ _ _ (by intro g b h e; cases e)]
        exact List.mem_append_left _ hp
  case exN b =>
    unfold ofFormula
    cases b <;> first
      | rw [candidates.eq_3]; exact List.mem_append_left _ hp
      | rw [candidates.eq_4 _ _ _ _ (by intro g b h e; cases e)]
        exact List.mem_append_left _ hp

theorem PackedParse.matrixIn {a : Formula n r} (p : Bounded a) (s : Bool) :
    ∃ v ∈ PackedParse.ofFormula a, v.1=0 ∧ v.2.1=s := by
  have h := Bounded.decode_complete p
  cases e : Bounded.decode a with
  | none => rw [e] at h; contradiction
  | some q =>
    cases s with
    | true =>
      refine ⟨⟨0,true,.pi q⟩,matrixSubset ?_,rfl,rfl⟩
      simp [PackedParse.matrixCandidates,e]
    | false =>
      refine ⟨⟨0,false,.sigma q⟩,matrixSubset ?_,rfl,rfl⟩
      simp [PackedParse.matrixCandidates,e]

theorem PackedParse.allIn {a : Formula (n+1) r} {p : PackedParse a}
    (hp : p∈PackedParse.ofFormula a) : p.extendAll∈PackedParse.ofFormula a.allN := by
  rcases a with ⟨a,h⟩
  have hh : (F.allN a).noSetEq := h
  cases a <;> first
    | have e := candidates.eq_1 n r _ _ hh
      exact Eq.mp (congrArg (fun xs => _ ∈ xs) e.symm) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
    | have e := candidates.eq_2 n r _ hh (by intro g b hh eq; cases eq)
      exact Eq.mp (congrArg (fun xs => _ ∈ xs) e.symm) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp)))

theorem PackedParse.exIn {a : Formula (n+1) r} {p : PackedParse a}
    (hp : p∈PackedParse.ofFormula a) : p.extendEx∈PackedParse.ofFormula a.exN := by
  rcases a with ⟨a,h⟩
  have hh : (F.exN a).noSetEq := h
  cases a <;> first
    | have e := candidates.eq_3 n r _ _ hh
      exact Eq.mp (congrArg (fun xs => _ ∈ xs) e.symm) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
    | have e := candidates.eq_4 n r _ hh (by intro g b hh eq; cases eq)
      exact Eq.mp (congrArg (fun xs => _ ∈ xs) e.symm) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hp)))

theorem PackedParse.guardAllFacts {a g : Formula (n+1) r}
    (t : {u : N n // g=lessFormula (.atN 0) u.num}) (p : PackedParse a) :
    (guardAll t p).1=p.1 ∧ (guardAll t p).2.1=p.2.1 := by
  rcases t with ⟨t,ht⟩
  subst g
  exact ⟨rfl,rfl⟩

theorem PackedParse.guardExFacts {a g : Formula (n+1) r}
    (t : {u : N n // g=lessFormula (.atN 0) u.num}) (p : PackedParse a) :
    (guardEx t p).1=p.1 ∧ (guardEx t p).2.1=p.2.1 := by
  rcases t with ⟨t,ht⟩
  subst g
  exact ⟨rfl,rfl⟩

theorem PackedParse.bAllIn {a : Formula (n+1) r} {p : PackedParse a} (t : N n)
    (hp : p∈PackedParse.ofFormula a) :
    ∃ q∈PackedParse.ofFormula ((lessFormula (.atN 0) t.num).imp a).allN,
      q.1=p.1 ∧ q.2.1=p.2.1 := by
  let g : Formula (n+1) r := lessFormula (.atN 0) t.num
  have h := guardDecode_complete t r
  change (guardDecode g).isSome=true at h
  cases e : guardDecode g with
  | none => rw [e] at h; contradiction
  | some u =>
    refine ⟨p.guardAll u, ?_,(guardAllFacts u p).1,(guardAllFacts u p).2⟩
    have eq := candidates.eq_1 n r g.val a.val (And.intro g.property a.property)
    refine Eq.mp (congrArg (fun xs => p.guardAll u ∈ xs) eq.symm) ?_
    rw [e]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hp))

theorem PackedParse.bExIn {a : Formula (n+1) r} {p : PackedParse a} (t : N n)
    (hp : p∈PackedParse.ofFormula a) :
    ∃ q∈PackedParse.ofFormula ((lessFormula (.atN 0) t.num).and a).exN,
      q.1=p.1 ∧ q.2.1=p.2.1 := by
  let g : Formula (n+1) r := lessFormula (.atN 0) t.num
  have h := guardDecode_complete t r
  change (guardDecode g).isSome=true at h
  cases e : guardDecode g with
  | none => rw [e] at h; contradiction
  | some u =>
    refine ⟨p.guardEx u, ?_,(guardExFacts u p).1,(guardExFacts u p).2⟩
    have eq := candidates.eq_3 n r g.val a.val (And.intro g.property a.property)
    refine Eq.mp (congrArg (fun xs => p.guardEx u ∈ xs) eq.symm) ?_
    rw [e]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hp))

theorem PackedParse.allFacts {a : Formula (n+1) r} (p : PackedParse a) :
    p.extendAll.1=(if p.2.1 then p.1 else p.1+1) ∧ p.extendAll.2.1=true := by
  rcases p with ⟨j,s,p⟩
  cases s <;> exact ⟨rfl,rfl⟩

theorem PackedParse.exFacts {a : Formula (n+1) r} (p : PackedParse a) :
    p.extendEx.1=(if p.2.1 then p.1+1 else p.1) ∧ p.extendEx.2.1=false := by
  rcases p with ⟨j,s,p⟩
  cases s <;> exact ⟨rfl,rfl⟩

theorem PackedParse.covers {a : Formula n r} {j : Nat} {s : Bool} (p : PackedPrefix a j s) :
    ∃ q∈PackedParse.ofFormula a, q.1≤j ∧ q.2.1=s := by
  induction p with
  | sigma p => obtain ⟨q,h,h',hs⟩ := matrixIn p false; exact ⟨q,h,by omega,hs⟩
  | pi p => obtain ⟨q,h,h',hs⟩ := matrixIn p true; exact ⟨q,h,by omega,hs⟩
  | allFlip p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    have h' := q.allFacts
    rw [hs] at h'
    exact ⟨q.extendAll,allIn h,by have he := h'.1; simp at he; omega,h'.2⟩
  | exFlip p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    have h' := q.exFacts
    rw [hs] at h'
    exact ⟨q.extendEx,exIn h,by have he := h'.1; simp at he; omega,h'.2⟩
  | allSame p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    have h' := q.allFacts
    rw [hs] at h'
    exact ⟨q.extendAll,allIn h,by have he := h'.1; simp at he; omega,h'.2⟩
  | exSame p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    have h' := q.exFacts
    rw [hs] at h'
    exact ⟨q.extendEx,exIn h,by have he := h'.1; simp at he; omega,h'.2⟩
  | bAll t p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    obtain ⟨z,hz,hzj,hzs⟩ := bAllIn t h
    exact ⟨z,hz,by omega,hzs.trans hs⟩
  | bEx t p ih =>
    obtain ⟨q,h,hj,hs⟩ := ih
    obtain ⟨z,hz,hzj,hzs⟩ := bExIn t h
    exact ⟨z,hz,by omega,hzs.trans hs⟩

theorem PackedParse.pickMin {a : Formula n r} (ps : List (PackedParse a)) (p : PackedParse a)
    (h : p∈ps) : ∃ q, PackedParse.pick ps=some q ∧ q.1≤p.1 := by
  induction ps with
  | nil => cases h
  | cons x xs ih =>
    cases e : PackedParse.pick xs with
    | none =>
      rcases List.mem_cons.mp h with he|he
      · subst p; exact ⟨x,by simp [pick,e],Nat.le_refl _⟩
      · obtain ⟨q,eq,_⟩ := ih he
        rw [e] at eq
        contradiction
    | some q =>
      refine ⟨if x.1≤q.1 then x else q,by simp [pick,e],?_⟩
      rcases List.mem_cons.mp h with he|he
      · subst p; split <;> omega
      · obtain ⟨z,eq,hz⟩ := ih he
        rw [e] at eq
        injection eq with eq'
        subst z
        split <;> omega

theorem PackedParse.decode_complete {a : Formula n r} {j : Nat} {s : Bool} (p : PackedPrefix a j s) :
    ∃ q, PackedParse.decode a=some q ∧ q.1≤j := by
  obtain ⟨q,h,hj,_⟩ := covers p
  obtain ⟨z,hz,hb⟩ := pickMin _ q h
  exact ⟨z,hz,Nat.le_trans hb hj⟩

#print axioms PackedParse.decode_complete
end Subclock.FiniteType.Extract
