import SourceProofTransport.Source.StockExtClosedGrammar
import SourceProofTransport.Source.StockPreparedTheorySource

/-! All finite sorts, genuine source Ext: literal proof construction by
the existing recursive proof-only solver rather than run/search. The
separate bucketed dispatch chronology is not presumed. -/
namespace StockExtUniformRecursive
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockScopedDescChildren StockExtClosedGrammar

theorem filled {k rank : Nat} {C : Br} {sk : Sketch} {qs : List Request}
    (shape : Shape k rank C sk qs) (next : Request → Option Tree)
    (valid : ∀ q ∈ qs, ∃ u, next q = some u ∧ u.audit k q.roof = true) :
    ∃ t, fill next C sk = some t ∧ t.check k C = true := by
  induction shape with
  | ready p ck => exact ⟨p,rfl,ck⟩
  | hole q below =>
    obtain ⟨t,e,ck⟩ := valid q (List.Mem.head _)
    exact ⟨t,by simp [fill,e],(Bool.and_eq_true_iff.mp ck).2⟩
  | notT a h S ih =>
    obtain ⟨t,e,ck⟩ := ih valid
    exact ⟨.notT a t,by simp [fill,e],by simp [Tree.check,h,ck]⟩
  | notF a h S ih =>
    obtain ⟨t,e,ck⟩ := ih valid
    exact ⟨.notF a t,by simp [fill,e],by simp [Tree.check,h,ck]⟩
  | andT a b h S ih =>
    obtain ⟨t,e,ck⟩ := ih valid
    exact ⟨.andT a b t,by simp [fill,e],by simp [Tree.check,h,ck]⟩
  | andF a b h L R il ir =>
    obtain ⟨l,el,cl⟩ := il (fun q at' => valid q (List.mem_append_left _ at'))
    obtain ⟨r,er,cr⟩ := ir (fun q at' => valid q (List.mem_append_right _ at'))
    exact ⟨.andF a b l r,by simp [fill,el,er],by simp [Tree.check,h,cl,cr]⟩
  | allT s a w h ty S ih =>
    obtain ⟨t,e,ck⟩ := ih valid
    exact ⟨.allT s a w t,by simp [fill,e],by simp [Tree.check,h,ty.check,ck]⟩
  | fresh s a n h fl S ih =>
    obtain ⟨t,e,ck⟩ := ih valid
    exact ⟨.fresh s a n t,by simp [fill,e],by simp [Tree.check,h,fl,ck]⟩

theorem assemble {k n : Nat} {r : Request} {sk : Sketch} {qs : List Request}
    (p : prepare k r = some sk) (shape : Shape k r.sort.level r.roof sk qs)
    (wf : well k r.roof = true)
    (next : ∀ q ∈ qs, ∃ u, solveFuel k n q = some u ∧ u.audit k q.roof = true)
    (smaller : ∀ q ∈ qs, q.sort.level < r.sort.level) :
    ∃ t, solveFuel k (n+1) r = some t ∧ t.audit k r.roof = true := by
  let complete : Request → Option Tree := fun q =>
    if q.sort.level < r.sort.level then solveFuel k n q else none
  obtain ⟨t,e,ck⟩ := filled shape complete (by
    intro q mem
    obtain ⟨u,h,ok⟩ := next q mem
    exact ⟨u,by simp [complete,smaller q mem,h],ok⟩)
  have aud : t.audit k r.roof = true := Bool.and_eq_true_iff.mpr ⟨wf,ck⟩
  refine ⟨t,?_,aud⟩
  change (prepare k r).bind (fun b => (fill complete r.roof b).bind
    (fun u => if u.audit k r.roof then some u else none)) = _
  simp [p,e,aud]

theorem solveCode (k n : Nat) (hk : 1 < k) {r : Request}
    (grade : r.sort.level < k) (fuel : r.sort.level < n)
    (wf : well k r.roof = true) (license : Code k r) :
    ∃ u, solveFuel k n r = some u ∧ u.audit k r.roof = true := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases code : r.sort with
    | nat =>
      obtain ⟨_,u,N⟩ := exactGround hk wf license code
      exact ⟨u,by simp [solveFuel,N.material,fill,N.checked,bind,Option.bind],N.checked⟩
    | set t =>
      have j : r.sort.level = t.level+1 := by simp [code,SortTy.level]
      have fit : t.level < k := by omega
      obtain ⟨sk,rs,e,h,children⟩ := exactChildStep fit code license wf
      have S : Shape k r.sort.level r.roof sk rs := by simp only [code]; exact h
      have small : ∀ q ∈ rs, q.sort.level < r.sort.level := by
        intro q mem
        rw [(children q mem).1,j]
        exact Nat.lt_succ_self _
      exact assemble e S wf (fun q mem =>
        ih (by have h := small q mem; omega)
          (by have h := small q mem; omega)
          (children q mem).2.2 (children q mem).2.1) small

theorem diagonal (k : Nat) (t : SortTy) (C : Br)
    (fit : (.set t : SortTy).level < k)
    (wf : well k (StockExtPrepareOne.single t C).roof = true) :
    ∃ u, solve k (StockExtPrepareOne.single t C) = some u ∧
      u.audit k (StockExtPrepareOne.single t C).roof = true := by
  let r := StockExtPrepareOne.single t C
  have ht : t.level < k := by
    change t.level+1 < k at fit
    omega
  have hk : 1 < k := by
    change t.level+1 < k at fit
    omega
  obtain ⟨p,e,S,children⟩ := initial k t C ht wf
  have grade : r.sort.level = t.level+1 := rfl
  change ∃ u, solveFuel k (r.sort.level+1) r = some u ∧ u.audit k r.roof = true
  refine assemble e S wf ?_ ?_
  · intro q mem
    have lower : q.sort.level = t.level := by rw [(children q mem).1]
    exact solveCode k r.sort.level hk (by omega) (by omega) (children q mem).2.2 (children q mem).2.1
  · intro q mem
    rw [(children q mem).1,grade]
    exact Nat.lt_succ_self _

theorem belowSum {k rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (S : Shape k rank C p rs) : ∀ q ∈ rs, q.sort.level < rank := by
  induction S with
  | ready _ _ => simp
  | hole r h =>
    intro q mem
    have eq : q = r := List.mem_singleton.mp mem
    exact eq.symm ▸ h
  | notT _ _ _ ih => exact ih
  | notF _ _ _ ih => exact ih
  | andT _ _ _ _ ih => exact ih
  | allT _ _ _ _ _ _ ih => exact ih
  | fresh _ _ _ _ _ _ ih => exact ih
  | andF _ _ _ _ _ il ir =>
    intro q mem
    exact (List.mem_append.mp mem).elim (il q) (ir q)

open StockTheoryLeafEnvelope in
theorem original {R : Root} {path : Site} (s : Sealed R path) (t : SortTy)
    (rule : s.request.rule = .ext t) (wellRoot : well s.request.context.length s.request.target = true) :
    let r := s.request
    let k := r.context.length
    let scope := StockBucketTheoryKits.extPlan (nominal r.scope) t r.target
    ∃ out, fill (solve k) r.target scope = some out ∧ out.audit k r.target = true := by
  let r := s.request
  let k := r.context.length
  let q := StockExtPrepareOne.single t r.target
  obtain ⟨S,_⟩ := StockPreparedTheorySource.extSomePrepared s t rule
  have below : (.set t : SortTy).level < k := by
    exact belowSum S q (List.Mem.head _)
  have wellQ := StockShapeWell.each S wellRoot q (List.Mem.head _)
  obtain ⟨u,e,ck⟩ := diagonal k t r.target below wellQ
  obtain ⟨p,at',ok⟩ := filled S (solve k) (by
    intro h hh
    have eq : h = q := List.mem_singleton.mp hh
    subst h
    exact ⟨u,e,ck⟩)
  exact ⟨p,at',Bool.and_eq_true_iff.mpr ⟨wellRoot,ok⟩⟩

end StockExtUniformRecursive
