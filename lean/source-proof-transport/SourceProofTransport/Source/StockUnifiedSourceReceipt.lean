import SourceProofTransport.Source.StockAllTheoryReadyUnified

/-! Static linked source custody of the unified material provider:
a genuine reserved source path selects the actual original typed cursor.
The result is exactly that request's published material and is independently
accepted by the original compile hook; no runtime ownership is implied. -/
namespace StockUnifiedSourceReceipt
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockTheoryLeafEnvelope StockAllTheoryReadyUnified

theorem returned {R : Root} {p : Site} (s : Sealed R p) (hk : 1 < s.request.context.length) :
    ∃ t : Tree, t.audit s.request.context.length s.request.target = true ∧
      policy s.request = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      construct s policy = some ⟨s.request,StockLogicalBase.embed t⟩ := by
  obtain ⟨t,audit,installed,_⟩ := all s hk
  have exact : policy s.request = some ⟨s.request,StockLogicalBase.embed t⟩ := by
    have whole := installed
    unfold construct at whole
    cases e : policy s.request with
    | none => simp [e] at whole
    | some a =>
      simp only [bind,Option.bind,e] at whole
      split at whole
      · have equal := Option.some.inj whole
        subst a
        rfl
      · contradiction
  exact ⟨t,audit,exact,installed⟩

theorem moveSource {N M : Cursor} {a : Nat} (h : move N a = some M) :
    M.sourcePath = N.sourcePath ++ [a] := by
  obtain ⟨c,src,tar,p,scope⟩ := N
  cases a with
  | zero =>
    cases p <;> simp [move,moveWith,bind,Option.bind] at h
    all_goals first | cases h; rfl | (split at h <;> (first | cases h; rfl | contradiction))
  | succ a =>
    cases a with
    | zero => cases p <;> simp [move,moveWith] at h <;> cases h <;> rfl
    | succ a => cases p <;> simp_all [move,moveWith]

theorem foldSource {path : Site} {N M : Cursor}
    (h : path.foldlM move N = some M) :
    M.sourcePath = N.sourcePath ++ path := by
  induction path generalizing N with
  | nil =>
    have e : N = M := Option.some.inj h
    rw [e,List.append_nil]
  | cons a path ih =>
    rw [List.foldlM_cons] at h
    cases e : move N a with
    | none => simp [e,bind,Option.bind] at h
    | some P =>
      have term : path.foldlM move P = some M := by simpa [e,bind,Option.bind] using h
      rw [ih term,moveSource e,List.append_assoc]
      rfl

theorem seekSource {R : Root} {p : Site} {N : Cursor} (h : seek R p = some N) :
    N.sourcePath = p := by
  unfold seek at h
  cases first : infer R.context R.original with
  | none => simp [first,bind,Option.bind] at h
  | some q =>
    have a : p.foldlM move ⟨R.context,[],[],R.original,[]⟩ = some N := by
      simpa [first,bind,Option.bind] using h
    exact foldSource a

theorem sealExact {R : Root} {p : Site} (s : Sealed R p) : «seal» R p = some s := by
  unfold «seal»
  split
  · rename_i e
    have bad := e.symm.trans s.issued
    cases bad
  · rename_i q e
    have same := Option.some.inj (e.symm.trans s.issued)
    subst q
    cases s
    rfl

theorem linked {R : Root} {p : Site} (s : Sealed R p) (hk : 1 < s.request.context.length) :
    ∃ (N : Cursor) (q : Seq) (t : Tree), seek R p = some N ∧ infer N.ctx N.proof = some q ∧
      StockTheorySourceView.At R p N q s.request ∧ fitsCursor N s.request = true ∧
      compileHook R N policy = some ⟨s.request,StockLogicalBase.embed t⟩ ∧
      t.audit s.request.context.length s.request.target = true := by
  obtain ⟨N,q,seek',infer',owner⟩ := StockTheorySourceView.ownView s
  obtain ⟨t,audit,_,proof⟩ := returned s hk
  have source := seekSource seek'
  have exact : fitsCursor N s.request = true := decide_eq_true
    ⟨source.trans owner.originalPath.symm,owner.targetPath.symm,owner.context.symm,owner.scope.symm,
      owner.sourceRule,infer'.trans (congrArg some owner.originalSequent.symm)⟩
  refine ⟨N,q,t,seek',infer',owner,exact,?_,audit⟩
  unfold compileHook
  rw [source,sealExact s]
  change (if fitsCursor N s.request then construct s policy else none) = _
  rw [exact,proof]
  rfl

end StockUnifiedSourceReceipt
