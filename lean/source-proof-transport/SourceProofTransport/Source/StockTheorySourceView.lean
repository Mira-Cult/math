import GuardedSequentEditor.Occurrence.Envelope

/-! Decodes exact syntactic provenance from a successful source
reservation. No reification result or total source coverage assumed. -/
namespace StockTheorySourceView
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope

structure At (R : Root) (p : Site) (N : Cursor) (q : Seq) (r : Request) : Prop where
  originalRoot : r.root = R
  originalPath : r.sourcePath = p
  targetPath : r.targetPath = N.targetPath
  scope : r.scope = N.binders
  context : r.context = N.ctx
  sourceRule : asRule N.proof = some r.rule
  originalSequent : r.originalSequent = q
  roof : r.target = StockNominalShells.bracket (nominal r.scope) r.context q

theorem reserveAtView {R : Root} {path : Site} {N : Cursor} {q : Seq} {r : Request}
    (issued : reserveAt R path N q = some r) : At R path N q r := by
  unfold reserveAt at issued
  cases hx : asRule N.proof with
  | none => simp [hx] at issued
  | some k =>
    cases hs : q.suc with
    | nil => simp [hx,hs] at issued
    | cons a tail =>
      cases tail with
      | cons b tail => simp [hx,hs] at issued
      | nil =>
        let gs := guardPorts N
        let ν := nominal N.binders
        let out : Signed := neg (form ν a)
        let C := StockNominalShells.bracket ν N.ctx q
        let rows :=
          match k,q.ant with
          | .eqSubst _ _ _ _, [eq,subject] =>
            some [Port.mk gs.length .equalityInput (.left 0) (pos (form ν eq)),
                  Port.mk (gs.length+1) .subjectInput (.left 1) (pos (form ν subject)),
                  Port.mk (gs.length+2) .result (.right 0) out]
          | .eqSubst _ _ _ _, _ => none
          | _,[] => some [Port.mk gs.length .result (.right 0) out]
          | _,_ => none
        have relevant : (do
            let ls ← rows
            let ps := gs ++ ls
            if ps.map Port.row = C ∧ ps.map Port.index = List.range C.length then
              some (Request.mk R path N.targetPath N.binders N.ctx k q ps C)
            else none) = some r := by
              rw [hx,hs] at issued
              exact issued
        cases er : rows with
        | none => simp [er] at relevant
        | some l =>
          by_cases hcheck : (gs++l).map Port.row = C ∧
              (gs++l).map Port.index = List.range C.length
          · have name : Request.mk R path N.targetPath N.binders N.ctx k q (gs++l) C = r :=
              Option.some.inj (by simpa only [er,Option.bind_eq_bind,Option.bind,ite_eq_left hcheck] using relevant)
            subst r
            exact ⟨rfl,rfl,rfl,rfl,rfl,hx,rfl,rfl⟩
          · simp only [er,Option.bind_eq_bind,Option.bind,ite_eq_right hcheck] at relevant
            contradiction

theorem ownView {R : Root} {path : Site} (s : Sealed R path) :
    ∃ N q, seek R path = some N ∧ infer N.ctx N.proof = some q ∧ At R path N q s.request := by
  have h := s.issued
  unfold reserve at h
  cases hn : seek R path with
  | none => simp [hn] at h
  | some n =>
    cases hq : infer n.ctx n.proof with
    | none => simp [hn,hq] at h
    | some q =>
      refine ⟨n,q,rfl,hq,?_⟩
      exact reserveAtView (R := R) (path := path) (N := n) (by simpa [hn,hq] using h)

theorem indOrigin {p : Pf} {φ : Fm} (h : asRule p = some (.ind φ)) : p = .ind φ := by
  cases p <;> simp_all [asRule]

theorem extOrigin {p : Pf} {t : SortTy} (h : asRule p = some (.ext t)) : p = .ext t := by
  cases p <;> simp_all [asRule]

end StockTheorySourceView
