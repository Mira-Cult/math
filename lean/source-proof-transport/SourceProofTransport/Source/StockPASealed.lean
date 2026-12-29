import SourceProofTransport.Source.StockPreparedReady

/-! Recover the PA input aperture from the actual source reservation,
without trusting a shape match on an externally supplied request. -/
namespace StockPASealed
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope

structure View (r : Request) (ax : PAAxiom) : Prop where
  immediate : r.originalSequent = ⟨[],[ax.formula]⟩
  roof : r.target = StockNominalShells.bracket (nominal r.scope) r.context r.originalSequent
  selected : neg (form (nominal r.scope) ax.formula) ∈ r.target

theorem paProof {p : Pf} {ax : PAAxiom} (h : asRule p = some (.pa ax)) : p = .pa ax := by
  cases p <;> simp_all [asRule]

theorem viewAt {R : Root} {path : Site} {N : Cursor} {q : Seq} {r : Request} {ax : PAAxiom}
    (source : infer N.ctx N.proof = some q)
    (issued : reserveAt R path N q = some r)
    (rule : r.rule = .pa ax) : View r ax := by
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
            have hk : k = .pa ax := (congrArg Request.rule name).trans rule
            have hp : N.proof = .pa ax := paProof (hx.trans (congrArg some hk))
            have eq : q = ⟨[],[ax.formula]⟩ := by
              rw [hp] at source
              unfold infer at source
              split at source
              · exact (Option.some.inj source).symm
              · contradiction
            subst r
            refine ⟨eq,rfl,?_⟩
            change neg (form ν ax.formula) ∈ C
            rw [show C = StockNominalShells.bracket ν N.ctx q from rfl,eq]
            simp [StockNominalShells.bracket]
          · simp only [er,Option.bind_eq_bind,Option.bind,ite_eq_right hcheck] at relevant
            contradiction

theorem ownView {R : Root} {path : Site} (s : Sealed R path) {ax : PAAxiom}
    (rule : s.request.rule = .pa ax) : View s.request ax := by
  have h := s.issued
  unfold reserve at h
  cases hn : seek R path with
  | none => simp [hn] at h
  | some n =>
    cases hq : infer n.ctx n.proof with
    | none => simp [hn,hq] at h
    | some q =>
      exact viewAt (R := R) (path := path) (N := n) hq (by simpa [hn,hq] using h) rule

theorem strictReply {R : Root} {path : Site} (s : Sealed R path) {ax : PAAxiom}
    (rule : s.request.rule = .pa ax) :
    StockAllTheoryDirect.knownTheory s.request =
      some ⟨s.request,StockLogicalBase.embed (StockPALeavesSymbolicSix.kit s.request.target ax)⟩ := by
  simp [StockAllTheoryDirect.knownTheory,StockTheoryNatCovKits.knownTheory,
    StockTheoryRelationAdapters.theory,StockTheoryLeafInitial.initial,rule]

end StockPASealed
