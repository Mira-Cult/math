import SourceProofTransport.Source.StockNatMemberTotal

/-! Constructive dispatch interface for the two actual source-authored
moving-member demands. Its evidence is local ports and typed Number
support, not a finished covariance literal or assumed solver success. -/
namespace StockIndMemberServeLocal
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockNatMatrixCov StockNatMemberTotal
open StockGroundTarget StockPreparedNatPair StockLinkedNumberTotal

structure Inputs (r : Cov) (H : Frame) (u : NumTm) (j : Nat) (d : Line) : Prop where
  chosen : initial r = some H
  matrix : r.matrix = .memN u j
  minimum : 1 < r.owner.context.length
  roof : well r.owner.context.length r.roof = true
  same : H.namesL .real j = H.namesR .real j
  guard : H.guardAt .real j r.roof (H.namesL .real j) = true
  line : scopedLine H u = some d
  closed : ClosedAt 0 (H.namesL .real j)
  typeL : OK r.owner.context.length [] (num H.namesL u) (.obj 0)
  typeR : OK r.owner.context.length [] (num H.namesR u) (.obj 0)
  input : r.roof[3]? = some (pos (.ap (H.namesL .real j) (num H.namesL u)))
  output : r.roof[0]? = some (neg (.ap (H.namesR .real j) (num H.namesR u)))
  lower : let q := memberNeed H u j r.roof d
    q.l.value = num H.namesL u ∧ q.r.value = num H.namesR u ∧
    well r.owner.context.length q.roof = true ∧ d.check r.owner.context.length q.roof = true ∧
    d.ends = (num H.namesL u,num H.namesR u) ∧
    Base r.owner.context.length q.l q.roof ∧ Base r.owner.context.length q.r q.roof

theorem dispatch {r : Cov} {H : Frame} {u : NumTm} {j : Nat} {d : Line}
    (S : Inputs r H u j d) :
    ∃ t, serveCov r = some t ∧ t.audit r.owner.context.length r.roof = true := by
  let C := r.roof
  let k := r.owner.context.length
  have post : neg (.ap (H.namesL .real j) (num H.namesR u)) ∈ C := by
    rw [S.same]
    exact memAt S.output
  obtain ⟨p,t,prep,solved,aud⟩ := solveFromPrepared H u j C d
    S.minimum S.roof S.same S.guard S.line S.closed S.typeL S.typeR
    (memAt S.input) post S.lower
  have ent : StockNatMatrixCov.prepare H r.matrix C 3 0 = some p := by
    rw [S.matrix]
    have plus : StockNatMatrixCov.atPort C 3 (pos (form H.namesL (.memN u j))) = true :=
      decide_eq_true S.input
    have minus : StockNatMatrixCov.atPort C 0 (neg (form H.namesR (.memN u j))) = true :=
      decide_eq_true S.output
    change StockNatMatrixCov.prepare H (.mem .nat (.num u) (.setVar .nat j)) C 3 0 = some p
    change StockNatMatrixCov.atPort C 3 (pos (form H.namesL (.mem .nat (.num u) (.setVar .nat j)))) = true at plus
    change StockNatMatrixCov.atPort C 0 (neg (form H.namesR (.mem .nat (.num u) (.setVar .nat j)))) = true at minus
    rw [StockNatMatrixCov.prepare.eq_3,plus,minus]
    exact prep
  refine ⟨t,?_,aud⟩
  change ((initial r).bind (fun F => (StockNatMatrixCov.prepare F r.matrix C 3 0).bind
    (StockNatMatrixCov.solve k C))) = some t
  rw [S.chosen,Option.bind_some,ent,Option.bind_some,solved]

/-- Both exact pending sibling slots use their own Boolean-selected frame,
scoped Number recipes, line, and selected positive/negative ports, even
if some printed material or old name is shared. -/
theorem both {a b : SiteHole}
    {F G : Frame} {u v : NumTm} {j m : Nat} {d e : Line}
    (L : Inputs a.work F u j d) (R : Inputs b.work G v m e) :
    ∃ p q, serveCov a.work = some p ∧ serveCov b.work = some q ∧
      p.audit a.work.owner.context.length a.work.roof = true ∧
      q.audit b.work.owner.context.length b.work.roof = true := by
  obtain ⟨p,pServe,pAudit⟩ := dispatch L
  obtain ⟨q,qServe,qAudit⟩ := dispatch R
  exact ⟨p,q,pServe,qServe,pAudit,qAudit⟩

end StockIndMemberServeLocal
