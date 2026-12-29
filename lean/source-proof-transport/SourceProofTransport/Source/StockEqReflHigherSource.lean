import SourceProofTransport.Source.StockSingletonSourcePorts
import SourceProofTransport.Source.StockLegacyReadTotal
import SourceProofTransport.Source.StockNatCovOfFrame
import SourceProofTransport.Source.StockAllTheoryDirect
import SourceProofTransport.Source.StockSourceRoofWell
import SourceProofTransport.Source.StockTheoryRelationAdapters

/-! Arbitrary original higher EqRefl on the actual signed inherited Good
coordinate. Uses the actual legacy scheduler and its different
Nat-base solver, with no equality assumed to the newer term solver. -/
namespace StockEqReflHigherSource
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockSingletonSourcePorts StockIndOriginalGuardTable
open StockTheoryRelationAdapters (physical)
open StockSealedRelation (Sketch)

theorem pf {q : Pf} {j : SortTy} {u : Tm} (h : asRule q = some (.eqRefl j u)) :
    q = .eqRefl j u := by cases q <;> simp_all [asRule]

theorem original {R : Root} {path : Site} (s : Sealed R path) (j : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl j u) :
    s.request.context.allows j = true ∧ u.has s.request.context j = true ∧
      View s.request (.eq j u u) := by
  obtain ⟨N,q,_,infer',h⟩ := StockTheorySourceView.ownView s
  have exact := pf (h.sourceRule.trans (congrArg some rule))
  rw [exact,← h.context,← h.originalSequent] at infer'
  unfold infer at infer'
  split at infer'
  · rename_i test
    have g := Bool.and_eq_true_iff.mp test
    have end' := (Option.some.inj infer').symm
    exact ⟨g.1,g.2,source s _ (by rw [rule]; rfl) end'⟩
  · contradiction

theorem actualGuard {r : StockTheoryLeafEnvelope.Request} {s : SortTy} {i : Nat}
    (T : Table r) (allow : r.context.allows s = true) (idx : i < r.context.depth s) :
    ∃ p, physical r (.guard s i) (pos (.guard s (nominal r.scope s i))) = some p ∧
      r.target[p]? = some (pos (.guard s (nominal r.scope s i))) := by
  obtain ⟨a,member,labeled⟩ := T.found s i allow idx
  let filter : Port → Bool := fun p => decide (p.coordinate = .guard s i)
  have hit : (r.ports.find? filter).isSome :=
    List.find?_isSome.mpr ⟨a,member,decide_eq_true labeled⟩
  let b := (r.ports.find? filter).get hit
  have found : r.ports.find? filter = some b := Option.eq_some_of_isSome hit
  have same : b.coordinate = .guard s i := of_decide_eq_true (List.find?_some (p := filter) found)
  have face := T.every b (List.mem_of_find?_eq_some found) s i same
  have real := (StockIndOriginalGuardTable.physical T (List.mem_of_find?_eq_some found)).2
  rw [face] at real
  refine ⟨b.index,?_,real⟩
  unfold StockTheoryRelationAdapters.physical
  change (r.ports.find? filter).bind _ = _
  rw [found]
  change (if b.row = _ ∧ r.target[b.index]? = _ then _ else _) = _
  rw [ite_eq_left ⟨face,real⟩]

theorem exactLiteral {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl (.set t) u) :
    ∃ out, StockTheoryRelationAdapters.reflexive s.request (.set t) u = some out ∧
      out.audit s.request.context.length s.request.target = true := by
  let r := s.request
  let C := r.target
  let x := obj (nominal r.scope) u
  let j := SortTy.set t
  have S := original s j u rule
  have level : j.level < r.context.length := of_decide_eq_true S.1
  have min : 1 < r.context.length := by change t.level+1 < r.context.length at level; omega
  obtain ⟨i,shape,_,index⟩ := StockNatCovOfFrame.setTerm S.2.1
  subst u
  obtain ⟨p,_,find,_,_,form,actual⟩ := S.2.2.last
  have target : C[p.index]? = some (neg (.equality j x x)) := actual.trans (congrArg some form)
  have right : physical r (.right 0) (neg (.equality j x x)) = some p.index := by
    unfold StockTheoryRelationAdapters.physical
    rw [find]
    change (if p.row = _ ∧ C[p.index]? = _ then _ else _) = _
    rw [ite_eq_left ⟨form,target⟩]
  obtain ⟨iOld,left,face⟩ := actualGuard S.2.2.table S.1 index
  have ox : OK r.context.length [] x (.obj j.level) := (StockSourceRoofWell.frame r.context _
    (StockKnownNumberTotal.nominalGround r.scope)).obj min S.2.1
  let req : StockSealedRelation.Request := ⟨j,.relation,.read x x iOld,C,p.index⟩
  have root := StockSourceRoofWell.issued s min
  have at' : C[iOld]? = some (pos (.equality j x x)) := face
  have code : StockLegacyReadClosure.Read r.context.length req :=
    ⟨⟨x,x,iOld,rfl,rfl,ox,ox,at',target⟩,root⟩
  obtain ⟨out,done,checked⟩ := StockLegacyReadTotal.oneRoot min level code
  refine ⟨out,?_,checked⟩
  unfold StockTheoryRelationAdapters.reflexive
  change (physical r (.right 0) (neg (.equality j x x))).bind _ = _
  rw [right]
  change (if t = t then (physical r (.guard j i) (pos (.guard j x))).bind _ else none) = _
  rw [ite_eq_left rfl]
  change physical r (.guard j i) (pos (.guard j x)) = some iOld at left
  rw [left]
  exact done

theorem historical {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl (.set t) u) :
    ∃ out, out.audit s.request.context.length s.request.target = true ∧
      StockAllTheoryDirect.knownTheory s.request = some ⟨s.request,StockLogicalBase.embed out⟩ := by
  obtain ⟨p,run,check⟩ := exactLiteral s t u rule
  refine ⟨p,check,?_⟩
  unfold StockAllTheoryDirect.knownTheory
  rw [rule]
  change StockTheoryNatCovKits.knownTheory s.request = _
  unfold StockTheoryNatCovKits.knownTheory
  rw [rule]
  change StockTheoryRelationAdapters.theory (fun _ => none) s.request = _
  unfold StockTheoryRelationAdapters.theory
  rw [rule]
  change (StockTheoryRelationAdapters.reflexive s.request (.set t) u).map _ = _
  rw [run]
  rfl

end StockEqReflHigherSource
