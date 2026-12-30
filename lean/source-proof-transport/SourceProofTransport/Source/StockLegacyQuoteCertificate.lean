import SourceProofTransport.Source.StockLegacySetQuote
import SourceProofTransport.Source.StockEqReflHigherSource

/-! Original source occurrence -> checked quote syntax / genuine old
preparation. The quote projection uses only the authored sort; its local
cost witnesses are proof-erased, not material evaluation at launch. -/
namespace StockLegacyQuoteCertificate
open Z3Source RichGentzen RichGentzen.Signed
open StockLegacyNumericQuote StockLegacySetQuote StockLegacyReadBudget
open StockSealedRelation
open StockTheoryLeafEnvelope (Root Sealed nominal)
open StockSingletonSourcePorts StockEqReflHigherSource
open StockTheoryRelationAdapters (physical)

def reserveRead (r : StockTheoryLeafEnvelope.Request) (t : SortTy) (u : Tm) : Option Request := do
  let s := SortTy.set t
  let x := obj (nominal r.scope) u
  let out ← physical r (.right 0) (neg (.equality s x x))
  match u with
  | .setVar a i =>
    if a = t then
      let n ← physical r (.guard s i) (pos (.guard s x))
      return ⟨s,.relation,.read x x n,r.target,out⟩
    else none
  | _ => none

theorem compilerEq (r : StockTheoryLeafEnvelope.Request) (t : SortTy) (u : Tm) :
    StockTheoryRelationAdapters.reflexive r (.set t) u =
      (reserveRead r t u).bind (StockRelationBuckets.solveOneRoot r.context.length) := by
  unfold StockTheoryRelationAdapters.reflexive reserveRead
  dsimp only
  cases u with
  | num n =>
    cases e : physical r (.right 0) (neg (.equality (.set t) (obj (nominal r.scope) (.num n))
      (obj (nominal r.scope) (.num n)))) <;> simp [bind,Option.bind]
  | setVar s i =>
    by_cases equal : s = t
    · subst s
      let x := obj (nominal r.scope) (.setVar t i)
      cases e : physical r (.right 0) (neg (.equality (.set t) x x)) with
      | none => simp [x] at e; simp [bind,Option.bind]
      | some j =>
        simp [x] at e
        simp only [bind,Option.bind]
        cases d : physical r (.guard (.set t) i) (pos (.guard (.set t) x)) <;>
          (simp [x] at d; simp [pure])
    · cases e : physical r (.right 0) (neg (.equality (.set t) (obj (nominal r.scope) (.setVar s i))
        (obj (nominal r.scope) (.setVar s i)))) <;> simp [bind,Option.bind,equal]

theorem readReceipt {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl (.set t) u) :
    ∃ q : Request, reserveRead s.request t u = some q ∧
      q.sort = .set t ∧ q.roof = s.request.target ∧
      StockLegacyReadClosure.Read s.request.context.length q := by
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
  let req : Request := ⟨j,.relation,.read x x iOld,C,p.index⟩
  have root := StockSourceRoofWell.issued s min
  have at' : C[iOld]? = some (pos (.equality j x x)) := face
  have code : StockLegacyReadClosure.Read r.context.length req :=
    ⟨⟨x,x,iOld,rfl,rfl,ox,ox,at',target⟩,root⟩
  refine ⟨req,?_,rfl,rfl,code⟩
  unfold reserveRead
  change (physical r (.right 0) (neg (.equality j x x))).bind _ = _
  rw [right]
  change (if t = t then (physical r (.guard j i) (pos (.guard j x))).bind _ else none) = _
  rw [ite_eq_left rfl]
  change physical r (.guard j i) (pos (.guard j x)) = some iOld at left
  rw [left]
  rfl

def quoteOriginal (r : StockTheoryLeafEnvelope.Request) : Option Nat :=
  match r.rule with
  | .eqRefl (.set t) _ => some (tariff (t.level+1))
  | _ => none

theorem original {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (u : Tm)
    (rule : s.request.rule = .eqRefl (.set t) u) :
    ∃ q, reserveRead s.request t u = some q ∧ quoteOriginal s.request = some (quote q) ∧
      StockLegacyReadArity.Plan s.request.context.length q (StockLegacyReadArity.units q.sort.level) ∧
      StockLegacyReadArity.units q.sort.level + 1 = 2^(q.sort.level+1) := by
  obtain ⟨q,key,sort,_,ready⟩ := readReceipt s t u rule
  have view := StockEqReflHigherSource.original s (.set t) u rule
  have fit : q.sort.level < s.request.context.length := by rw [sort]; exact of_decide_eq_true view.1
  have hk : 1 < s.request.context.length := by rw [sort] at fit; change t.level+1 < _ at fit; omega
  have H := requestPlan hk fit ready
  exact ⟨q,key,by simp [quoteOriginal,rule,quote,sort,SortTy.level],H⟩

end StockLegacyQuoteCertificate
