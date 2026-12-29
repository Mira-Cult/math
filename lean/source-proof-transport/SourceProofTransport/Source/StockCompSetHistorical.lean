import SourceProofTransport.Source.StockCompSetRender
import SourceProofTransport.Source.StockTermBucketsTotal

/-! The unchanged selected higher-sort Comp provider is total on any
original sealed authored matrix, including quantification at higher sort.
No substituted recursive proof solver or runtime tests appear. -/
namespace StockCompSetHistorical
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope (Request Root Sealed)
open StockCompSourceEntrance StockCompGoodRosters StockCompSetPrepared
open StockCompSetPlan StockCompSetSchedule StockCompSetRender StockCompCanonicalDirect
open StockTermBucketsTotal
open StockTermRelationBuckets (Exterior)
open StockSetMatrixCov (Plan)
open StockBucketOrderedFill (Shape)

def extG (r : Request) (t : SortTy) (a : Fm) (v : Bool) : Exterior :=
  let d := need r t a v
  ⟨d.roof,r.context.length,.hole d⟩

def extC (r : Request) (t : SortTy) (a : Fm) (v : Bool) (p : Plan) : Exterior :=
  ⟨Hi r (.set t) a v,r.context.length,p⟩

theorem extEq (r : Request) (t : SortTy) (a : Fm) (p q : Plan) :
    (jobs r t a p q).filterMap (fun j => j.work.exterior r.context.length) =
      [extG r t a false,extC r t a false p,extG r t a true,extC r t a true q] := rfl

theorem covers {r : Request} {t : SortTy} {a : Fm} (h : Original r (.set t) a) (v : Bool)
    {xs : List Exterior} {rl : List (List StockSealedRelationTermSelf.Request)}
    (tail : Inputs r.context.length xs rl) :
    Inputs r.context.length (extG r t a v::xs) ([need r t a v]::rl) := by
  obtain ⟨G,W,d⟩ := needTyped h v
  exact .next (Nat.le_refl _) W (.hole _ d) (fun q m => (List.mem_singleton.mp m).symm ▸ G) tail

theorem exactLiteral {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (a : Fm)
    (rule : s.request.rule = .comp (.set t) a) :
    ∃ out, out.audit s.request.context.length s.request.target = true ∧
      StockCompCanonicalDirect.kit s.request =
        some ⟨s.request,StockLogicalBase.embed out⟩ := by
  let r := s.request
  have h := original s (.set t) a rule
  have hk : 1 < r.context.length := by have e := h.level; change t.level+2 < r.context.length at e; omega
  obtain ⟨p,rs,L,P,W,E⟩ := localPrep s h false
  obtain ⟨q,ss,M,Q,V,F⟩ := localPrep s h true
  have inputs : Inputs r.context.length
      [extG r t a false,extC r t a false p,extG r t a true,extC r t a true q]
      [[need r t a false],rs,[need r t a true],ss] :=
    covers h false (.next (Nat.le_refl _) W P E
      (covers h true (.next (Nat.le_refl _) V Q F .nil)))
  obtain ⟨ys,batch',out⟩ := batch hk inputs
  cases out with
  | @next _ g0 _ _ ag0 out =>
    cases out with
    | @next _ p0 _ _ ap0 out =>
      cases out with
      | @next _ g1 _ _ ag1 out =>
        cases out with
        | @next _ p1 _ _ ap1 out =>
          cases out
          have B := StockCompSetPlan.prepareEq h rule L M
          have run := renderEq h (by rw [extEq]; exact batch') ag0 ap0 ag1 ap1
          have checked := StockCompLiteralJoin.packAudit h (StockCompLiteralJoin.goodCheck h
            (Bool.and_eq_true_iff.mp ag0).2 (Bool.and_eq_true_iff.mp ap0).2
            (Bool.and_eq_true_iff.mp ag1).2 (Bool.and_eq_true_iff.mp ap1).2)
          refine ⟨output r t a g0 p0 g1 p1,checked,?_⟩
          change kit r = _
          unfold kit
          rw [B]
          change (render (blueprint r t a p q)).bind _ = _
          rw [run]
          rfl

end StockCompSetHistorical
