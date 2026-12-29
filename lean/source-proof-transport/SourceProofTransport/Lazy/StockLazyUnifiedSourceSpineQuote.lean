import SourceProofTransport.Lazy.StockLazyUnifiedModalFund
import SourceProofTransport.Lazy.StockLazyUnifiedQuantTotal

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (PaidHop Walk SealedHead Route Children makeRows)
open StockCanonicalArc (Hop Wanted)
open StockLazyUnifiedCell StockLazyUnifiedCommand
open StockLazyUnifiedAdminDebt (Block)
open StockArithmeticTerminal (badRoof)

def sleeveOp {k : Nat} {F D : Frame} : Sleeve k F D → StockCanonicalArc.Op
  | .notT a _ _ => .notT a
  | .notF a _ _ => .notF a
  | .andT a b .. => .andT a b
  | .fresh s a n .. => .fresh s a n
  | .allT s a t .. => .allT s a t

def spine {R : Root} {k : Nat} {F : Frame} : Code R k F → List StockCanonicalArc.Op
  | .sleeve s p => sleeveOp s :: spine p
  | .paint _ p | .cast _ p => spine p
  | _ => []

theorem actual_sleeve_op {k : Nat} {F : Frame} {site : Site} {n : Nat} {h : Hop}
    (p : PaidHop k site n F h)
    (s : Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F))
    (got : sleeve p = some s) :
    sleeveOp s = h.op := by
  cases h with
  | mk op i =>
    cases op <;> simp only [sleeve] at got <;> cases got <;> rfl

theorem unary_exact_quote {R : Root} {k : Nat} {F D : Frame} {site : Site} {n : Nat}
    {hs : List Hop} (walk : Walk k site n F hs D) (tail : Code R k D) (out : Code R k F)
    (built : unary walk tail = some out) :
    origin out = origin tail ∧ spine out = hs.map Hop.op ++ spine tail := by
  induction walk with
  | done =>
    have same := Option.some.inj built
    cases same
    exact ⟨rfl,rfl⟩
  | more p rest ih =>
    cases s : sleeve p with
    | none => simp [unary,s,Option.bind_eq_bind] at built
    | some h =>
      cases c : unary rest tail with
      | none => simp [unary,s,c,Option.bind_eq_bind] at built
      | some body =>
        have same : out = .sleeve h body := by
          simpa [unary,s,c,Option.bind_eq_bind] using built.symm
        subst out
        obtain ⟨same,ops⟩ := ih tail body c
        exact ⟨same,by simp only [spine,actual_sleeve_op p h s,ops,List.map_cons,List.cons_append]⟩

/-- Quote construction on an actual original one-child scope recipe.
The source child below the finite sleeves is the actual Route.view,
with its original rooted path, not an arbitrary generated lookalike. -/
theorem selected_unary_quote {R : Root} {k : Nat} {F : Frame} {parent : Handle R k F}
    (p : SealedHead R k F parent) (w : Wanted) (arcs : p.arcs = [w]) (noneGuard : p.guard = none)
    (out : Code R k F) (built : fromPlan p = some out) :
    ∃ actual : Route R k F parent w,
      origin out = some (seedOf actual.view.h) ∧
      spine out = w.reads.map Hop.op ∧
      actual.view.h.source.cursor.proof = w.authoredChild := by
  rcases p with ⟨qs,issued,proof,all⟩
  change qs = [w] at arcs
  change issued = none at noneGuard
  subst qs
  subst issued
  cases all with
  | cons actual tail =>
    cases tail
    have copied : unary actual.trace (.view actual.view) = some out := by
      simpa [fromPlan,Option.bind_eq_bind,Children.choose] using built
    obtain ⟨exact,ops⟩ := unary_exact_quote actual.trace (.view actual.view) out copied
    exact ⟨actual,exact,by simpa only [spine,List.append_nil] using ops,actual.child⟩

/-- Generalized funded reset for a quantified family with real
generated sleeve code, not only a bare authored Handle. Its static
origin is justified independently by selected_unary_quote. -/
theorem funded_generated_modal {R : Root} {k : Nat} {C F : Frame} {s old : Nat}
    {a t : E} {r : Role} (hk : 1 < k) (X : InstanceTests (badOrderedPole R k hk) s a)
    (hf : bound (bracket F) ≤ old) (ha : a.roof ≤ old)
    (P : Code R k (⟨r,neg (E.plug (.p s old) 0 a)⟩::F))
    (g : Env (Code R k) k C F) (ht : t.kind k [] = some (.obj s))
    (q : CCell R k C (neg (E.plug t 0 a))) (hq : X.negative q)
    (bodyIH : FamilyBody X hf ha P g) :
    let family : CCell R k C (pos (E.all s a)) := .family hf ha P g
    let x := samePlay (.specOut t ht family) q
    let actual := receivedNeg q (.nil (E.plug t 0 a))
    let body := (sourceScopes R k).specialize P hf ha ht
    let y : CCmd R k C := .exec body (.cons actual g)
    (∀ old : badRoof (bracket C) = true, Block hk x old 2 y old) ∧
      origin body = origin P ∧ accessible hk y ∧ accessible hk x := by
  let reset := modal_reset hk hf ha P g ht q
  have child := bodyIH (.id _) ht _ (X.receive hq)
  exact ⟨reset.block,rfl,child,accessible_go hk reset.chooses (accessible_go hk reset.enters child)⟩

#print axioms selected_unary_quote
#print axioms funded_generated_modal
end StockLazyUnifiedFront.ScopeCredit

