import StockSponsorTheoryLeafPR
import SourceProofTransport.Lazy.StockLazyUnifiedGlobal
import SourceProofTransport.Lazy.StockLazyUnifiedRecipeCustody
import SourceProofTransport.Lazy.StockLazyUnifiedSourceSpineQuote
/-!
**Search terms** · exact recipe price | compiler projection |
shared logical prefixes | paid principal slots | untyped unary walk

At a fork only the prefix before the split is shared. Use the actual
sleeve and principal-slot equations of ScopeCredit. The proof works by
inverting the build, without testing formula equality numerically.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

namespace Paths
open StockCanonicalArc (Op Hop Wanted)
open StockLazyLogicalPlan (Walk PaidHop SealedHead Route Children makeRows recipeChoices)
open StockLazyUnifiedFront (Sleeve sleeve principalSlot merge joinFork fromPlan generatedHead selectPlan)
open StockLazyUnifiedFront.ScopeCredit (sleeveOp sleeve_principal_slot actual_sleeve_op)
open StockLazyUnifiedFront renaming unary → generate
variable {site : Site} {n : Nat} {ls rs : List Hop}


def enclose (op : Op) (i : Nat) (p : Plan) : Plan :=
  match op with
  | .notT _ => extend i denyOut p
  | .notF _ => extend i affirmOut p
  | .andT .. => splitAt i p
  | .allT .. => extend i selectBody p
  | .fresh .. => family i p
  | _ => .stop

def nest : List Hop → Plan → Plan
  | [],p => p
  | x::xs,p => enclose x.op (x.principal.getD 0) (nest xs p)

def share : List Hop → List Hop → Plan → Plan → Plan
  | l::ls,_::rs,p,q =>
    match l.op with
    | .andF1 .. => offer (l.principal.getD 0) (nest ls p) (nest rs q)
    | _ => enclose l.op (l.principal.getD 0) (share ls rs p q)
  | _,_,_,_ => .stop

theorem paid (hk : 1 < k) {x : Hop} (l : PaidHop k site n F x)
    {s : Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F)}
    (e : sleeve l = some s)
    (c : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F)) :
    write hk (.sleeve s c) = enclose x.op (x.principal.getD 0) (write hk c) := by
  have ok := sleeve_principal_slot l s e
  have op := actual_sleeve_op l s e
  suffices ∀ {D} (v : Sleeve k F D) (d : Code R k D),
      write hk (.sleeve v d) = enclose (sleeveOp v)
        (StockLazyUnifiedFront.ScopeCredit.Sleeve.slot v) (write hk d) by
    rw [this,op,← ok]
    rfl
  intro D v d
  cases v <;> rfl

theorem unary_eq (hk : 1 < k) (l : Walk k site n F ls D)
    (p : Code R k D) {t : Code R k F} (z : generate l p = some t) :
    write hk t = nest ls (write hk p) := by
  induction l with
  | done => cases z; rfl
  | more y s ih =>
    rw [generate] at z
    obtain ⟨q,eq,mid⟩ := Option.bind_eq_some_iff.mp z
    obtain ⟨c,hc,ht⟩ := Option.bind_eq_some_iff.mp mid
    cases ht
    rw [paid hk y eq,ih _ hc]
    rfl

theorem shared (hk : 1 < k) {x : Hop} (l : PaidHop k site n F x)
    {s : Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F)}
    (e : sleeve l = some s)
    (c : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F))
    {p q : Plan} (child : write hk c = share ls rs p q) :
    write hk (.sleeve s c) = share (x::ls) (x::rs) p q := by
  rw [paid hk l e,child,share,← actual_sleeve_op l s e]
  clear e
  generalize (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F) = J at s
  cases s <;> rfl

theorem fork (hk : 1 < k) {x y : Hop}
    (l : PaidHop k site n F x) (r : PaidHop k site n F y)
    (L : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added x.op) ++ F))
    (M : Code R k (makeRows site F n (StockLazyLogicalPlan.Op.added y.op) ++ F))
    {t : Code R k F} (e : joinFork l r L M = some t)
    {p q : Plan} (a : write hk L = nest ls p) (b : write hk M = nest rs q) :
    write hk t = share (x::ls) (y::rs) p q := by
  rcases x with ⟨op,i⟩
  rcases y with ⟨jp,j⟩
  cases op <;> cases jp <;> try contradiction
  case andF1.andF2 a₁ b₁ a₂ b₂ =>
    by_cases x : a₁ = a₂
    · subst a₂
      by_cases y : b₁ = b₂
      · subst b₂
        by_cases ij : i = j
        · subst j
          simp [joinFork] at e
          subst t
          change offer _ (write hk L) (write hk M) = _
          rw [a,b,share,principalSlot l.focus (m:=neg (.conj a₁ b₁)) rfl]
          rfl
        · simp [joinFork,ij] at e
      · simp [joinFork,y] at e
    · simp [joinFork,x] at e

theorem merge_eq (hk : 1 < k) (l : Walk k site n F ls D) (r : Walk k site n F rs P)
    (L : Code R k D) (M : Code R k P) {t : Code R k F} (z : merge l r L M = some t) :
    write hk t = share ls rs (write hk L) (write hk M) := by
  induction l generalizing rs with
  | done => cases r <;> contradiction
  | more l a ih =>
    cases r with
    | done => contradiction
    | more r b =>
      rw [merge] at z
      split at z
      · rename_i e
        cases e
        obtain ⟨s,es,mid⟩ := Option.bind_eq_some_iff.mp z
        obtain ⟨c,ec,endEq⟩ := Option.bind_eq_some_iff.mp mid
        cases endEq
        exact shared hk l es c (ih _ _ ec)
      · obtain ⟨d,ed,mid⟩ := Option.bind_eq_some_iff.mp z
        obtain ⟨g,eg,ok⟩ := Option.bind_eq_some_iff.mp mid
        exact fork hk l r d g ok (unary_eq hk a L ed) (unary_eq hk b M eg)

#print axioms merge_eq
end Paths
end StockSponsor.Static
