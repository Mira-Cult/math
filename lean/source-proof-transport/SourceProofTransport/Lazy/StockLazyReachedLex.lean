import SourceProofTransport.Lazy.StockLazyNegativeLoanSafe
import SourceProofTransport.Lazy.StockLazyUnified

set_option warningAsError true

namespace StockLazyReachedLex
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockReadyAll (Value Env)
open StockLazyLexSafe (denial)
open StockLazyShellLocal (edgeRole)
open StockLazyRouteEnv (Extension Grow Running Action)

def suspension {k : Nat} {C : Frame} {m : Signed} : Value k C m → Prop
  | .suspend .. => True
  | _ => False

def pairSources {k : Nat} {C : Frame} {m : Signed} : Value k C m → Prop
  | .pair x y => suspension x ∧ suspension y
  | _ => True

def negOutSource {k : Nat} {C : Frame} {m : Signed} : Value k C m → Prop
  | .negOut x => denial x = false
  | .castN _ q => negOutSource q
  | _ => True

def Good {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) : Prop :=
  denial v = false ∧ pairSources v ∧ negOutSource v

def Fixed {k : Nat} {C F : Frame} : Env k C F → Prop
  | .nil => True
  | .cons v g => Good v ∧ Fixed g

theorem suspensionGood {k : Nat} {C : Frame} {m : Signed}
    (v : Value k C m) (h : suspension v) : Good v := by
  cases v <;> simp [suspension,Good,denial,pairSources,negOutSource] at *

theorem read {k : Nat} {C F : Frame} {r : Role} {m : Signed}
    (g : Env k C F) (h : Read F r m) (ok : Fixed g) : Good (g.read h) := by
  cases g with
  | nil => have e := h.hit; simp at e
  | @cons f x v t =>
    rcases h with ⟨i,hit⟩
    cases i with
    | zero =>
      have e : x = ⟨r,m⟩ := Option.some.inj hit
      cases e
      exact ok.1
    | succ i => exact read t ⟨i,hit⟩ ok.2
termination_by structural g

theorem pull {k : Nat} {C F D : Frame} (g : Env k C F) (p : ThinMap F D) (ok : Fixed g) :
    Fixed (g.pull p) := by
  induction p with
  | nil => trivial
  | cons q t ih => exact ⟨read g q ok,ih⟩

theorem pairLift {k : Nat} {C : Frame} {m : Signed} (v : Value k C m) (r : Row)
    (ok : pairSources v) : pairSources (v.lift r) := by
  cases v <;> try trivial
  case pair v w =>
    rcases ok with ⟨hv,hw⟩
    cases v <;> cases w <;> simp_all [suspension,pairSources,StockReadyAll.Value.lift]

theorem negativeLift {k : Nat} {C : Frame} {m : Signed}
    (v : Value k C m) (r : Row) (ok : negOutSource v) : negOutSource (v.lift r) := by
  cases v <;> try trivial
  case negOut t => exact (StockLazyLexSafe.denialLift t r).trans ok
  case castN z t => exact negativeLift t r ok
termination_by structural v

theorem lift {k : Nat} {C F : Frame} (g : Env k C F) (r : Row) (ok : Fixed g) :
    Fixed (g.lift r) := by
  cases g with
  | nil => trivial
  | cons v t =>
    exact ⟨⟨(StockLazyLexSafe.denialLift v r).trans ok.1.1,pairLift v r ok.1.2.1,
      negativeLift v r ok.1.2.2⟩,lift t r ok.2⟩
termination_by structural g

theorem seed {k : Nat} (C : Frame) : Fixed (Env.seed (k:=k) C) := by
  induction C with
  | nil => trivial
  | cons v t ih => exact ⟨⟨rfl,trivial,trivial⟩,lift (Env.seed t) v ih⟩

theorem lex {k : Nat} {C F : Frame} (g : Env k C F) (h : Fixed g) :
    StockLazyLexSafe.Safe g := by
  cases g with
  | nil => trivial
  | cons v t => exact ⟨h.1.1,lex t h.2⟩
termination_by structural g

theorem envExtension {k : Nat} {C F : Frame} {site : Site} {tag : Nat}
    {h : StockCanonicalArc.Hop} (p : StockLazyLogicalPlan.PaidHop k site tag F h)
    (g : Env k C F) (ok : Fixed g) :
    match StockLazyRouteEnv.extend p g with
    | .ready out => Fixed out
    | .needsApplication _ => True := by
  rcases h with ⟨op,ix⟩
  cases op <;> try trivial
  case notT a =>
    exact ⟨⟨rfl,trivial,(read g _ ok).1⟩,ok⟩
  case andT a b =>
    let q := StockLazyRouteEnv.principalRead p.focus (m:=pos (.conj a b)) rfl
    have okRead := (read g q.2 ok).2.1
    dsimp [StockLazyRouteEnv.extend]
    split
    · rename_i out e
      split at e
      · rename_i u v here
        have selected : g.read q.2 = .pair u v := here
        rw [selected] at okRead
        cases e
        exact ⟨suspensionGood u okRead.1,suspensionGood v okRead.2,ok⟩
      · contradiction
    · trivial

theorem directStep {R : Root} {k : Nat} {C F : Frame} {site : Site} {tag : Nat}
    (j : Running R k C site tag F) (ok : Fixed j.env) :
    match StockLazyRouteEnv.next j with
    | .go y => Fixed y.env
    | .body y => Fixed y.captured
    | .held _ _ old => Fixed old := by
  cases h : StockLazyLogicalExec.step j.control with
  | atBody v => simpa only [StockLazyRouteEnv.next,h] using pull j.env v.pull ok
  | advance p t =>
    have safe := envExtension p j.env ok
    cases e : StockLazyRouteEnv.extend p j.env with
    | ready q => simpa only [StockLazyRouteEnv.next,h,e] using safe
    | needsApplication r => simpa only [StockLazyRouteEnv.next,h,e] using ok

/-- Any finite source-seeded fragment built from actual direct go and
body handoff has the same lexical invariant without an external
'Safety of this reached state' premise. A held edge cannot extend it. -/
inductive Reached (R : Root) (k : Nat) (C : Frame) :
    {F : Frame} → Env k C F → Prop where
  | seed : Reached R k C (Env.seed C)
  | go {F : Frame} {site : Site} {tag : Nat} {j : Running R k C site tag F} {h : StockCanonicalArc.Hop}
      {y : Running R k C site (tag+1) (Grow site tag F h)} :
    Reached R k C j.env → StockLazyRouteEnv.next j = .go y → Reached R k C y.env
  | body {F : Frame} {site : Site} {tag : Nat} {j : Running R k C site tag F}
      {y : StockLazyRouteEnv.AtSource R k C} :
    Reached R k C j.env → StockLazyRouteEnv.next j = .body y → Reached R k C y.captured

theorem Reached.fixed {R : Root} {k : Nat} {C F : Frame} {g : Env k C F}
    (p : Reached R k C g) : Fixed g := by
  induction p with
  | seed => exact StockLazyReachedLex.seed C
  | @go _ _ _ j _ y _ e ih => simpa only [e] using directStep j ih
  | @body _ _ _ j y _ e ih => simpa only [e] using directStep j ih

theorem reachedLexicalFlow {R : Root} {k : Nat} {C F D : Frame} {site : Site} {b : E}
    {n : Nat} {l : Role} (x : StockLazyReadyAllR.Captured R k C F site)
    (z : StockReadyMath.Zig StockReadyMath.rootBeta b (.all x.s x.a) n)
    (g : Env k C D) (p : Read D l (pos (.neg b))) (attained : Reached R k C g)
    (old : StockArithmeticTerminal.badRoof (bracket C) = true) :
    (StockLazyNegativeLoan.flow x z (g.read p)).isSome = true :=
  StockLazyNegativeLoanSafe.flow_total_fromLexicalRead x z g p (lex g attained.fixed) old

#print axioms reachedLexicalFlow
end StockLazyReachedLex
