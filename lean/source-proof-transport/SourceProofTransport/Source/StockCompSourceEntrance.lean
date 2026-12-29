import SourceProofTransport.Source.StockSingletonSourcePorts
import SourceProofTransport.Source.StockCompGroundSourceBridge
import SourceProofTransport.Source.StockSourceRoofWell
import SourceProofTransport.Source.StockShapeWell

/-! Exact prerequisite of the actual Comp proof factory, excluding no
source well-typed body at a sort allowed by the original inference. -/
namespace StockCompSourceEntrance
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockFiniteFormulaType StockCompGroundPlug
open StockSingletonSourcePorts (View singleton)
open StockShapeWell StockGroundTarget

theorem compOrigin {p : Pf} {t : SortTy} {a : Fm}
    (h : asRule p = some (.comp t a)) : p = .comp t a := by
  cases p <;> simp_all [asRule]

structure Original (r : Request) (t : SortTy) (a : Fm) : Prop where
  owner : reserve r.root r.sourcePath = some r
  body : a.wf (r.context.push t) = true
  level : t.level+1 < r.context.length
  original : r.originalSequent = ⟨[],[compFormula t a]⟩
  inference : infer r.context (.comp t a) = some r.originalSequent
  wellRoof : well r.context.length r.target = true
  ports : View r (compFormula t a)

theorem original {R : Root} {path : Site} (s : Sealed R path) (t : SortTy) (a : Fm)
    (rule : s.request.rule = .comp t a) : Original s.request t a := by
  obtain ⟨N,q,_,infer',V⟩ := StockTheorySourceView.ownView s
  have actual := compOrigin (V.sourceRule.trans (congrArg some rule))
  have inferS : infer s.request.context (.comp t a) = some s.request.originalSequent := by
    rw [V.context,V.originalSequent,← actual]
    exact infer'
  have info : s.request.originalSequent = ⟨[],[compFormula t a]⟩ ∧
      t.level+1 < s.request.context.length ∧ a.wf (s.request.context.push t) = true := by
    unfold infer at inferS
    split at inferS
    · rename_i good
      exact ⟨(Option.some.inj inferS).symm,
        of_decide_eq_true (Bool.and_eq_true_iff.mp good).1,(Bool.and_eq_true_iff.mp good).2⟩
    · contradiction
  refine ⟨StockPreparedTheorySource.reserveSame s,info.2.2,info.2.1,info.1,inferS,
    StockSourceRoofWell.issued s (by have h := info.2.1; omega),?_⟩
  exact StockSingletonSourcePorts.source s _ (by rw [rule]; rfl) info.1

def matrix (r : Request) (t : SortTy) (a : Fm) : E := form (enter (nominal r.scope) t) a
def g (t : SortTy) : E := .guard t (.slot 0)
def w (r : Request) (t : SortTy) (a : Fm) : E := StockCanonicalSpec.witness t.level (g t) (matrix r t a)
def spec (r : Request) (t : SortTy) (a : Fm) : E := StockCanonicalSpec.canonicalSpec t.level (g t) (matrix r t a)
def gd (r : Request) (t : SortTy) (a : Fm) : E := .guard (.set t) (w r t a)
def sh (r : Request) (t : SortTy) (a : Fm) : E := shell t (g t) (matrix r t a)
def roof (r : Request) (t : SortTy) (a : Fm) : Br := packRoof r.target t (sh r t a) (w r t a)

theorem shaped {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) :
    form (nominal r.scope) (compFormula t a) = E.ex (t.level+1) (sh r t a) ∧
    E.plug (w r t a) 0 (sh r t a) = .conj (gd r t a) (spec r t a) := by
  exact StockCompGroundSourceBridge.complete_shift r.scope (by have e := h.level; omega) h.inference

theorem materialOperands {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) :
    OK r.context.length [t.level] (g t) .fm ∧
    OK r.context.length [t.level] (matrix r t a) .fm ∧
    OK r.context.length [] (w r t a) (.obj (t.level+1)) := by
  let k := r.context.length
  have fit : t.level < k := Nat.lt_of_succ_lt h.level
  have min : 1 < k := by have e := h.level; change t.level+1 < k at e; omega
  have hG : OK k [t.level] (g t) .fm :=
    guard min fit (.slot rfl fit)
  have noms := StockSourceRoofWell.frame r.context _ (StockKnownNumberTotal.nominalGround r.scope)
  have hA : OK k [t.level] (matrix r t a) .fm :=
    (noms.enter fit).form min (Ctx.push_length _ _) h.body
  exact ⟨hG,hA,.abs h.level (.conj hG hA)⟩

theorem selected {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) :
    ∃ p, r.ports.getLast? = some p ∧ p.source = .result ∧ p.coordinate = .right 0 ∧
      p.row = neg (E.ex (t.level+1) (sh r t a)) ∧
      StockSealedRelationTermSelf.atPort r.target p.index (neg (E.ex (t.level+1) (sh r t a))) = true := by
  obtain ⟨p,P,_,S,C,W,G⟩ := h.ports.last
  rw [(shaped h).1] at W
  exact ⟨p,P,S,C,W,decide_eq_true (G.trans (congrArg some W))⟩

theorem cert {r : Request} {t : SortTy} {a : Fm} (h : Original r t a) :
    (StockCanonicalSpec.buildCanonicalSpec t.level (g t) (matrix r t a) (roof r t a)).check
      r.context.length (neg (spec r t a)::roof r t a) = true := by
  obtain ⟨hG,hA,_⟩ := materialOperands h
  exact StockCanonicalSpec.buildCanonicalSpec_check h.level hG hA

end StockCompSourceEntrance
