import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSelectedTrees
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericTerms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (NumRep NumValue silentTrans silentBeta silentSpec silentAppR)
open NativeLongAsk.ParametricPR.Typed (cn cnTerm)

/-- Well-founded decorated trees, with explicit labels and executable
cover semantics at limits. No ordinal value or termination proof is a field. -/
inductive Decorated where
  | leaf (tag : Nat)
  | succ (tag : Nat) (child : Decorated)
  | limit (tag : Nat) (cover : Nat→Nat) (children : Nat→Decorated)

/-- Extensional answer algebra for the literal selected J fold. A
limit callback is tested on any observationally represented numeral. -/
structure JAnswer (g : Nat) (R : Ty) where
  kind : Graded g [] R .star
  leaf : Term
  succ : Term
  limit : Term
  leafValue : Value leaf
  succValue : Value succ
  limitValue : Value limit
  rep : Decorated → Term → Prop
  closePrefix : ∀ {t x y},Silent x y→rep t y→rep t x
  leafLaw : ∀ a k,NumRep a k→rep (.leaf a) (.app leaf k)
  succLaw : ∀ a d k r,NumRep a k→rep d r→rep (.succ a d) (.app (.app succ k) r)
  limitLaw : ∀ a cover children k c f,NumRep a k→
    (∀ n u,NumRep n u→NumRep (cover n) (.app c u))→
    (∀ n u,NumRep n u→rep (children n) (.app f u))→
    rep (.limit a cover children) (.app (.app (.app limit k) c) f)

def JAnswer.handlers {g R} (h : JAnswer g R) : List Term := [h.leaf,h.succ,h.limit]
def JAnswer.run {g R} (h : JAnswer g R) (t : Term) : Term := apps (.spec t R) h.handlers

/-- Selected operational representation of J, analogous to the
existing Church NumRep. The hidden tree need not be a finite syntax. -/
def JRep (g : Nat) (d : Decorated) (t : Term) : Prop :=
  ∃ v,Silent t v ∧ Value v ∧ ∀ R (h : JAnswer g R),h.rep d (h.run v)

theorem JRep.fold {g : Nat} {d : Decorated} {t : Term} (r : JRep g d t) {R : Ty} (h : JAnswer g R) :
    h.rep d (h.run t) := by
  obtain ⟨v,e,_,p⟩:=r
  exact h.closePrefix (silentApps (silentSpec e R) h.handlers) (p R h)

theorem JRep.prefix {g : Nat} {d : Decorated} {t u : Term} (h : Silent t u) (r : JRep g d u) : JRep g d t := by
  obtain ⟨v,e,hv,p⟩:=r
  exact ⟨v,silentTrans h e,hv,p⟩

/-- Applying the delayed raw callback evaluates just the numeral
argument, and then enters the actual selected J fold of that child. -/
theorem branchApplySelected (f : Term) (R : Ty) (hs : List Term) {u : Term} (hu : Value u) :
    Silent (.app (branchBody CN f R hs) u) (apps (.spec (.app f u) R) hs) := by
  have e := silentBeta CN (apps (.spec (.app (f.ren (·+1)) (.var 0)) R) (hs.map (Term.ren (·+1)))) hu
  have eq : (apps (.spec (.app (f.ren (·+1)) (.var 0)) R) (hs.map (Term.ren (·+1)))).plug u =
      apps (.spec (.app f u) R) hs := by
    unfold Term.plug
    rw [appsSub]
    simp [Term.sub,termSubRen,termSubId,List.map_map,Function.comp_def]
  rw [eq] at e
  exact e

#print axioms JRep.fold
end NativeLongAsk.IterativeCollapseTerms
