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
  leaf : Tm g [] [] (.arr CN R)
  succ : Tm g [] [] (arrows [CN,R] R)
  limit : Tm g [] [] (arrows [CN,.arr CN CN,.arr CN R] R)
  leafValue : Value leaf.term
  succValue : Value succ.term
  limitValue : Value limit.term
  rep : Decorated → Term → Prop
  closePrefix : ∀ {t x y},Silent x y→rep t y→rep t x
  leafLaw : ∀ a k,NumRep a k→rep (.leaf a) (.app leaf.term k)
  succLaw : ∀ a d k r,NumRep a k→rep d r→rep (.succ a d) (.app (.app succ.term k) r)
  limitLaw : ∀ a cover children k c f,NumRep a k→
    (∀ n u,NumRep n u→NumRep (cover n) (.app c u))→
    (∀ n u,NumRep n u→rep (children n) (.app f u))→
    rep (.limit a cover children) (.app (.app (.app limit.term k) c) f)

def JAnswer.handlers {g R} (h : JAnswer g R) : List Term := [h.leaf.term,h.succ.term,h.limit.term]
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

variable {g : Nat}
theorem JRep.leaf {a : Nat} (tag : Tm g [] [] CN) (ht : NumRep a tag.term) : JRep g (.leaf a) (jLeaf tag).term := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  have e := jLeafSilent tag h.kind h.leaf h.succ h.limit h.leafValue h.succValue h.limitValue
  exact h.closePrefix e (h.leafLaw a tag.term ht)

theorem JRep.succ {a : Nat} {d : Decorated} (tag : Tm g [] [] CN) (child : Tm g [] [] J)
    (ht : NumRep a tag.term) (hc : JRep g d child.term) : JRep g (.succ a d) (jSucc tag child).term := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  have e := jSuccSilent tag child h.kind h.leaf h.succ h.limit h.leafValue h.succValue h.limitValue
  exact h.closePrefix e (h.succLaw a d tag.term (h.run child.term) ht (hc.fold h))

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

theorem JRep.limit {a : Nat} {cover : Nat→Nat} {children : Nat→Decorated}
    (tag : Tm g [] [] CN) (c : Tm g [] [] (.arr CN CN)) (cs : Tm g [] [] (.arr CN J))
    (ht : NumRep a tag.term)
    (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c.term u))
    (hs : ∀ n u,NumRep n u→JRep g (children n) (.app cs.term u)) :
    JRep g (.limit a cover children) (jLimit tag c cs).term := by
  refine ⟨_,.refl _,.gen _ _,?_⟩
  intro R h
  have e := jLimitSilent tag c cs h.kind h.leaf h.succ h.limit h.leafValue h.succValue h.limitValue
  apply h.closePrefix e
  apply h.limitLaw a cover children tag.term c.term (branchBody CN cs.term R h.handlers) ht hc
  intro n u hu
  obtain ⟨v,he,hv⟩:=hu
  have e₁ := silentAppR he (f:=branchBody CN cs.term R h.handlers) (.lam _ _)
  have e₂ := branchApplySelected cs.term R h.handlers hv.1
  exact h.closePrefix (silentTrans e₁ e₂) ((hs n v ⟨v,.refl _,hv⟩).fold h)

#print axioms JRep.fold
#print axioms JRep.leaf
#print axioms JRep.succ
#print axioms JRep.limit
end NativeLongAsk.IterativeCollapseTerms
