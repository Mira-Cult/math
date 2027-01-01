import OrdinalAnalysisMathlib.TraceIndexedOrdinal

/-! Recursive comparison of literal indexed ordinal trees, relative only
to the nominated finite trace pair tables. The runtime functions below
never receive an ordinal or denotation proof. -/
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u
open Capability.Operator
variable {F : OrderFunctor.{u+1}} {S : FiniteSupport F}

noncomputable def ordinalDiagram {k l : Nat} (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) : Fin k→Fin l→Ordering := by
  classical
  exact fun i j=>if v i<w j then .lt else if w j<v i then .gt else .eq

/-- Actual nominated finite trace pair comparison, whose only runtime
inputs are the two numerical labels and their finite cross-order diagram.
Exactness is restricted to increasing tuples, as in the trace theorem. -/
structure PairDecision (L : Alphabet S) where
  admittedCheck : Nat → Bool
  admittedExact : ∀ r,admittedCheck r=true ↔ L.signature.admitted r
  labelBefore : (r s : Nat) → (Fin (L.signature.arity r)→Fin (L.signature.arity s)→Ordering) → Bool
  labelExact : ∀ r s (hr : L.signature.admitted r) (hs : L.signature.admitted s)
    (v : Fin (L.signature.arity r)→OrdVal.{u}) (w : Fin (L.signature.arity s)→OrdVal.{u})
    (hv : StrictMono v) (hw : StrictMono w),
    labelBefore r s (ordinalDiagram v w)=true ↔
      (F.obj omegaOneOrder.{u}).lt ((F.map (tupleEmbed v hv)).embed (L.decode r hr).val)
        ((F.map (tupleEmbed w hw)).embed (L.decode s hs).val)

variable {L : Alphabet S} (Q : PairDecision L)

/-- The actual BH comparison is a recursive computation on finite trees.
Finite pair diagrams use only smaller argument comparisons. A proper
argument against the opposite parent also strictly reduces total height. -/
def lessCheck : IndexedOrdinalTerm L.signature → IndexedOrdinalTerm L.signature → Bool
  | .var x, _=>nomatch x
  | _, .var x=>nomatch x
  | .app r xs, .app s ys=>
    let d := fun i j=>if lessCheck (xs i) (ys j) then Ordering.lt
      else if lessCheck (ys j) (xs i) then Ordering.gt else Ordering.eq
    (Q.labelBefore r s d && (List.finRange (L.signature.arity r)).all (fun i=>lessCheck (xs i) (.app s ys))) ||
      (List.finRange (L.signature.arity s)).any (fun j=> !(lessCheck (ys j) (.app r xs)))
termination_by a b=>height L.signature a+height L.signature b
decreasing_by
  all_goals simp_wf
  all_goals
    try have hx := height_child L.signature r xs i
    try have hy := height_child L.signature s ys j
    omega

/-- The finite-tuple BH rule uses only argument comparisons and the
finite trace comparator. -/
theorem tupleRule (C : MinimalCollapse S omegaOneOrder.{u})
    {k l : Nat} (t : FullTrace S k) (s : FullTrace S l) (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u})
    (hv : StrictMono v) (hw : StrictMono w) :
    let a := (F.map (tupleEmbed v hv)).embed t.val
    let b := (F.map (tupleEmbed w hw)).embed s.val
    omegaOneOrder.lt (C.theta a) (C.theta b) ↔
      ((F.obj omegaOneOrder.{u}).lt a b ∧ ∀ i,omegaOneOrder.lt (v i) (C.theta b)) ∨
       ∃ j, ¬omegaOneOrder.lt (w j) (C.theta a) := by
  dsimp only
  rw [C.thetaCompare]
  constructor
  · rintro (⟨h,hs⟩|⟨x,hx,e|e⟩)
    · exact Or.inl ⟨h,fun i=>hs _ ((mappedTraceSupport S t v hv (v i)).mpr ⟨i,rfl⟩)⟩
    · obtain ⟨j,rfl⟩ := (mappedTraceSupport S s w hw x).mp hx
      exact Or.inr ⟨j,fun l=>omegaOneOrder.irrefl _ (e ▸ l)⟩
    · obtain ⟨j,rfl⟩ := (mappedTraceSupport S s w hw x).mp hx
      exact Or.inr ⟨j,fun l=>omegaOneOrder.irrefl _ (omegaOneOrder.trans _ _ _ e l)⟩
  · rintro (⟨h,hs⟩|⟨j,hj⟩)
    · refine Or.inl ⟨h,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := (mappedTraceSupport S t v hv x).mp hx
      exact hs i
    · refine Or.inr ⟨w j,(mappedTraceSupport S s w hw _).mpr ⟨j,rfl⟩,?_⟩
      exact (omegaOneOrder.total _ _).elim Or.inl (fun h=>h.elim Or.inr (fun l=>False.elim (hj l)))

/-- Exact comparison of any two structurally denoting trees. The proof
mirrors the actual total-height recursion; no assumed rank comparator. -/
theorem lessExact (C : MinimalCollapse S omegaOneOrder.{u})
    {t s : IndexedOrdinalTerm L.signature} {x y : OrdVal.{u}}
    (ht : Denotes L C t x) (hs : Denotes L C s y) : lessCheck Q t s=true ↔ omegaOneOrder.lt x y := by
  classical
  generalize hn : height L.signature t+height L.signature s=n
  induction n using Nat.strongRecOn generalizing t s x y with
  | ind n ih =>
    cases ht with
    | var e => exact nomatch e
    | app r xs v x hr hxs hex =>
      cases hs with
      | var e => exact nomatch e
      | app s ys w y hs hys hey =>
        obtain ⟨hv,ev⟩:=applySome L C r hr v x hex
        obtain ⟨hw,ew⟩:=applySome L C s hs w y hey
        have hxi (i : Fin (L.signature.arity r)) := height_child L.signature r xs i
        have hyj (j : Fin (L.signature.arity s)) := height_child L.signature s ys j
        have cross (i : Fin (L.signature.arity r)) (j : Fin (L.signature.arity s)) :
            lessCheck Q (xs i) (ys j)=true ↔ v i<w j :=
          ih _ (by have := hxi i; have := hyj j; omega) (hxs i) (hys j) rfl
        have rev (i : Fin (L.signature.arity r)) (j : Fin (L.signature.arity s)) :
            lessCheck Q (ys j) (xs i)=true ↔ w j<v i :=
          ih _ (by have := hxi i; have := hyj j; omega) (hys j) (hxs i) rfl
        have left (i : Fin (L.signature.arity r)) : lessCheck Q (xs i) (.app s ys)=true ↔ omegaOneOrder.lt (v i) y :=
          ih _ (by have := hxi i; omega) (hxs i) (.app s ys w y hs hys hey) rfl
        have right (j : Fin (L.signature.arity s)) : lessCheck Q (ys j) (.app r xs)=true ↔ omegaOneOrder.lt (w j) x :=
          ih _ (by have := hyj j; omega) (hys j) (.app r xs v x hr hxs hex) rfl
        have diagram : (fun i j=>if lessCheck Q (xs i) (ys j) then Ordering.lt
            else if lessCheck Q (ys j) (xs i) then Ordering.gt else Ordering.eq)=ordinalDiagram v w := by
          funext i j
          simp only [ordinalDiagram, ←cross i j, ←rev i j]
        have neg (j : Fin (L.signature.arity s)) : (!(lessCheck Q (ys j) (.app r xs)))=true ↔ ¬omegaOneOrder.lt (w j) x := by
          constructor
          · intro h l
            have ht := (right j).mpr l
            rw [ht] at h
            contradiction
          · intro h
            cases hc : lessCheck Q (ys j) (.app r xs)
            · rfl
            · exact False.elim (h ((right j).mp hc))
        rw [lessCheck]
        simp only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_finRange,true_implies,true_and,
          diagram,Q.labelExact r s hr hs v w hv hw,left,neg]
        rw [←ev,←ew]
        exact (tupleRule C (L.decode r hr) (L.decode s hs) v w hv hw).symm

/-- The admissibility test checks numerical label admission, all proper
subtrees, and the actual increasing tuple condition using lessCheck. -/
def legalCheck : IndexedOrdinalTerm L.signature → Bool
  | .var x=>nomatch x
  | .app r args=>
    (Q.admittedCheck r && (List.finRange (L.signature.arity r)).all (fun i=>legalCheck (args i))) &&
      (List.finRange (L.signature.arity r)).all (fun i=>(List.finRange (L.signature.arity r)).all
        (fun j=>if i<j then lessCheck Q (args i) (args j) else true))
termination_by t=>height L.signature t
decreasing_by exact height_child _ _ _ _

/-- This decides the exact structural denotation domain, not a static
syntactic subset which misses legal terms. -/
theorem legalExact (C : MinimalCollapse S omegaOneOrder.{u}) (t : IndexedOrdinalTerm L.signature) :
    legalCheck Q t=true ↔ ∃ x,Denotes L C t x := by
  classical
  generalize hn : height L.signature t=n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases t with
    | var e=>exact nomatch e
    | app r args=>
      have sub (i : Fin (L.signature.arity r)) := ih _ (hn ▸ height_child L.signature r args i) (args i) rfl
      rw [legalCheck]
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,Q.admittedExact]
      constructor
      · rintro ⟨⟨hr,hchild⟩,hpair⟩
        have all (i : Fin (L.signature.arity r)) := (sub i).mp (hchild i)
        let v (i : Fin (L.signature.arity r)) := Classical.choose (all i)
        have hvd (i : Fin (L.signature.arity r)) : Denotes L C (args i) (v i) := Classical.choose_spec (all i)
        have hv : StrictMono v := by
          intro i j hij
          have hp := hpair i j
          rw [ite_eq_left hij] at hp
          exact (lessExact Q C (hvd i) (hvd j)).mp hp
        exact ⟨_,.app r args v _ hr hvd (applyExact L C r hr v hv)⟩
      · rintro ⟨x,hx⟩
        cases hx with
        | app _ _ v _ hr hchild he=>
          obtain ⟨hv,_⟩:=applySome L C r hr v x he
          refine ⟨⟨hr,fun i=>(sub i).mpr ⟨v i,hchild i⟩⟩,?_⟩
          intro i j
          by_cases hij : i<j
          · rw [ite_eq_left hij]
            exact (lessExact Q C (hchild i) (hchild j)).mpr (hv hij)
          · rw [ite_eq_right hij]

/-- A genuine DecisionOps instance for the actual legal indexed ordinal
term order, relative to the independently nominated finite label table. -/
def decisionOps (C : MinimalCollapse S omegaOneOrder.{u}) : DecisionOps (hostOrder L C) where
  legalCheck := legalCheck Q
  lessCheck := lessCheck Q
  legalExact := legalExact Q C
  lessExact := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    constructor
    · intro h
      exact ⟨x,y,hx,hy,(lessExact Q C hx hy).mp h⟩
    · rintro ⟨x',y',hx',hy',h⟩
      have ex := (interpretation L C).denotesUnique hx' hx
      have ey := (interpretation L C).denotesUnique hy' hy
      exact (lessExact Q C hx hy).mpr (ex ▸ ey ▸ h)

end OrdinalAnalysis.OrdinaryBH.TraceIndexed

#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.lessCheck
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.lessExact
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.legalCheck
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.legalExact
#print axioms OrdinalAnalysis.OrdinaryBH.TraceIndexed.decisionOps
