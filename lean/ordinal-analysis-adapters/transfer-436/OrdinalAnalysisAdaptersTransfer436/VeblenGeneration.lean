import OrdinalAnalysis.Conventional
import OrdinalAnalysis.IndexedOrdinal
import OrdinalAnalysisAdaptersVeblen436.Fundamental

/-!
# The finite Veblen grammar below Γ₀
Search terms · ATR₀ notation benchmark | Veblen normal forms | least closure |
indexed ordinal terms | symbolic comparison

The operators are zero, ordinal addition and binary Veblen. Their fold uses
the published normal-form arithmetic. The separate ground interpretation
acts on arbitrary ordinals. We also give indexed labels for the constructors
of the original raw notation, including a rejection law for unknown labels.
-/

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersVeblen436.Generation
open OrdinalAnalysis VeblenNotation
open _root_.Ordinal
open scoped _root_.Ordinal

abbrev Name := OrdinalExpr gammaNotation

abbrev signature : OperatorSignature where
  sortCount := 1
  symbols := [⟨[],0⟩,⟨[0,0],0⟩,⟨[0,0],0⟩]

abbrev Context := Fin signature.sortCount → Type
abbrev Term (Γ : Context) := OpenOperatorTerm signature Γ 0
abbrev Closed := Term (fun _ => Empty)

def zero {Γ : Context} : Term Γ :=
  .app (⟨0, by decide⟩ : signature.Symbol) (fun i => nomatch i)

def plus {Γ : Context} (a b : Term Γ) : Term Γ :=
  .app (⟨1, by decide⟩ : signature.Symbol) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a
    · exact Fin.cases b (fun k => Fin.elim0 k) j)

def phi {Γ : Context} (a b : Term Γ) : Term Γ :=
  .app (⟨2, by decide⟩ : signature.Symbol) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a
    · exact Fin.cases b (fun k => Fin.elim0 k) j)

def interpretation : OperatorInterpretation signature where
  Value _ := Name
  apply f args := by
    revert args
    refine Fin.cases ?_ (fun i => ?_) f
    · intro _; exact ⟨Raw.zero,trivial⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · intro v; exact gammaAdd (v ⟨0,by decide⟩,v ⟨1,by decide⟩)
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        intro v; exact gammaVeblen (v ⟨0,by decide⟩,v ⟨1,by decide⟩)

noncomputable def value (t : Name) : Ordinal.{0} := Raw.value t.val

def quote : Raw → Closed
  | .zero => zero
  | .add a b t => plus (phi (quote a) (quote b)) (quote t)

theorem quote_value (a : Raw) : value (interpretation.eval (quote a)) = a.value := by
  induction a with
  | zero => rfl
  | add a b t ia ib it =>
    change (gammaAdd (gammaVeblen (interpretation.eval (quote a),interpretation.eval (quote b)),
      interpretation.eval (quote t))).val.value = _
    unfold value at ia ib it
    erw [gammaAdd_value, gammaVeblen_value, ia, ib, it, Raw.value]

theorem value_injective {a b : Name} (h : value a = value b) : a = b :=
  Subtype.ext (Raw.value_injective a.val b.val a.property b.property h)

theorem eval_quote (a : Name) : interpretation.eval (quote a.val) = a :=
  value_injective (quote_value a.val)

def normal (t : Closed) : Closed := quote (interpretation.eval t).val

theorem eval_normal (t : Closed) : interpretation.eval (normal t) = interpretation.eval t :=
  eval_quote _

def termOrder : OrdinalAnalysis.Order Closed where
  legal t := normal t = t
  before s t := gammaDecision.lessCheck (interpretation.eval s).val (interpretation.eval t).val = true

theorem term_lt (a b : Closed) :
    termOrder.before a b ↔ value (interpretation.eval a) < value (interpretation.eval b) :=
  gammaDecision.lessExact _ _ (interpretation.eval a).property (interpretation.eval b).property

def intrinsic : Capability.Notation.IntrinsicOperatorGeneration interpretation
    (0 : Fin signature.sortCount) (fun x => some (value x)) (· < ·) termOrder where
  normalize t := some (normal t)
  domain _ := rfl
  normal a b h := by
    cases h
    change quote (interpretation.eval (normal a)).val = normal a
    rw [eval_normal]
    rfl
  legalExact _ := ⟨congrArg some, Option.some.inj⟩
  valuePreserved a b h := by cases h; rw [eval_normal]
  canonicalEquality a b ha hb := by
    constructor
    · intro h
      exact (show normal a = a from ha).symm.trans
        ((congrArg (fun t : Name => quote t.val) (value_injective (Option.some.inj h))).trans hb)
    · intro h; rw [h]
  compare a b x y _ _ hx hy := by
    cases hx; cases hy
    exact term_lt a b

def canonicalIso : Capability.Notation.OrderIsomorphism termOrder gammaNotation.order where
  forward := {
    embed t := interpretation.eval t.val
    injective a b h := Subtype.ext ((show normal a.val = a.val from a.property).symm.trans
      ((congrArg (fun t : Name => quote t.val) h).trans b.property))
    exact a b := (term_lt a.val b.val).symm }
  inverse a := ⟨quote a.val, by
    change quote (interpretation.eval (quote a.val)).val = quote a.val
    rw [eval_quote a]⟩
  leftInverse a := Subtype.ext a.property
  rightInverse a := eval_quote a

/-- φₓ(y) < φₓ(y+1), for every pair of normal names. -/
theorem symbolic :
    Capability.Notation.SymbolicComparison interpretation
      (Γ := fun _ => Bool) (fun _ => True) (fun x y : Name => value x < value y)
      (phi (.var false) (.var true)) (phi (.var false) (plus (.var true) (phi zero zero))) where
  valid ρ _ := by
    let a : Name := ρ 0 false
    let b : Name := ρ 0 true
    let z : Name := ⟨Raw.zero,trivial⟩
    change value (gammaVeblen (a,b)) < value (gammaVeblen (a,gammaAdd (b,gammaVeblen (z,z))))
    unfold value
    rw [gammaVeblen_value,gammaVeblen_value,gammaAdd_value,gammaVeblen_value]
    exact (veblen_right_strictMono _) (lt_add_of_pos_right _ veblen_pos)

noncomputable section

abbrev basis : FirstOrderOrdinalBasis signature Ordinal.{0} where
  sort _ := .ordinal
  primitive f args := by
    revert args
    refine Fin.cases ?_ (fun i => ?_) f
    · intro _; exact some 0
    · refine Fin.cases ?_ (fun j => ?_) i
      · intro v; exact do
          let a ← v ⟨0,by decide⟩
          let b ← v ⟨1,by decide⟩
          pure (a+b)
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        intro v; exact do
          let a ← v ⟨0,by decide⟩
          let b ← v ⟨1,by decide⟩
          pure (veblen a b)

def semantics : Capability.Notation.FirstOrderOrdinalSemantics interpretation basis where
  readout _ t := some (value t)
  commutes f args := by
    revert args
    refine Fin.cases ?_ (fun i => ?_) f
    · intro _; rfl
    · refine Fin.cases ?_ (fun j => ?_) i
      · intro v; exact congrArg some (gammaAdd_value (v ⟨0,by decide⟩) (v ⟨1,by decide⟩))
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        intro v; exact congrArg some (gammaVeblen_value (v ⟨0,by decide⟩) (v ⟨1,by decide⟩))

abbrev cut (_ : Fin signature.sortCount) (b a : Ordinal.{0}) : Prop := a < b

private theorem closedBinary (op : Ordinal.{0} → Ordinal.{0} → Ordinal.{0})
    (preserve : ∀ {a b : Ordinal.{0}}, a < Γ₀ → b < Γ₀ → op a b < Γ₀)
    (v : Fin 2 → Option Ordinal.{0}) (x : Ordinal.{0})
    (h : ∀ i a, v i = some a → a < Γ₀)
    (e : (do let a ← v 0; let b ← v 1; pure (op a b)) = some x) : x < Γ₀ := by
  obtain ⟨a,ha,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b,hb,e⟩ := Option.bind_eq_some_iff.mp e
  have hx : op a b = x := Option.some.inj e
  exact hx ▸ preserve (h _ _ ha) (h _ _ hb)

theorem leastClosure : Capability.Calibration.FirstOrderLeastClosure basis cut (· ≤ ·) Γ₀ where
  closed := by
    intro f
    refine Fin.cases ?_ (fun i => ?_) f
    · intro v a _ h
      change some (0 : Ordinal.{0}) = some a at h
      rw [←Option.some.inj h]
      exact Raw.value_lt_gamma .zero
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact closedBinary (· + ·) (fun ha hb => gammaPrincipal ha hb)
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        exact closedBinary veblen (fun ha hb => gammaClosed ha hb)
  least b h := by
    by_contra! hb
    obtain ⟨a,_,ha⟩ := Raw.complete b hb
    have e : basis.interpretation.eval (quote a) = some b :=
      (semantics.eval_exact (quote a)).symm.trans (congrArg some ((quote_value a).trans ha))
    exact (lt_irrefl b) (FirstOrderOrdinalBasis.closedEval h (quote a) b e)

/-! In the indexed presentation, the two admitted labels are exactly
the constructors of Raw. Their structural values need no normalization.
Different raw expressions can have the same value. -/
abbrev alphabet : IndexedOrdinalSignature where
  arity
    | 0 => 0
    | _+1 => 3
  admitted i := i ≤ 1

abbrev Tree := IndexedOrdinalTerm alphabet

def indexed : IndexedOrdinalInterpretation alphabet Ordinal.{0} where
  apply
    | 0, _ => some 0
    | 1, v => some (veblen (v 0) (v 1) + v 2)
    | _+2, _ => none

def labelsValid : Tree → Prop
  | .var v => nomatch v
  | .app i args => i ≤ 1 ∧ ∀ j, labelsValid (args j)

def parse : Tree → Raw
  | .var v => nomatch v
  | .app 0 _ => .zero
  | .app (_+1) v => .add (parse (v 0)) (parse (v 1)) (parse (v 2))

/-- Each raw constructor is represented with its own arity. -/
def label : Raw → Tree
  | .zero => .app 0 (fun i => Fin.elim0 i)
  | .add a b t => .app 1 (fun i =>
      Fin.cases (label a) (Fin.cases (label b) (Fin.cases (label t) Fin.elim0)) i)

theorem label_exact (a : Raw) : labelsValid (label a) ∧ parse (label a) = a := by
  induction a with
  | zero => exact ⟨⟨by decide,fun i => Fin.elim0 i⟩,rfl⟩
  | add a b t ia ib it =>
    constructor
    · refine ⟨by decide,?_⟩
      intro i
      refine Fin.cases ia.1 (fun j => ?_) i
      refine Fin.cases ib.1 (fun k => ?_) j
      exact Fin.cases it.1 (fun l => Fin.elim0 l) k
    · change Raw.add (parse (label a)) (parse (label b)) (parse (label t)) = _
      rw [ia.2,ib.2,it.2]

theorem denotation (t : Tree) (h : labelsValid t) :
    indexed.Denotes (fun x : Empty => nomatch x) t (parse t).value := by
  induction t with
  | var x => exact nomatch x
  | app i v ih =>
    have hv : i ≤ 1 ∧ ∀ j, labelsValid (v j) := h
    refine .app i v (fun j => (parse (v j)).value) _ hv.1 (fun j => ih j (hv.2 j)) ?_
    have hi := hv.1
    match i with
    | 0 => rfl
    | 1 => rfl
    | n+2 => omega

theorem labels_of_denotation {t : Tree} {a : Ordinal.{0}}
    (h : indexed.Denotes (fun x : Empty => nomatch x) t a) : labelsValid t := by
  induction h with
  | var x => exact nomatch x
  | app _ _ _ _ legal _ _ ih => exact ⟨legal,ih⟩

def indexedOrder : OrdinalAnalysis.Order Tree where
  legal := labelsValid
  before a b := termOrder.before (quote (parse a)) (quote (parse b))

theorem indexedGeneration : Capability.Notation.IndexedOrdinalGeneration
    indexed indexedOrder (fun a => (parse a.val).value) where
  domain t := ⟨fun h => ⟨_,denotation t h⟩,fun ⟨_,h⟩ => labels_of_denotation h⟩
  valueExact t := denotation _ t.property

theorem indexed_range (x : Ordinal.{0}) :
    (∃ t : indexedOrder.Carrier, (parse t.val).value = x) ↔ x < Γ₀ := by
  constructor
  · rintro ⟨t,rfl⟩
    exact Raw.value_lt_gamma _
  · intro h
    obtain ⟨a,_,e⟩ := Raw.complete x h
    refine ⟨⟨label a,(label_exact a).1⟩,?_⟩
    exact (congrArg Raw.value (label_exact a).2).trans e

theorem indexed_compare (a b : Tree) :
    indexedOrder.before a b ↔ (parse a).value < (parse b).value := by
  exact (term_lt _ _).trans (by rw [quote_value,quote_value])

end
end OrdinalAnalysisAdaptersVeblen436.Generation
