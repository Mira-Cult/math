namespace LaverTools.FiniteLD.Doubling

/-- The precise syntax of factors, with P,Q,I literals and the two binary
    operations. Tree size is defined in the subsequent extraction proof. -/
inductive FactorExpr where
  | P | Q | I
  | app : FactorExpr → FactorExpr → FactorExpr
  | comp : FactorExpr → FactorExpr → FactorExpr

abbrev PureFactor := C1ColoredComparison.ColoredTree Bool

/-- A minimal LL model sufficient to normalize mixed expressions into
    lists of pure LD terms. No freeness assumption is put into this model. -/
structure FactorModel (α : Type) where
  app : α→α→α
  comp : α→α→α
  one : α
  gen : Bool→α
  comp_assoc : ∀ a b c, comp (comp a b) c=comp a (comp b c)
  comp_one : ∀ a, comp a one=a
  one_comp : ∀ a, comp one a=a
  one_app : ∀ a, app one a=a
  app_one : ∀ a, app a one=one
  comp_app : ∀ a b c, app (comp a b) c=app a (app b c)
  app_comp : ∀ a b c, app a (comp b c)=comp (app a b) (app a c)

def FactorModel.eval {α : Type} (M : FactorModel α) : FactorExpr→α
  | .P => M.gen false
  | .Q => M.gen true
  | .I => M.one
  | .app a b => M.app (M.eval a) (M.eval b)
  | .comp a b => M.comp (M.eval a) (M.eval b)

def FactorModel.listEval {α : Type} (M : FactorModel α) : List PureFactor→α
  | [] => M.one
  | t::ts => M.comp (t.eval M.app M.gen) (M.listEval ts)

def pureSpine : List PureFactor→PureFactor→PureFactor
  | [],x => x
  | t::ts,x => .node t (pureSpine ts x)

def normalizeFactor : FactorExpr→List PureFactor
  | .P => [.leaf false]
  | .Q => [.leaf true]
  | .I => []
  | .app a b => (normalizeFactor b).map (pureSpine (normalizeFactor a))
  | .comp a b => normalizeFactor a ++ normalizeFactor b

theorem FactorModel.eval_append {α : Type} (M : FactorModel α) (xs ys : List PureFactor) :
    M.listEval (xs++ys)=M.comp (M.listEval xs) (M.listEval ys) := by
  induction xs with
  | nil => exact (M.one_comp _).symm
  | cons x xs ih =>
    change M.comp (x.eval M.app M.gen) (M.listEval (xs++ys)) =
      M.comp (M.comp (x.eval M.app M.gen) (M.listEval xs)) (M.listEval ys)
    rw [ih,M.comp_assoc]

theorem FactorModel.eval_spine {α : Type} (M : FactorModel α) (xs : List PureFactor) (x : PureFactor) :
    (pureSpine xs x).eval M.app M.gen=M.app (M.listEval xs) (x.eval M.app M.gen) := by
  induction xs with
  | nil => exact (M.one_app _).symm
  | cons t ts ih =>
    change M.app (t.eval M.app M.gen) ((pureSpine ts x).eval M.app M.gen)=
      M.app (M.comp (t.eval M.app M.gen) (M.listEval ts)) (x.eval M.app M.gen)
    rw [ih,M.comp_app]

theorem FactorModel.eval_map_spine {α : Type} (M : FactorModel α) (xs ys : List PureFactor) :
    M.listEval (ys.map (pureSpine xs))=M.app (M.listEval xs) (M.listEval ys) := by
  induction ys with
  | nil => exact (M.app_one _).symm
  | cons y ys ih =>
    change M.comp ((pureSpine xs y).eval M.app M.gen) (M.listEval (ys.map (pureSpine xs))) =
      M.app (M.listEval xs) (M.comp (y.eval M.app M.gen) (M.listEval ys))
    rw [M.eval_spine,ih,M.app_comp]

theorem FactorModel.normalize_sound {α : Type} (M : FactorModel α) (e : FactorExpr) :
    M.listEval (normalizeFactor e)=M.eval e := by
  induction e with
  | P => exact M.comp_one _
  | Q => exact M.comp_one _
  | I => rfl
  | app a b ia ib =>
    change M.listEval ((normalizeFactor b).map (pureSpine (normalizeFactor a))) =
      M.app (M.eval a) (M.eval b)
    rw [M.eval_map_spine,ia,ib]
  | comp a b ia ib =>
    change M.listEval (normalizeFactor a ++ normalizeFactor b)=M.comp (M.eval a) (M.eval b)
    rw [M.eval_append,ia,ib]

theorem GoodRow.app_one (a : GoodRow) : a.app GoodRow.one=GoodRow.one :=
  Subtype.ext (CoherentRows.ext' (fun e => rank_right_top (canonical_laws e) (a.val.a e)))

def actualFactorModel (h : LT) : FactorModel GoodRow where
  app := GoodRow.app
  comp := GoodRow.comp
  one := GoodRow.one
  gen := factorG h
  comp_assoc := GoodRow.comp_assoc
  comp_one := GoodRow.comp_one
  one_comp := GoodRow.one_comp
  one_app := canonicalGoodAlgebra.one_app
  app_one := GoodRow.app_one
  comp_app := canonicalGoodAlgebra.comp_app
  app_comp := GoodRow.app_comp

/-- Three-valued formal LL color algebra. Distinct R/B have identical
    projection to nonzero residue 2 at width four. -/
inductive FactorColor where
  | I | R | B
  deriving DecidableEq

def FactorColor.app : FactorColor→FactorColor→FactorColor
  | .I,b => b
  | .R,_ => .I
  | .B,_ => .I

def FactorColor.comp : FactorColor→FactorColor→FactorColor
  | .I,b => b
  | .R,_ => .R
  | .B,_ => .B

def FactorColor.gen : Bool→FactorColor
  | false => .R
  | true => .B

def colorModel : FactorModel FactorColor where
  app := FactorColor.app
  comp := FactorColor.comp
  one := .I
  gen := FactorColor.gen
  comp_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  comp_one := by intro a; cases a <;> rfl
  one_comp := by intro a; cases a <;> rfl
  one_app := by intro a; cases a <;> rfl
  app_one := by intro a; cases a <;> rfl
  comp_app := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  app_comp := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem color_ld (a b c : FactorColor) :
    a.app (b.app c)=(a.app b).app (a.app c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem color_braid (a b : FactorColor) : a.comp b=(a.app b).comp a := by
  cases a <;> cases b <;> rfl

/-- Right-spine color: the final leaf is not counted as a factor.
    This is invariant under every positive colored LD expansion. -/
def spineColor : PureFactor→FactorColor
  | .leaf _ => .I
  | .node a b => (a.eval FactorColor.app FactorColor.gen).comp (spineColor b)

theorem spineColor_step {a b : PureFactor} (h : C1ColoredComparison.ColoredTree.FStep a b) :
    spineColor a=spineColor b := by
  induction h with
  | root a b c =>
    change (a.eval FactorColor.app FactorColor.gen).comp
      ((b.eval FactorColor.app FactorColor.gen).comp (spineColor c)) =
      ((a.eval FactorColor.app FactorColor.gen).app (b.eval FactorColor.app FactorColor.gen)).comp
        ((a.eval FactorColor.app FactorColor.gen).comp (spineColor c))
    cases (a.eval FactorColor.app FactorColor.gen) <;> cases (b.eval FactorColor.app FactorColor.gen) <;> cases spineColor c <;> rfl
  | left c h ih =>
    change ((C1ColoredComparison.ColoredTree.node _ c : PureFactor) |> spineColor)=_
    simp only [spineColor,C1ColoredComparison.ColoredTree.eval_step FactorColor.app color_ld FactorColor.gen h]
  | right c h ih =>
    simp only [spineColor,ih]

theorem spineColor_fwd {a b : PureFactor} (h : C1ColoredComparison.ColoredTree.Fwd a b) :
    spineColor a=spineColor b := by
  induction h with
  | refl => rfl
  | cons h _ ih => exact (spineColor_step h).trans ih

theorem spineColor_pureSpine (xs : List PureFactor) (b : Bool) :
    spineColor (pureSpine xs (.leaf b))=colorModel.listEval xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.eval FactorColor.app FactorColor.gen).comp (spineColor (pureSpine xs (.leaf b)))=_
    rw [ih]
    rfl

def colorRankTwo : FactorColor→Rank (canonicalRank 2)
  | .I => ⟨3,by decide⟩
  | .R => ⟨1,by decide⟩
  | .B => ⟨1,by decide⟩

theorem colorRankTwo_app (a b : FactorColor) :
    colorRankTwo (a.app b)=canonical 2 (colorRankTwo a) (colorRankTwo b) := by
  cases a <;> cases b <;> rfl

theorem colorRankTwo_comp (a b : FactorColor) :
    colorRankTwo (a.comp b)=rankComp (canonical 2) (colorRankTwo a) (colorRankTwo b) := by
  cases a <;> cases b <;> rfl

/-- Color and actual quotient at width four agree. This identifies 'high'
    without a separate minimum-critical-rank theorem for compositions. -/
theorem factor_eval_rank_two (h : LT) (e : FactorExpr) :
    ((actualFactorModel h).eval e).val.a 2=colorRankTwo (colorModel.eval e) := by
  induction e with
  | P => exact factorP_rank_two h
  | Q => exact factorQ_rank_two h
  | I => rfl
  | app a b ia ib =>
    change canonical 2 (((actualFactorModel h).eval a).val.a 2)
      (((actualFactorModel h).eval b).val.a 2)=colorRankTwo ((colorModel.eval a).app (colorModel.eval b))
    rw [ia,ib,colorRankTwo_app]
  | comp a b ia ib =>
    change rankComp (canonical 2) (((actualFactorModel h).eval a).val.a 2)
      (((actualFactorModel h).eval b).val.a 2)=colorRankTwo ((colorModel.eval a).comp (colorModel.eval b))
    rw [ia,ib,colorRankTwo_comp]

theorem factor_eval_high_iff (h : LT) (e : FactorExpr) :
    ((actualFactorModel h).eval e).val.value 2=0 ↔ colorModel.eval e=FactorColor.I := by
  rw [CoherentRows.value_zero,factor_eval_rank_two]
  cases colorModel.eval e <;> decide

/-- Equal actual LL expressions must have equal formal colors. This uses
    mixed normalization, actual LD freeness, and the right-spine invariant
    rather than an unproved assertion of full LL freeness. -/
theorem factor_equal_colors (h : LT) {e f : FactorExpr}
    (he : (actualFactorModel h).eval e=(actualFactorModel h).eval f) :
    colorModel.eval e=colorModel.eval f := by
  let M := actualFactorModel h
  let u := pureSpine (normalizeFactor e) (.leaf false)
  let v := pureSpine (normalizeFactor f) (.leaf false)
  have hv : u.eval GoodRow.app (factorG h)=v.eval GoodRow.app (factorG h) := by
    change u.eval M.app M.gen=v.eval M.app M.gen
    dsimp [u,v]
    rw [M.eval_spine,M.eval_spine,M.normalize_sound,M.normalize_sound]
    change M.app (M.eval e) _ = M.app (M.eval f) _
    rw [show M.eval e=M.eval f from he]
  obtain ⟨w,hu,hw⟩ := (factorG_free h u v).mp hv
  have hc := (spineColor_fwd hu).trans (spineColor_fwd hw).symm
  dsimp [u,v] at hc
  rw [spineColor_pureSpine,spineColor_pureSpine,colorModel.normalize_sound,colorModel.normalize_sound] at hc
  exact hc

/-- No fixed coherent LL pair of high factors aligns canonical P and Q. -/
theorem canonical_alignment_impossible (h : LT) (e f : FactorExpr)
    (he : ((actualFactorModel h).eval e).val.value 2=0)
    (hf : ((actualFactorModel h).eval f).val.value 2=0) :
    (actualFactorModel h).eval (.comp e .P)≠(actualFactorModel h).eval (.comp f .Q) := by
  intro heq
  have hc := factor_equal_colors h heq
  have hce := (factor_eval_high_iff h e).mp he
  have hcf := (factor_eval_high_iff h f).mp hf
  change (colorModel.eval e).comp FactorColor.R=(colorModel.eval f).comp FactorColor.B at hc
  rw [hce,hcf] at hc
  cases hc

#print axioms factor_equal_colors
#print axioms canonical_alignment_impossible
end LaverTools.FiniteLD.Doubling
