import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalPolynomialLower
set_option autoImplicit false
set_option maxHeartbeats 400000
universe u v
namespace OrdinalAnalysis.ClassicalPolynomial
open Ordinal Order Set
open scoped Ordinal
noncomputable def omegaPower : Ordinal.{u} := ω^ω
theorem omegaPower_one_lt : (1:Ordinal.{u})<omegaPower := by
  unfold omegaPower
  exact (one_lt_omega0).trans_le (left_le_opow _ omega0_pos)
theorem omegaPower_omega_lt : (ω:Ordinal.{u})<omegaPower := by
  unfold omegaPower
  calc
    ω=ω^(1:Ordinal.{u}):=by simp
    _<ω^ω:=(opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0

theorem omegaPower_addPrincipal : IsPrincipal (fun a b : Ordinal.{u}=>a+b) omegaPower :=
  isPrincipal_add_omega0_opow _
theorem omegaPower_mulPrincipal : IsPrincipal (fun a b : Ordinal.{u}=>a*b) omegaPower := by
  unfold omegaPower
  simpa [opow_one] using (isPrincipal_mul_omega0_opow_opow (1:Ordinal.{u}))

noncomputable def a1Value : RawLabel (Set.Iio (omegaPower : Ordinal.{u}))→Ordinal.{u}
  | .z=>0
  | .unaryU x=>x.val+1
  | .unaryV x=>ω*(x.val+1)
  | _=>0
theorem a1Value_lt (l : Label 1 (Set.Iio (omegaPower : Ordinal.{u}))) : a1Value l.val<omegaPower := by
  rcases l with ⟨l,hl⟩
  cases l with
  | z=>exact zero_lt_one.trans omegaPower_one_lt
  | unaryU x=>exact omegaPower_addPrincipal x.property omegaPower_one_lt
  | unaryV x=>exact omegaPower_mulPrincipal omegaPower_omega_lt (omegaPower_addPrincipal x.property omegaPower_one_lt)
  | mω | pair | mε | vpair=>simp [RawLabel.stage] at hl

noncomputable def a1Theta (l : Label 1 (Set.Iio (omegaPower : Ordinal.{u}))) : Set.Iio omegaPower :=
  ⟨a1Value l.val,a1Value_lt l⟩
theorem a1_support (l : Label 1 (Set.Iio (omegaPower : Ordinal.{u}))) (x : Set.Iio omegaPower)
    (h : x∈l.val.support) : x.val<(a1Theta l).val := by
  rcases l with ⟨l,hl⟩
  cases l <;> simp [RawLabel.support] at h
  case unaryU y=>subst y;exact lt_add_one _
  case unaryV y=>
    subst y
    exact (lt_add_one x.val).trans_le (by
      conv_lhs => rw [←one_mul (x.val+1)]
      exact mul_le_mul' one_lt_omega0.le le_rfl)
  all_goals simp [RawLabel.stage] at hl
theorem unaryVLimit (a : Ordinal.{u}) : IsSuccLimit (ω*(a+1)) :=
  isSuccLimit_mul_left isSuccLimit_omega0 (zero_lt_one.trans_le (le_add_self))

theorem a1_comparison (l m : Label 1 (Set.Iio (omegaPower : Ordinal.{u})))
    (h : RawLabel.before (fun x y : Set.Iio omegaPower=>x.val<y.val) l.val m.val)
    (hs : ∀ x∈l.val.support,x.val<(a1Theta m).val) : (a1Theta l).val<(a1Theta m).val := by
  rcases l with ⟨l,hl⟩
  rcases m with ⟨m,hm⟩
  cases l <;> cases m <;>
    simp [RawLabel.stage,RawLabel.before,RawLabel.tag,RawLabel.support,a1Theta,a1Value] at hl hm h hs ⊢
  · exact h
  · simpa only [succ_eq_add_one] using (unaryVLimit _).succ_lt hs
  · exact h

noncomputable def a1Collapse : Collapse 1 (omegaPower : Ordinal.{u}) where
  theta:=a1Theta
  support_lt:=a1_support
  comparison:=a1_comparison

def HasCollapse (n : Nat) (o : Ordinal.{u}) : Prop:=Nonempty (Collapse n o)
theorem a1Least : HasCollapse 1 (omegaPower : Ordinal.{u}) ∧
    ∀ o : Ordinal.{u},HasCollapse 1 o → omegaPower≤o :=
  ⟨⟨a1Collapse⟩,fun _ ⟨C⟩=>C.omegaPowerLower (by decide)⟩

theorem fixedOmega_lt {o : Ordinal.{u}} (h : ω^o=o) : ω<o :=
  (omega0_lt_and_isPrincipal_opow_iff.mpr h).1
theorem fixedAddPrincipal {o : Ordinal.{u}} (h : ω^o=o) : IsPrincipal (fun a b : Ordinal.{u}=>a+b) o := by
  simpa only [h] using (isPrincipal_add_omega0_opow o)
theorem fixedMulPrincipal {o : Ordinal.{u}} (h : ω^o=o) : IsPrincipal (fun a b : Ordinal.{u}=>a*b) o := by
  simpa only [h] using (isPrincipal_mul_omega0_opow_opow o)
theorem fixedLimit {o : Ordinal.{u}} (h : ω^o=o) : IsSuccLimit o :=
  isSuccLimit_of_isPrincipal_add (one_lt_omega0.trans (fixedOmega_lt h)) (fixedAddPrincipal h)
theorem fixedPowBelow {o a : Ordinal.{u}} (h : ω^o=o) (ha : a<o) : ω^a<o := by
  rw [←h]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr ha
theorem omegaPowerBelowFixed {o : Ordinal.{u}} (h : ω^o=o) : omegaPower<o :=
  fixedPowBelow h (fixedOmega_lt h)

noncomputable def scale (a : Ordinal.{u}) : Ordinal.{u}:=ω^(ω^(ω+a+1))
theorem scaleMono : StrictMono (scale : Ordinal.{u}→Ordinal.{u}) := by
  intro a b h
  unfold scale
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  rw [←succ_eq_add_one,←succ_eq_add_one]
  exact succ_lt_succ ((add_lt_add_iff_left ω).mpr h)
theorem scalePos (a : Ordinal.{u}) : 0<scale a:=opow_pos _ omega0_pos
theorem scaleGt (a : Ordinal.{u}) : a<scale a :=
  (lt_add_one (ω+a)).trans_le (le_trans (right_le_opow _ one_lt_omega0) (right_le_opow _ one_lt_omega0)) |>
    (fun q=>(le_add_self : a≤ω+a).trans_lt q)
theorem scaleOmegaPower (a : Ordinal.{u}) : omegaPower<scale a := by
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  calc
    ω=ω^(1:Ordinal.{u}):=by simp
    _<ω^(ω+a+1):= (opow_lt_opow_iff_right one_lt_omega0).mpr
      (one_lt_omega0.trans (le_self_add.trans_lt (lt_add_one _)))
theorem scaleMulFixed {a b : Ordinal.{u}} (h : a<b) : scale a*scale b=scale b :=
  (isPrincipal_mul_iff_mul_left_eq.mp (isPrincipal_mul_omega0_opow_opow _)) _ (scalePos _) (scaleMono h)
theorem omegaScaleFixed (a : Ordinal.{u}) : ω*scale a=scale a :=
  (isPrincipal_mul_iff_mul_left_eq.mp (isPrincipal_mul_omega0_opow_opow _)) _ omega0_pos
    (omegaPower_omega_lt.trans (scaleOmegaPower a))
theorem scaleBelowFixed {o a : Ordinal.{u}} (h : ω^o=o) (ha : a<o) : scale a<o := by
  apply fixedPowBelow h
  apply fixedPowBelow h
  exact fixedAddPrincipal h (fixedAddPrincipal h (fixedOmega_lt h) ha) (one_lt_omega0.trans (fixedOmega_lt h))

noncomputable def pairValue (a b : Ordinal.{u}) : Ordinal.{u} := scale a*(b+1)
theorem pairValue_ge_scale (a b : Ordinal.{u}) : scale a≤pairValue a b := by
  unfold pairValue
  conv_lhs => rw [←mul_one (scale a)]
  exact mul_le_mul' le_rfl le_add_self
theorem pairValue_left_gt (a b : Ordinal.{u}) : a<pairValue a b := (scaleGt a).trans_le (pairValue_ge_scale a b)
theorem pairValue_right_gt (a b : Ordinal.{u}) : b<pairValue a b := by
  apply (lt_add_one b).trans_le
  unfold pairValue
  have ha : (1:Ordinal.{u})≤scale a:=one_le_iff_ne_zero.mpr (scalePos a).ne'
  conv_lhs => rw [←one_mul (b+1)]
  exact mul_le_mul' ha le_rfl
theorem pairValueBelowFixed {o a b : Ordinal.{u}} (h : ω^o=o) (ha : a<o) (hb : b<o) :
    pairValue a b<o :=
  fixedMulPrincipal h (scaleBelowFixed h ha) (fixedAddPrincipal h hb (one_lt_omega0.trans (fixedOmega_lt h)))
theorem pairValueOmegaPower (a b : Ordinal.{u}) : omegaPower<pairValue a b :=
  (scaleOmegaPower a).trans_le (pairValue_ge_scale a b)
theorem pairValueLimit (a b : Ordinal.{u}) : IsSuccLimit (pairValue a b) := by
  unfold pairValue scale
  exact isSuccLimit_mul_left (isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne')
    (zero_lt_one.trans_le le_add_self)
theorem pairValueOmegaFixed (a b : Ordinal.{u}) : ω*pairValue a b=pairValue a b := by
  rw [pairValue,←mul_assoc,omegaScaleFixed]
theorem pairValueRow {a b d : Ordinal.{u}} (h : b<d) : pairValue a b<pairValue a d := by
  unfold pairValue
  apply mul_lt_mul_of_pos_left _ (scalePos a)
  rw [←succ_eq_add_one,←succ_eq_add_one]
  exact succ_lt_succ h
theorem pairValuePrevRow {a b c d : Ordinal.{u}} (hac : a<c) (hb : b<pairValue c d) :
    pairValue a b<pairValue c d := by
  calc
    pairValue a b < scale a*pairValue c d := by
      unfold pairValue at ⊢
      apply mul_lt_mul_of_pos_left _ (scalePos a)
      change b+1<pairValue c d
      simpa only [succ_eq_add_one] using (pairValueLimit c d).succ_lt hb
    _=pairValue c d:=by rw [pairValue,←mul_assoc,scaleMulFixed hac]

noncomputable def polyValue {o : Ordinal.{u}} : RawLabel (Set.Iio o)→Ordinal.{u}
  | .z=>0
  | .unaryU x=>x.val+1
  | .unaryV x=>ω*(x.val+1)
  | .mω=>omegaPower
  | .pair a b=>pairValue a.val b.val
  | .mε=>ε₀
  | .vpair a b=>veblen (1+a.val) (b.val+1)

theorem polyValuesBelowFixed {o q : Ordinal.{u}} (h : ω^q=q)
    (l : RawLabel (Set.Iio o)) (hl : l.stage≤2)
    (hs : ∀ x∈l.support,x.val<q) : polyValue l<q := by
  cases l with
  | z=>exact zero_lt_one.trans (one_lt_omega0.trans (fixedOmega_lt h))
  | unaryU x=>exact fixedAddPrincipal h (hs x (by simp [RawLabel.support])) (one_lt_omega0.trans (fixedOmega_lt h))
  | unaryV x=>exact fixedMulPrincipal h (fixedOmega_lt h) (fixedAddPrincipal h (hs x (by simp [RawLabel.support])) (one_lt_omega0.trans (fixedOmega_lt h)))
  | mω=>exact omegaPowerBelowFixed h
  | pair a b=>exact pairValueBelowFixed h (hs a (by simp [RawLabel.support])) (hs b (by simp [RawLabel.support]))
  | mε | vpair=>simp [RawLabel.stage] at hl

theorem poly2Support {o : Ordinal.{u}} (l : RawLabel (Set.Iio o)) (hl : l.stage≤2)
    (x : Set.Iio o) (h : x∈l.support) : x.val<polyValue l := by
  cases l <;> simp [RawLabel.support,polyValue] at h ⊢
  case unaryU y=>subst y;exact le_rfl
  case unaryV y =>
    subst y
    exact (lt_add_one x.val).trans_le (by
      conv_lhs => rw [←one_mul (x.val+1)]
      exact mul_le_mul' one_lt_omega0.le le_rfl)
  case pair a b =>
    rcases h with h|h <;> subst x
    · exact pairValue_left_gt _ _
    · exact pairValue_right_gt _ _
  case vpair a b=>simp [RawLabel.stage] at hl

/-- All comparisons within the first two polynomial blocks hold in
any ambient order, independent of closure at its boundary. -/
theorem poly2Comparison {o : Ordinal.{u}} (l m : RawLabel (Set.Iio o))
    (hl : l.stage≤2) (hm : m.stage≤2)
    (h : l.before (fun x y : Set.Iio o=>x.val<y.val) m)
    (hs : ∀ x∈l.support,x.val<polyValue m) : polyValue l<polyValue m := by
  cases l <;> cases m <;>
    simp [RawLabel.stage,RawLabel.before,RawLabel.tag,RawLabel.support,polyValue] at hl hm h hs ⊢
  · exact zero_lt_one.trans omegaPower_one_lt
  · exact (zero_lt_one.trans omegaPower_one_lt).trans (pairValueOmegaPower _ _)
  · exact h
  · simpa only [succ_eq_add_one] using (unaryVLimit _).succ_lt hs
  · exact omegaPower_addPrincipal hs omegaPower_one_lt
  · simpa only [succ_eq_add_one] using (pairValueLimit _ _).succ_lt hs
  · exact h
  · exact omegaPower_mulPrincipal omegaPower_omega_lt (omegaPower_addPrincipal hs omegaPower_one_lt)
  · calc
      ω*(_+1)<ω*pairValue _ _:=mul_lt_mul_of_pos_left (by simpa only [succ_eq_add_one] using (pairValueLimit _ _).succ_lt hs) omega0_pos
      _=pairValue _ _:=pairValueOmegaFixed _ _
  · exact pairValueOmegaPower _ _
  · rcases h with h|⟨h,h'⟩
    · exact pairValuePrevRow h hs.2
    · cases h
      exact pairValueRow h'

noncomputable def a2Theta (l : Label 2 (Set.Iio (ε₀:Ordinal.{u}))) : Set.Iio ε₀ :=
  ⟨polyValue l.val,polyValuesBelowFixed (omega0_opow_epsilon 0) l.val l.property (fun x _=>x.property)⟩
noncomputable def a2Collapse : Collapse 2 (ε₀:Ordinal.{u}) where
  theta:=a2Theta
  support_lt l x h:=poly2Support l.val l.property x h
  comparison l m h hs:=poly2Comparison l.val m.val l.property m.property h hs
theorem a2Least : HasCollapse 2 (ε₀:Ordinal.{u}) ∧
    ∀ o : Ordinal.{u},HasCollapse 2 o → ε₀≤o :=
  ⟨⟨a2Collapse⟩,fun _ ⟨C⟩=>C.epsilonLower (by decide)⟩

theorem gammaFixed : (ω:Ordinal.{u})^Γ₀=Γ₀ := by
  have h : (0:Ordinal.{u})<Γ₀:=(zero_lt_one.trans (one_lt_omega0.trans (fixedOmega_lt (omega0_opow_epsilon 0)))).trans (epsilon_zero_lt_gamma 0)
  have e:=veblen_veblen_of_lt h 0
  rw [veblen_gamma_zero,veblen_zero_apply] at e
  exact e

theorem gammaVeblenBelow {a b : Ordinal.{u}} (ha : a<Γ₀) (hb : b<Γ₀) : veblen a b<Γ₀ := by
  have e:=veblen_veblen_of_lt ha 0
  rw [veblen_gamma_zero] at e
  exact ((veblen_right_strictMono a) hb).trans_eq e

noncomputable def vpairValue (a b : Ordinal.{u}) : Ordinal.{u}:=veblen (1+a) (b+1)
theorem vpairFixed (a b : Ordinal.{u}) : ω^vpairValue a b=vpairValue a b := by
  unfold vpairValue
  have h : (0:Ordinal.{u})<1+a:=zero_lt_one.trans_le le_self_add
  simpa only [veblen_zero_apply] using (veblen_veblen_of_lt h (b+1))
theorem vpairLimit (a b : Ordinal.{u}) : IsSuccLimit (vpairValue a b) :=
  fixedLimit (vpairFixed a b)
theorem vpairGammaBelow {a b : Ordinal.{u}} (ha : a<Γ₀) (hb : b<Γ₀) :
    vpairValue a b<Γ₀ := by
  apply gammaVeblenBelow
  · exact fixedAddPrincipal gammaFixed (one_lt_omega0.trans (fixedOmega_lt gammaFixed)) ha
  · exact fixedAddPrincipal gammaFixed hb (one_lt_omega0.trans (fixedOmega_lt gammaFixed))
theorem vpairLeft {a b : Ordinal.{u}} (ha : a<Γ₀) : a<vpairValue a b := by
  have h : a<veblen a 0 := by
    by_contra! h
    exact ha.not_ge (gamma_zero_le_of_veblen_le h)
  unfold vpairValue
  exact h.trans_le ((veblen_left_monotone 0 le_add_self).trans ((veblen_right_strictMono _).monotone zero_le))
theorem vpairRight (a b : Ordinal.{u}) : b<vpairValue a b :=
  (lt_add_one b).trans_le ((isNormal_veblen _).strictMono.le_apply)
theorem epsilonBelowVpair (a b : Ordinal.{u}) : ε₀<vpairValue a b := by
  have hp : (1+a:Ordinal.{u})≠0:=(zero_lt_one.trans_le le_self_add).ne'
  exact (epsilon_le_veblen_of_ne_zero (b:=0) hp).trans_lt
    ((veblen_right_strictMono _) (zero_lt_one.trans_le le_add_self))
theorem vpairRow {a b d : Ordinal.{u}} (h : b<d) : vpairValue a b<vpairValue a d := by
  unfold vpairValue
  apply veblen_right_strictMono
  rw [←succ_eq_add_one,←succ_eq_add_one]
  exact succ_lt_succ h
theorem vpairPrevRow {a b c d : Ordinal.{u}} (h : a<c) (hb : b<vpairValue c d) :
    vpairValue a b<vpairValue c d := by
  have he : veblen (1+a) (vpairValue c d)=vpairValue c d :=
    veblen_veblen_of_lt ((add_lt_add_iff_left _).mpr h) _
  unfold vpairValue at ⊢
  calc
    veblen (1+a) (b+1)<veblen (1+a) (vpairValue c d):=
      veblen_right_strictMono _ (by simpa only [succ_eq_add_one] using (vpairLimit c d).succ_lt hb)
    _=vpairValue c d:=he

theorem poly3ValueBelow (l : RawLabel (Set.Iio (Γ₀:Ordinal.{u}))) : polyValue l<Γ₀ := by
  by_cases hl:l.stage≤2
  · exact polyValuesBelowFixed gammaFixed l hl (fun x _=>x.property)
  · cases l <;> simp [RawLabel.stage] at hl
    case mε=>exact epsilon_zero_lt_gamma 0
    case vpair a b=>exact vpairGammaBelow a.property b.property

theorem poly3Support (l : RawLabel (Set.Iio (Γ₀:Ordinal.{u}))) (x : Set.Iio Γ₀)
    (h : x∈l.support) : x.val<polyValue l := by
  by_cases hl:l.stage≤2
  · exact poly2Support l hl x h
  · cases l <;> simp [RawLabel.stage,RawLabel.support] at hl h
    case vpair a b=>
      rcases h with h|h <;> subst x
      · exact vpairLeft a.property
      · exact vpairRight _ _

theorem poly3Comparison (l m : RawLabel (Set.Iio (Γ₀:Ordinal.{u})))
    (h : l.before (fun x y : Set.Iio (Γ₀:Ordinal.{u})=>x.val<y.val) m)
    (hs : ∀ x∈l.support,x.val<polyValue m) : polyValue l<polyValue m := by
  by_cases hl:l.stage≤2
  · by_cases hm:m.stage≤2
    · exact poly2Comparison l m hl hm h hs
    · cases m <;> simp [RawLabel.stage] at hm
      case mε=>exact polyValuesBelowFixed (omega0_opow_epsilon 0) l hl hs
      case vpair a b=>exact polyValuesBelowFixed (vpairFixed a.val b.val) l hl hs
  · cases l <;> simp [RawLabel.stage] at hl
    case mε=>
      cases m <;> simp [RawLabel.before,RawLabel.tag] at h
      case vpair a b=>exact epsilonBelowVpair _ _
    case vpair a b=>
      cases m <;> simp [RawLabel.before,RawLabel.tag,RawLabel.support,polyValue] at h hs ⊢
      case vpair c d=>
        rcases h with h|⟨h,h'⟩
        · exact vpairPrevRow h hs.2
        · cases h
          exact vpairRow h'

noncomputable def a3Theta (l : Label 3 (Set.Iio (Γ₀:Ordinal.{u}))) : Set.Iio Γ₀ :=
  ⟨polyValue l.val,poly3ValueBelow l.val⟩
noncomputable def a3Collapse : Collapse 3 (Γ₀:Ordinal.{u}) where
  theta:=a3Theta
  support_lt l x h:=poly3Support l.val x h
  comparison l m h hs:=poly3Comparison l.val m.val h hs
theorem a3Least : HasCollapse 3 (Γ₀:Ordinal.{u}) ∧
    ∀ o : Ordinal.{u},HasCollapse 3 o → Γ₀≤o :=
  ⟨⟨a3Collapse⟩,fun _ ⟨C⟩=>C.gammaLower (by decide)⟩

def RawLabel.map {X : Type u} {Y : Type v} (f : X→Y) : RawLabel X→RawLabel Y
  | .z=>.z | .unaryU x=>.unaryU (f x) | .unaryV x=>.unaryV (f x)
  | .mω=>.mω | .pair a b=>.pair (f a) (f b) | .mε=>.mε | .vpair a b=>.vpair (f a) (f b)
theorem mapStage {X : Type u} {Y : Type v} (f : X→Y) (l : RawLabel X) :
    (l.map f).stage=l.stage := by cases l <;> rfl
theorem mapTag {X : Type u} {Y : Type v} (f : X→Y) (l : RawLabel X) :
    (l.map f).tag=l.tag := by cases l <;> rfl
theorem mapSupport {X : Type u} {Y : Type v} (f : X→Y) (l : RawLabel X) :
    (l.map f).support=l.support.map f := by cases l <;> rfl

theorem mapBefore {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) (hf : ∀ a b,r a b→s (f a) (f b))
    {l m : RawLabel X} (h : l.before r m) : (l.map f).before s (m.map f) := by
  rcases h with h|h
  · exact .inl (by rwa [mapTag,mapTag])
  · apply Or.inr
    cases l <;> cases m <;> simp [RawLabel.map] at h ⊢
    all_goals first
    | exact hf _ _ h
    | rcases h with h|⟨e,h⟩
      · exact .inl (hf _ _ h)
      · exact .inr ⟨congrArg f e,hf _ _ h⟩

namespace Collapse
variable {n k : Nat} {o : Ordinal.{u}} (C : Collapse n o) (marker : Label n (Set.Iio o))

def lowerPoint (x : Set.Iio (C.theta marker).val) : Set.Iio o :=
  ⟨x.val,show x.val<o from (show x.val<(C.theta marker).val from x.property).trans (C.theta marker).property⟩
def liftPrefix (hk : k≤n) (l : Label k (Set.Iio (C.theta marker).val)) : Label n (Set.Iio o) :=
  ⟨l.val.map (C.lowerPoint marker),by rw [mapStage];exact l.property.trans hk⟩

theorem prefixBelow (hk : k≤n)
    (hmarker : ∀ l : Label k (Set.Iio o),l.val.before (fun x y=>x.val<y.val) marker.val)
    (l : Label k (Set.Iio (C.theta marker).val)) :
    (C.theta (C.liftPrefix marker hk l)).val<(C.theta marker).val := by
  apply C.comparison _ marker
  · exact hmarker ⟨_,by change (l.val.map _).stage≤k;rw [mapStage];exact l.property⟩
  · intro x hx
    change x∈(l.val.map (C.lowerPoint marker)).support at hx
    rw [mapSupport] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact y.property

def restrictPrefix (hk : k≤n)
    (hmarker : ∀ l : Label k (Set.Iio o),l.val.before (fun x y=>x.val<y.val) marker.val) :
    Collapse k (C.theta marker).val where
  theta l := ⟨(C.theta (C.liftPrefix marker hk l)).val,C.prefixBelow marker hk hmarker l⟩
  support_lt l x hx:=C.support_lt (C.liftPrefix marker hk l) (C.lowerPoint marker x)
    (by change C.lowerPoint marker x∈(l.val.map _).support;rw [mapSupport];exact List.mem_map_of_mem hx)
  comparison l m h hs := C.comparison (C.liftPrefix marker hk l) (C.liftPrefix marker hk m)
    (mapBefore (C.lowerPoint marker) (fun _ _ h=>h) h)
    (by intro x hx
        change x∈(l.val.map _).support at hx
        rw [mapSupport] at hx
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        exact hs y hy)

theorem omegaMarkerLower (hn : 2≤n) : omegaPower≤(C.theta ⟨.mω,hn⟩).val := by
  let m : Label n (Set.Iio o):=⟨.mω,hn⟩
  have hm : ∀ l : Label 1 (Set.Iio o),l.val.before (fun x y=>x.val<y.val) m.val := by
    intro l
    apply Or.inl
    rcases l with ⟨l,hl⟩
    cases l <;> simp [RawLabel.stage,RawLabel.tag,m] at hl ⊢
  let R:=C.restrictPrefix m (by omega : 1≤n) hm
  exact R.omegaPowerLower (by decide)
theorem epsilonMarkerLower (hn : 3≤n) : ε₀≤(C.theta ⟨.mε,hn⟩).val := by
  let m : Label n (Set.Iio o):=⟨.mε,hn⟩
  have hm : ∀ l : Label 2 (Set.Iio o),l.val.before (fun x y=>x.val<y.val) m.val := by
    intro l
    apply Or.inl
    rcases l with ⟨l,hl⟩
    cases l <;> simp [RawLabel.stage,RawLabel.tag,m] at hl ⊢
  let R:=C.restrictPrefix m (by omega : 2≤n) hm
  exact R.epsilonLower (by decide)
end Collapse

theorem a2MarkerExact : (a2Collapse.theta ⟨.mω,by decide⟩).val=(omegaPower:Ordinal.{u}) := rfl
theorem a3MarkerExact : (a3Collapse.theta ⟨.mε,by decide⟩).val=(ε₀:Ordinal.{u}) := rfl

#print axioms Collapse.omegaMarkerLower
#print axioms Collapse.epsilonMarkerLower
#print axioms a2MarkerExact
#print axioms a3MarkerExact
#print axioms a3Least
#print axioms a2Least
#print axioms a1Least
#print axioms poly2Comparison
#print axioms Collapse.Q_veblen_lower
#print axioms Collapse.gammaLower
#print axioms Collapse.P_omega_lower
#print axioms Collapse.epsilonLower
#print axioms Collapse.omegaPowerLower
end OrdinalAnalysis.ClassicalPolynomial
