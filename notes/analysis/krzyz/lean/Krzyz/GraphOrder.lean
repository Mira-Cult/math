module

public import Krzyz.Positive
public import Mathlib.Topology.Order.IntermediateValue

open Complex Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Phase

variable {n N : ℕ} {f : ℂ → ℂ}

def graphPoint (w : ℝ → ℝ) (x : ℝ) : ℂ := (x : ℂ) + (w x : ℂ) * I

def chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Q a n (graphPoint w x)).re

lemma continuous_graphPoint {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (graphPoint w) := by
  unfold graphPoint
  fun_prop

lemma continuous_chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ)
    (hw : Continuous w) (hreg : ∀ x, RegularAt a n (graphPoint w x)) :
    Continuous (chi a n w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Complex.continuous_re.continuousAt.comp
    ((analytic_Q a (hreg x)).continuousAt.comp
      ((continuous_graphPoint hw).continuousAt))

lemma graphPoint_periodic (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    graphPoint w (x + period n) = graphPoint w x + period n := by
  simp only [graphPoint, hw]
  push_cast
  ring

lemma chi_periodic (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    chi a n w (x + period n) = chi a n w x + period n := by
  rw [chi, graphPoint_periodic w n hw, periodic a hn]
  simp [chi]

private lemma primary_horizontal_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (fun t : ℝ => (X ((t : ℂ) + (ε : ℂ) * I)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  have hq : ((t : ℂ) + (ε : ℂ) * I) ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, Complex.add_im, Complex.mul_im] using hε
  have hdX : HasDerivAt (fun q : ℂ => X (q + (ε : ℂ) * I))
      (deriv X ((t : ℂ) + (ε : ℂ) * I)) (t : ℂ) := by
    convert ((hX.1 _ hq).differentiableAt.hasDerivAt).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).add_const ((ε : ℂ) * I)) using 1
      <;> simp [Function.comp_def]
  have hd : HasDerivAt
      (fun s : ℝ => (X ((s : ℂ) + (ε : ℂ) * I)).re)
      (deriv X ((t : ℂ) + (ε : ℂ) * I)).re t := by
    convert HasDerivAt.real_of_complex (z := t) hdX using 1
  rw [hd.deriv]
  exact (hX.derivative hn hq).2

def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private lemma continuous_verticalPoint (x : ℝ) : Continuous (verticalPoint x) := by
  unfold verticalPoint
  fun_prop

private lemma verticalPoint_graph (w : ℝ → ℝ) (x : ℝ) :
    verticalPoint x (w x) = graphPoint w x := rfl

private lemma verticalPoint_im (x y : ℝ) : (verticalPoint x y).im = y := by
  simp [verticalPoint]

private lemma near_graph_lift (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) (U : Set ℂ) (hU : IsOpen U) (hUg : Q a n (graphPoint w x) ∈ U) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ ε : ℝ, 0 < ε → ε < εmax →
      ∃ y : ℝ, w x < y ∧ (Q a n (verticalPoint x y)).im = ε ∧
        Q a n (verticalPoint x y) ∈ U := by
  have hcont : ContinuousAt (fun y : ℝ => Q a n (verticalPoint x y)) (w x) := by
    exact (analytic_Q a (by simpa [verticalPoint_graph] using hreg x)).continuousAt.comp
      ((continuous_verticalPoint x).continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (hU.mem_nhds hUg))
  let y₀ := w x + δ / 2
  have hy₀ : w x < y₀ := by dsimp [y₀]; linarith
  have hy₀ball : y₀ ∈ Metric.ball (w x) δ := by
    simp only [Metric.mem_ball, Real.dist_eq]
    dsimp [y₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hεmax : 0 < (Q a n (verticalPoint x y₀)).im := hside x y₀ hy₀
  refine ⟨(Q a n (verticalPoint x y₀)).im, hεmax, ?_⟩
  intro ε hε hε'
  have hci : ContinuousOn (fun y : ℝ => (Q a n (verticalPoint x y)).im)
      (Icc (w x) y₀) := by
    intro y hy
    have hregular : RegularAt a n (verticalPoint x y) := by
      by_cases he : y = w x
      · simpa [he, verticalPoint_graph] using hreg x
      · have hypos : 0 < y := by have := hw0 x; exact lt_of_le_of_lt this (lt_of_le_of_ne hy.1 (Ne.symm he))
        exact regular_nonreal a hn (by simpa [verticalPoint_im] using ne_of_gt hypos)
    exact (Complex.continuous_im.continuousAt.comp
      ((analytic_Q a hregular).continuousAt.comp
        ((continuous_verticalPoint x).continuousAt))).continuousWithinAt
  have him0 : (Q a n (verticalPoint x (w x))).im = 0 := by
    simpa [verticalPoint_graph] using htrace x
  have hmem : ε ∈ Icc ((Q a n (verticalPoint x (w x))).im)
      ((Q a n (verticalPoint x y₀)).im) := by
    rw [him0]
    exact ⟨le_of_lt hε, le_of_lt hε'⟩
  obtain ⟨y, hy, heq⟩ :=
    (intermediate_value_Icc (le_of_lt hy₀) hci hmem)
  have hygt : w x < y := by
    rcases hy with ⟨hyl, _⟩
    exact lt_of_le_of_ne hyl (by
      intro h
      subst y
      change (Q a n (verticalPoint x (w x))).im = ε at heq
      rw [him0] at heq
      linarith)
  refine ⟨y, hygt, heq, ?_⟩
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq]
  rw [abs_of_nonneg (by linarith [hy.1])]
  dsimp [y₀] at hy
  linarith [hy.2]

theorem chi_mono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    Monotone (chi a n w) := by
  obtain ⟨X, hX⟩ := primary a hn
  intro x y hxy
  by_contra hnot
  have hrev : chi a n w y < chi a n w x := lt_of_not_ge hnot
  let b := (chi a n w x + chi a n w y) / 2
  have hbx : b < chi a n w x := by dsimp [b]; linarith
  have hby : chi a n w y < b := by dsimp [b]; linarith
  let Ux : Set ℂ := {q | b < q.re}
  let Uy : Set ℂ := {q | q.re < b}
  have hUx : IsOpen Ux := isOpen_Ioi.preimage Complex.continuous_re
  have hUy : IsOpen Uy := isOpen_Iio.preimage Complex.continuous_re
  obtain ⟨εx, hεx, hliftx⟩ := near_graph_lift a n hn w hw0 hreg htrace hside x Ux hUx
    (by exact hbx)
  obtain ⟨εy, hεy, hlifty⟩ := near_graph_lift a n hn w hw0 hreg htrace hside y Uy hUy
    (by exact hby)
  let ε := min εx εy / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεx' : ε < εx := by dsimp [ε]; have := min_le_left εx εy; linarith
  have hεy' : ε < εy := by dsimp [ε]; have := min_le_right εx εy; linarith
  obtain ⟨yx, hyx, hix, hUx'⟩ := hliftx ε hε hεx'
  obtain ⟨yy, hyy, hiy, hUy'⟩ := hlifty ε hε hεy'
  let qx := Q a n (verticalPoint x yx)
  let qy := Q a n (verticalPoint y yy)
  have hqxr : b < qx.re := hUx'
  have hqyr : qy.re < b := hUy'
  have hqord : qy.re < qx.re := lt_trans hqyr hqxr
  have hqx : qx = (qx.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qx, hix]
  have hqy : qy = (qy.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qy, hiy]
  have hqxU : qx ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qx, hix] using hε
  have hqyU : qy ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qy, hiy] using hε
  have hzxU : verticalPoint x yx ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 x) hyx
  have hzyU : verticalPoint y yy ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 y) hyy
  have hXx : verticalPoint x yx = X qx :=
    (hX.2 qx hqxU).2.2.1 _ hzxU rfl
  have hXy : verticalPoint y yy = X qy :=
    (hX.2 qy hqyU).2.2.1 _ hzyU rfl
  have hmonoX := primary_horizontal_strictMono a n hn hX hε hqord
  change (X ((qy.re : ℂ) + (ε : ℂ) * I)).re <
    (X ((qx.re : ℂ) + (ε : ℂ) * I)).re at hmonoX
  rw [← hqy, ← hqx, ← hXy, ← hXx] at hmonoX
  simp [verticalPoint] at hmonoX
  exact (not_lt_of_ge hxy) hmonoX

theorem chi_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    StrictMono (chi a n w) := by
  have hmono := chi_mono a n hn w hw0 hreg htrace hside
  intro x y hxy
  have hle : chi a n w x ≤ chi a n w y := hmono hxy.le
  by_contra hnot
  have heq : chi a n w x = chi a n w y :=
    le_antisymm hle (le_of_not_gt hnot)
  let z₀ := graphPoint w x
  let c := Q a n z₀
  have hflat : ∀ t ∈ Ioo x y, chi a n w t = chi a n w x := by
    intro t ht
    exact le_antisymm (by rw [heq]; exact hmono ht.2.le) (hmono ht.1.le)
  have hcl : x ∈ closure (Ioo x y) := by
    rw [closure_Ioo (ne_of_lt hxy)]
    exact left_mem_Icc.mpr hxy.le
  have hclimg : z₀ ∈ closure ((graphPoint w) '' (Ioo x y)) :=
    mem_closure_image (continuous_graphPoint hw).continuousAt hcl
  have hsubset : (graphPoint w) '' (Ioo x y) ⊆
      {z : ℂ | Q a n z = c} \ {z₀} := by
    rintro z ⟨t, ht, rfl⟩
    constructor
    · apply Complex.ext
      · simpa [chi, c, z₀] using hflat t ht
      · simp [htrace t, htrace x, c, z₀]
    · change graphPoint w t ≠ z₀
      intro he
      have hr := congrArg Complex.re he
      simp [graphPoint, z₀] at hr
      linarith [ht.1]
  have hclzero : z₀ ∈ closure ({z : ℂ | Q a n z = c} \ {z₀}) :=
    closure_mono hsubset hclimg
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, Q a n z = c :=
    mem_closure_ne_iff_frequently_within.mp hclzero
  have hev : ∀ᶠ z in 𝓝 z₀, Q a n z = c :=
    ((analytic_Q a (hreg x)).frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let z₁ := verticalPoint x (w x + δ / 2)
  have hz₁ : z₁ ∈ Metric.ball z₀ δ := by
    simp only [Metric.mem_ball, dist_eq_norm]
    change ‖((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
      ((x : ℂ) + (w x : ℂ) * I)‖ < δ
    have he : ((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
        ((x : ℂ) + (w x : ℂ) * I) = ((δ / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have heq₁ : Q a n z₁ = c := hball hz₁
  have hpos : 0 < (Q a n z₁).im := by
    exact hside x (w x + δ / 2) (by linarith)
  rw [heq₁] at hpos
  have hzero : c.im = 0 := htrace x
  linarith

private lemma shift_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x + k * P) = g x + k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x + (k + 1 : ℕ) * P) = g ((x + k * P) + P) := by push_cast; congr 1; ring
      _ = g (x + k * P) + P := h _
      _ = g x + (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring

private lemma shift_neg_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x - k * P) = g x - k * P := by
  have hback (t : ℝ) : g (t - P) = g t - P := by
    have ht := h (t - P)
    have he : t - P + P = t := by ring
    rw [he] at ht
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x - (k + 1 : ℕ) * P) = g ((x - k * P) - P) := by push_cast; congr 1; ring
      _ = g (x - k * P) - P := hback _
      _ = g x - (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring

lemma shift_surjective {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (h : ∀ x, g (x + P) = g x + P) (hc : Continuous g) (hm : Monotone g) :
    Function.Surjective g := by
  have htop : Tendsto g atTop atTop := hm.tendsto_atTop_atTop (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - g 0) / P)
    refine ⟨(k : ℝ) * P, ?_⟩
    have hkc : (b - g 0) / P < k := by exact_mod_cast hk
    have hbp : b - g 0 < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_nat h 0 k
    simp only [zero_add] at he
    rw [he]
    linarith)
  have hbot : Tendsto g atBot atBot := hm.tendsto_atBot_atBot (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((g 0 - b) / P)
    refine ⟨-(k : ℝ) * P, ?_⟩
    have hkc : (g 0 - b) / P < k := by exact_mod_cast hk
    have hbp : g 0 - b < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_neg_nat h 0 k
    simp only [zero_sub] at he
    rw [show -(k : ℝ) * P = -((k : ℝ) * P) by ring, he]
    linarith)
  exact hc.surjective htop hbot

noncomputable def chi_orderIso (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    ℝ ≃o ℝ :=
  let hs := chi_strictMono a n hn w hw hw0 hreg htrace hside
  hs.orderIsoOfSurjective (chi a n w)
    (shift_surjective (by unfold period; positivity)
      (chi_periodic a n hn w hper) (continuous_chi a n w hw hreg) hs.monotone)

@[simp] theorem chi_orderIso_apply (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) :
    chi_orderIso a n hn w hw hper hw0 hreg htrace hside x = chi a n w x := rfl

end Krzyz.Phase
