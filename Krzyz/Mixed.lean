module

public import Krzyz.Statement
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

@[expose] public section
noncomputable section

open Set Function
open Filter
open scoped ContDiff Topology

namespace Krzyz.Trace

abbrev E := ℂ × ℂ

def dir₁ : E := (1, 0)
def dir₂ : E := (0, 1)

def coordDeriv (v : E) (n : ℕ) (g : E → ℂ) : E → ℂ :=
  fun p => iteratedFDeriv ℂ n g p (fun _ : Fin n => v)

def line₂ (t z : ℂ) : E := (t, z)

def line₁ (z t : ℂ) : E := (z, t)

private def evalDir (v : E) (n : ℕ) :
    (E [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)

def consDir (v w : E) (n : ℕ) : Fin (n + 1) → E :=
  Fin.cons w (fun _ => v)

lemma consDir_same (v : E) (n : ℕ) :
    consDir v v n = (fun _ : Fin (n + 1) => v) := by
  funext i
  cases i using Fin.cases <;> rfl

lemma partial_analyticAt {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (coordDeriv v n g) p := by
  obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
  have hp : p ∈ s := mem_of_mem_nhds hs
  have hder : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n g) s := hgs.iteratedFDeriv n
  have heval : AnalyticOnNhd ℂ (fun q => evalDir v n (iteratedFDeriv ℂ n g q)) s :=
    (evalDir v n).comp_analyticOnNhd hder
  change AnalyticAt ℂ (fun q => iteratedFDeriv ℂ n g q (fun _ => v)) p
  simpa [evalDir] using heval p hp

lemma fderiv_coordDeriv_apply {v w : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p w =
      iteratedFDeriv ℂ (n + 1) g p (consDir v w n) := by
  have hIter : AnalyticAt ℂ (iteratedFDeriv ℂ n g) p := by
    obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
    have hp : p ∈ s := mem_of_mem_nhds hs
    exact hgs.iteratedFDeriv n p hp
  have hcomp := fderiv_comp p (evalDir v n).differentiableAt hIter.differentiableAt
  have hfd := fderiv_iteratedFDeriv (𝕜 := ℂ) (f := g) (n := n)
  change fderiv ℂ ((evalDir v n) ∘ iteratedFDeriv ℂ n g) p w = _
  rw [hcomp, hfd]
  simp [evalDir, consDir]

lemma coordDeriv_one_eq_fderiv {v : E} {g : E → ℂ} {p : E} :
    coordDeriv v 1 g p = fderiv ℂ g p v := by
  change iteratedFDeriv ℂ 1 g p (fun _ : Fin 1 => v) = _
  rw [iteratedFDeriv_one_apply]

lemma fderiv_coordDeriv_same {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p v = coordDeriv v (n + 1) g p := by
  rw [fderiv_coordDeriv_apply (v := v) (w := v) (n := n) hg]
  rw [consDir_same]
  rfl

lemma coordDeriv_succ_eq_on {s : Set E} (_hs : IsOpen s) {v : E} {n : ℕ}
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    Set.EqOn (coordDeriv v (n + 1) g) (coordDeriv v 1 (coordDeriv v n g)) s := by
  intro p hp
  rw [coordDeriv_one_eq_fderiv]
  exact (fderiv_coordDeriv_same (v := v) (n := n) (hg p hp)).symm

lemma coordDeriv_one_commute {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    coordDeriv dir₁ 1 (coordDeriv dir₂ 1 g) p =
      coordDeriv dir₂ 1 (coordDeriv dir₁ 1 g) p := by
  have hs : IsSymmSndFDerivAt ℂ g p :=
    hg.contDiffAt.isSymmSndFDerivAt_of_omega
  have hswap := hs.iteratedFDeriv_cons (v := dir₁) (w := dir₂)
  have hleft : consDir dir₂ dir₁ 1 = ![dir₁, dir₂] := by
    funext i
    fin_cases i <;> rfl
  have hright : consDir dir₁ dir₂ 1 = ![dir₂, dir₁] := by
    funext i
    fin_cases i <;> rfl
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₂) (w := dir₁) (n := 1) hg,
    hleft]
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₁) (w := dir₂) (n := 1) hg,
    hright]
  exact hswap

lemma coordDeriv_one_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 1 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) s := by
  induction n with
  | zero =>
      intro p hp
      have h0 : coordDeriv dir₂ 0 g = g := by
        funext q
        simp [coordDeriv]
      rw [h0]
      simp [coordDeriv]
  | succ n ih =>
      intro p hp
      have hGn : AnalyticAt ℂ (coordDeriv dir₂ n g) p :=
        partial_analyticAt (v := dir₂) (n := n) (hg p hp)
      have hEqStep : Set.EqOn (coordDeriv dir₂ (n + 1) g)
          (coordDeriv dir₂ 1 (coordDeriv dir₂ n g)) s := by
        intro q hq
        rw [coordDeriv_one_eq_fderiv]
        exact (fderiv_coordDeriv_same (v := dir₂) (n := n) (hg q hq)).symm
      have hEqStepAt : coordDeriv dir₂ (n + 1) g =ᶠ[𝓝 p]
          coordDeriv dir₂ 1 (coordDeriv dir₂ n g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact hEqStep hq
      have hEqIHAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
          coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact ih hq
      have hD1 : AnalyticAt ℂ (coordDeriv dir₁ 1 g) p :=
        partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqStepAt.fderiv_eq]
      rw [← coordDeriv_one_eq_fderiv]
      rw [coordDeriv_one_commute hGn]
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqIHAt.fderiv_eq]
      rw [fderiv_coordDeriv_same (v := dir₂) (n := n) hD1]

lemma coordDeriv_congr_eventuallyEq {g h : E → ℂ} {p : E}
    (heq : g =ᶠ[𝓝 p] h) (v : E) (n : ℕ) :
    coordDeriv v n g p = coordDeriv v n h p := by
  have hIter := heq.iteratedFDeriv ℂ n
  have hp := hIter.eq_of_nhds
  exact congrArg (fun T => T (fun _ : Fin n => v)) hp

lemma coordDeriv_two_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 2 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 2 g)) s := by
  have hg₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n g) s := fun p hp =>
    partial_analyticAt (v := dir₂) (n := n) (hg p hp)
  have hg₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 1 g) s := fun p hp =>
    partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
  have hcomm := coordDeriv_one_commute_n hs hg n
  have hcomm₁ := coordDeriv_one_commute_n hs hg₁ n
  intro p hp
  have hcommAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
      coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hcomm hq
  have hsuccL := coordDeriv_succ_eq_on hs hg₂ (n := 1) (v := dir₁)
  have hsuccLat : coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
      coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := by
    exact hsuccL hp
  have hder : coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p =
      coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := by
    rw [coordDeriv_one_eq_fderiv]
    rw [coordDeriv_one_eq_fderiv]
    have hd := congrArg (fun T : E →L[ℂ] ℂ => T dir₁) hcommAt.fderiv_eq
    exact hd
  have hsuccR := coordDeriv_succ_eq_on hs hg (n := 1) (v := dir₁)
  have hsuccRat : coordDeriv dir₁ 2 g p = coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g) p :=
    hsuccR hp
  have heqInner : coordDeriv dir₁ 2 g =ᶠ[𝓝 p]
      (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hsuccR hq
  have hinner := coordDeriv_congr_eventuallyEq heqInner dir₂ n
  calc
    coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
        coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := hsuccLat
    _ = coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := hder
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) p := hcomm₁ hp
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 2 g) p := hinner.symm

lemma hasFDerivAt_line₂ (t z : ℂ) :
    HasFDerivAt (line₂ t) (ContinuousLinearMap.inr ℂ ℂ ℂ) z := by
  have hlin : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.inr ℂ ℂ ℂ := by
    ext <;> simp
  convert (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z) using 1
  · ext x <;> rfl
  · exact hlin

lemma hasFDerivAt_line₁ (t z : ℂ) :
    HasFDerivAt (fun w => line₁ w t) (ContinuousLinearMap.inl ℂ ℂ ℂ) z := by
  have hlin : (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.inl ℂ ℂ ℂ := by
    ext <;> simp
  convert (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z) using 1
  · ext x <;> rfl
  · exact hlin

lemma deriv_coordDeriv_line₂ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₂ t z)) :
    deriv (fun y => coordDeriv dir₂ n g (line₂ t y)) z =
      coordDeriv dir₂ (n + 1) g (line₂ t z) := by
  have hpart := (partial_analyticAt (v := dir₂) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₂ t z)
  change deriv (coordDeriv dir₂ n g ∘ line₂ t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₂ n g) (line₂ t z) dir₂ = _
  rw [fderiv_coordDeriv_apply (v := dir₂) (w := dir₂) hg]
  rw [consDir_same]
  rfl

lemma deriv_coordDeriv_line₁ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₁ z t)) :
    deriv (fun y => coordDeriv dir₁ n g (line₁ y t)) z =
      coordDeriv dir₁ (n + 1) g (line₁ z t) := by
  have hpart := (partial_analyticAt (v := dir₁) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₁ t z)
  change deriv (coordDeriv dir₁ n g ∘ fun y => line₁ y t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₁ n g) (line₁ z t) dir₁ = _
  rw [fderiv_coordDeriv_apply (v := dir₁) (w := dir₁) hg]
  rw [consDir_same]
  rfl

lemma iteratedDeriv_line₂_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (t z : ℂ) (hz : line₂ t z ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₂ t y)) z =
      coordDeriv dir₂ n g (line₂ t z) := by
  let V : Set ℂ := (line₂ t) ⁻¹' s
  have hcont : Continuous (line₂ t) := by
    change Continuous (fun y : ℂ => (t, y))
    exact continuous_const.prodMk continuous_id
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₂ t y)) y = coordDeriv dir₂ n g (line₂ t y) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₂ t y)))
            (fun y => coordDeriv dir₂ m g (line₂ t y)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₂ (hg (line₂ t y) hy)
  exact ih n z hz

lemma iteratedDeriv_line₁_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (z t : ℂ) (hz : line₁ z t ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₁ y t)) z =
      coordDeriv dir₁ n g (line₁ z t) := by
  let V : Set ℂ := (fun y => line₁ y t) ⁻¹' s
  have hcont : Continuous (fun y : ℂ => line₁ y t) := by
    change Continuous (fun y : ℂ => (y, t))
    exact continuous_id.prodMk continuous_const
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₁ y t)) y = coordDeriv dir₁ n g (line₁ y t) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₁ y t)))
            (fun y => coordDeriv dir₁ m g (line₁ y t)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₁ (hg (line₁ y t) hy)
  exact ih n z hz

/-- Joint analyticity makes the coefficient function analytic near the origin. -/
theorem coeff_analyticAt_uncurry {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    AnalyticAt ℂ (fun t => coeff n (F t)) 0 := by
  let U : E → ℂ := Function.uncurry F
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hcoord : AnalyticAt ℂ (coordDeriv dir₂ n U) 0 :=
    partial_analyticAt (v := dir₂) (n := n) (g := U) (hU 0 hzero)
  have hline : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ))) 0 := by
    convert (AnalyticAt.comp (g := coordDeriv dir₂ n U)
      (f := fun t : ℂ => (t, (0 : ℂ))) (x := 0) hcoord hline) using 1
    rfl
  have hfac : (n.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmodel : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) 0 := by
    exact hcomp.div analyticAt_const hfac
  have hEq : (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
    have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) := by
        exact continuous_id.prodMk continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with t ht
    have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
    change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
    simpa [coeff, U, Function.uncurry, line₂] using
      congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
  exact (analyticAt_congr hEq).2 hmodel

lemma coeff_eventually_eq_partial {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n (Function.uncurry F) (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
    have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) :=
      continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
  filter_upwards [hT] with t ht
  have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
  change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
  simpa [coeff, Function.uncurry, line₂] using
    congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice

theorem iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two
    {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hleftEvent := coeff_eventually_eq_partial (n := n) h
  have hleft := hleftEvent.iteratedDeriv_eq 2
  have hG₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₂) (n := n) (hU p hp)
  have hleftSlice := iteratedDeriv_line₁_eq hs hG₂ 0 0 hzero 2
  have hleftCalc : iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    rw [hleft, iteratedDeriv_div_const]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hleftSlice
    simpa [line₁] using hs
  have hrightEvent :
      (fun z => iteratedDeriv 2 (fun t => F t z) 0) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => coordDeriv dir₁ 2 (Function.uncurry F) ((0 : ℂ), z)) := by
    have hT : {z : ℂ | ((0 : ℂ), z) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
        continuous_const.prodMk continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with z hz
    have hslice := iteratedDeriv_line₁_eq hs hU 0 z (by simpa [line₁] using hz) 2
    simpa [Function.uncurry, line₁] using hslice
  have hright := hrightEvent.iteratedDeriv_eq n
  have hG₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 2 (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₁) (n := 2) (hU p hp)
  have hrightSlice := iteratedDeriv_line₂_eq hs hG₁ 0 0 hzero n
  have hrightCalc : coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    change iteratedDeriv n (fun z => iteratedDeriv 2 (fun t => F t z) 0) 0 /
      (n.factorial : ℂ) = _
    rw [hright]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hrightSlice
    simpa [line₂] using hs
  have hcomm := coordDeriv_two_commute_n hs hU n hzero
  have hp : (0 : E) = ((0 : ℂ), (0 : ℂ)) := by ext <;> simp
  rw [hp] at hcomm
  have hcomm' : coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) := hcomm
  rw [hleftCalc, hrightCalc, hcomm']

end Krzyz.Trace
