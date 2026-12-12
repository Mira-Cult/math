import Krzyz

#print Krzyz.Conjecture
#check Krzyz.krzyz
#print Krzyz.Admissible
#print Krzyz.coeff
#print Krzyz.IsRotation
#print Krzyz.model
#check Krzyz.coefficient_maximum
#check Krzyz.closed_bound

-- State the problem without project-specific definitions. This checks the
-- coefficient normalization, domain, quantifiers and both directions of equality.
example (n : ℕ) (hn : 1 ≤ n) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ 2 / Real.exp 1 ∧
      (‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ = 2 / Real.exp 1 ↔
        ∃ ζ ε : ℂ, ‖ζ‖ = 1 ∧ ‖ε‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f z = ζ * Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) :=
  Krzyz.krzyz n hn f ⟨hf, hb⟩

-- Check that even the earlier formulation can be applied unconditionally.
example : Krzyz.Conjecture :=
  Krzyz.conjecture_of_period
    (fun _ hn => Krzyz.classical_attainment (by omega))
    (fun _ hn => Krzyz.classical_representation (by omega))
    (fun n _ => Krzyz.period_construction n)

#check Krzyz.conjecture_of_period
#check Krzyz.period_of_test
#print Krzyz.Jet.AtomicJets
#print Krzyz.PeriodConstruction
#print Krzyz.PeriodData
#print axioms Krzyz.exists_log
#print axioms Krzyz.first
#print axioms Krzyz.average_kernel
#print axioms Krzyz.model_admissible
#print axioms Krzyz.model_coeff_formula
#print axioms Krzyz.norm_coeff_of_rotation
#print axioms Krzyz.coeff_rotate
#print axioms Krzyz.exists_normalization
#print axioms Krzyz.rotation_of_example
#print axioms Krzyz.Perturb.exists_lexicographic_limit_with_closed_condition
#print axioms Krzyz.Height.kernel_strictAntiOn
#print axioms Krzyz.Height.crossing_transverse_slope_pos
#print axioms Krzyz.Endpoint.powered_limit
#print axioms Krzyz.Endpoint.estimates
#print axioms Krzyz.Weighted.tailWeight_integral_pos
#print axioms Krzyz.Period.deficit
#print axioms Krzyz.Period.bound
#print axioms Krzyz.Period.full_degree
#print axioms Krzyz.coeff_herglotz_mul
#print axioms Krzyz.coeff_vary_derivative
#print axioms Krzyz.tau_nonneg
#print axioms Krzyz.Atoms.tau_node
#print axioms Krzyz.unit_zero_count
#print axioms Krzyz.rigidity_of_masses
#print axioms Krzyz.Period.tight
#print axioms Krzyz.Selected.masses
#print axioms Krzyz.bound_of_maximizer
#print axioms Krzyz.Published.exists_extremal
#print axioms Krzyz.Published.represents_maxima
-- Read the hypotheses as well as the axiom list. Only the first two
-- inputs to conjecture_of_phase have published sources.
#print Krzyz.Published.Class
#print Krzyz.Published.Attainment
#print Krzyz.Published.Representation
#print Krzyz.PhaseConstruction
#check Krzyz.Selected.mk
#check Krzyz.Period.Moments.mk
#check Krzyz.Period.Comparison.mk
#check Krzyz.Period.ModelPatches.mk
#check Krzyz.HalfPlane.Matched.mk
#check Krzyz.HalfPlane.MatchingAt.mk
#print Krzyz.ConjugateGerms
#check Krzyz.conjecture_of_phase
#print axioms Krzyz.conjecture_of_phase
#print axioms Krzyz.QuotientOn.branch
#print axioms Krzyz.Slit.Geometry.branch
#print axioms Krzyz.Slit.Geometry.bounds
#print axioms Krzyz.Slit.Geometry.far_field
#print axioms Krzyz.QuotientOn.scaled_derivative
#print axioms Krzyz.Slit.real_outside
#print axioms Krzyz.Slit.conjugate_trace
#print axioms Krzyz.Phase.phase_eq
#print axioms Krzyz.Phase.periodic
#print axioms Krzyz.Phase.conj_Q
#print axioms Krzyz.Phase.hasDerivAt_Q
#print axioms Krzyz.Phase.nonreal_deriv_ne_zero
#print axioms Krzyz.Phase.analytic_cleared
#print axioms Krzyz.Phase.OnePole.value
#print axioms Krzyz.Phase.OnePole.regular_of_roots
#print axioms Krzyz.Phase.OnePole.limit_derivative
#print axioms Krzyz.Fixed.multiplier
#print axioms Krzyz.Fixed.simple
#print axioms Krzyz.Fixed.Factor.solve
#print axioms Krzyz.Phase.primary
#print axioms Krzyz.Phase.slope_estimate
#print axioms Krzyz.Phase.re_deriv_pos
#print axioms Krzyz.Phase.IsPrimary.derivative
#print axioms Krzyz.Phase.IsPrimary.continuation
#print axioms Krzyz.Phase.OnePole.reflection
#print axioms Krzyz.Phase.OnePole.traces
#print axioms Krzyz.Phase.OnePole.germs
#print axioms Krzyz.ConjugateGerms.sub
#print axioms Krzyz.HalfPlane.weak
#print axioms Krzyz.HalfPlane.strong
#print axioms Krzyz.HalfPlane.real_constant
#print axioms Krzyz.HalfPlane.even_of_conjugate
#print axioms Krzyz.HalfPlane.Matched.boundary
#print axioms Krzyz.HalfPlane.Matched.constant
#print axioms Krzyz.Phase.translated
#print axioms Krzyz.Phase.match_mass
#print axioms Krzyz.Phase.recover_masses
#print axioms Krzyz.Selected.recover
#print axioms Krzyz.Trace.analytic_family
#print axioms Krzyz.Trace.second_at_zero
#print axioms Krzyz.Trace.Pair.sum_second
#print axioms Krzyz.Trace.spin_coeff
#print axioms Krzyz.Trace.compress
#print axioms Krzyz.Trace.support_full
#print axioms Krzyz.Trace.compact_domain
#print axioms Krzyz.Trace.normalize_nodes
#print axioms Krzyz.Trace.path_max
#print axioms Krzyz.Trace.no_simultaneous_local_maxima
#print axioms Krzyz.Trace.atomFn_mass_cutoff
#print axioms Krzyz.Trace.continuous_atomFn_coeff
#print axioms Krzyz.Trace.atomFn_admissible
#print axioms Krzyz.Trace.A_no_interior_zero_limit
#print axioms Krzyz.Trace.A_zero_norm_one
#print axioms Krzyz.Trace.interior_of_gain_max
#print axioms Krzyz.Trace.limit_selection
#print axioms Krzyz.Phase.numerator_card_roots
#print axioms Krzyz.Phase.analyticOrderAt_slope_lift
#print axioms Krzyz.Phase.strictConvexOn_realSlope
#print axioms Krzyz.Phase.analyticOrderAt_Q_sub_at_real
#print axioms Krzyz.Phase.Gap.exists_pair
#print axioms Krzyz.Phase.Gap.exists_slope_zero
#print axioms Krzyz.Phase.vertical_ratio_strictAntiOn
#print axioms Krzyz.Phase.vertical_ratio_tendsto_boundary
#print axioms Krzyz.Trace.iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two
#print axioms Krzyz.Trace.Pair.coeff_trace
#print axioms Krzyz.Trace.no_pair_at_max
#print axioms Krzyz.Trace.exists_optimal_of_exclusion
#print axioms Krzyz.Optimal.gap
#print axioms Krzyz.Phase.chi_strictMono
#print axioms Krzyz.Phase.primary_displacement_bounded
#print axioms Krzyz.Phase.primary_tendsto_graph
#print axioms Krzyz.Phase.exists_arc
#print axioms Krzyz.Phase.Arc.unique
#print axioms Krzyz.Phase.Arc.length_le_period
#print axioms Krzyz.Phase.Graph.cover
#print axioms Krzyz.Phase.Graph.lensData
#print axioms Krzyz.Phase.Graph.X₀_approach
#print axioms Krzyz.Phase.LensData.geometry
#print axioms Krzyz.Phase.LensData.side
#print axioms Krzyz.Profile.Y_eq
#print axioms Krzyz.Profile.Q_eq
#print axioms Krzyz.Profile.slope_roots
#print axioms Krzyz.Profile.hasDerivAt_Q_model
#print axioms Krzyz.Profile.active_iff_translate
#print axioms Krzyz.Profile.one_pole
#print axioms Krzyz.Profile.Q_neg_pi_div_two
#print axioms Krzyz.Profile.Q_pi_div_two
#print axioms Krzyz.Profile.hasDerivAt_sin_inverse
#print axioms Krzyz.Profile.hasDerivAt_sin_primary
#print axioms Krzyz.Profile.boundary_eqs
#print axioms Krzyz.Slit.line_limit
#print axioms Krzyz.Slit.line_limit_interval
#print axioms Krzyz.Slit.integral_upper_line
#print axioms Krzyz.Slit.boundary_integral_zero
#print axioms Krzyz.Slit.boundary_integral_im
#print axioms Krzyz.Slit.boundary_cauchy_point
#print axioms Krzyz.Average.tendsto_B_slope
#print axioms Krzyz.Average.isBigO_B_left
#print axioms Krzyz.Average.isBigO_inv_B_left
#print axioms Krzyz.Average.tendsto_B_ofReal
#print axioms Krzyz.Average.hilbert_exterior
#print axioms Krzyz.Average.H_continuous_of_mass
#print axioms Krzyz.Average.H_differentiableAt_of_mass
#print axioms Krzyz.Average.H_le_of_mass
#print axioms Krzyz.Average.abs_deriv_H_le_of_mass
#print axioms Krzyz.Average.short_side_of_gap_min
#print axioms Krzyz.Period.balance_of_translates
#print axioms Krzyz.Period.moments_of_short_period
#print axioms Krzyz.Phase.Graph.contact
#print axioms Krzyz.Phase.Graph.derivative_limit
#print axioms Krzyz.Phase.Graph.ρ_pos
#print axioms Krzyz.Phase.Graph.finite_critical
#print axioms Krzyz.Phase.Graph.countable_critical
#print axioms Krzyz.Phase.Graph.critical_bound
#print axioms Krzyz.Phase.Graph.integrable_ρ
#print axioms Krzyz.Phase.Graph.nonempty_reps
#print axioms Krzyz.Phase.Graph.Reps.positive_iff_existsUnique
#print axioms Krzyz.Phase.Graph.Reps.pairwise_translates
#print axioms Krzyz.Phase.OnePole.expansion
#print axioms Krzyz.Phase.OnePole.bounds_with_deriv
#print axioms Krzyz.Slit.bounded_closed_upper
#print axioms Krzyz.Gap.slope_of_boundary
#print axioms Krzyz.Gap.strictMonoOn_of_branches
#print axioms Krzyz.Gap.monotoneOn_of_flat
#print axioms Krzyz.Slit.diffContOnCl_extend
#print axioms Krzyz.Slit.hasDerivAt_trace
#print axioms Krzyz.Slit.isBigO_sub_trace
#print axioms Krzyz.Average.primitive
#print axioms Krzyz.Average.primitive_mass
#print axioms Krzyz.Average.H_continuous
#print axioms Krzyz.Average.H_le
#print axioms Krzyz.Average.comparison_of_short_right
#print axioms Krzyz.Phase.horizontal_minus
#print axioms Krzyz.Phase.horizontal_plus
#print axioms Krzyz.Profile.shape_strictMonoOn
#print axioms Krzyz.Profile.sinh_div_lt
#print axioms Krzyz.Profile.p_slope_lt
#print axioms Krzyz.Profile.arc_profile_order
#print axioms Krzyz.Average.integrable_density_prod
#print axioms Krzyz.Average.fubini
#print axioms Krzyz.Trace.pair_of_A_zero
#print axioms Krzyz.Trace.interior_exclusion
#print axioms Krzyz.exists_optimal
#print axioms Krzyz.Phase.verticalHeight_continuous
#print axioms Krzyz.Phase.verticalHeight_regular
#print axioms Krzyz.Phase.verticalHeight_signs
#print axioms Krzyz.Phase.verticalHeight_periodic
#print axioms Krzyz.Phase.Graph.of_circle
#print axioms Krzyz.Phase.Graph.slitData
#print axioms Krzyz.Phase.Graph.SlitData.diffContOnCl
#print axioms Krzyz.Phase.Graph.SlitData.germs
#print axioms Krzyz.Phase.Graph.SlitData.deriv_limit
#print axioms Krzyz.Phase.Graph.SlitData.bounds_with_deriv
#print axioms Krzyz.Phase.Graph.SlitData.hilbert
#print axioms Krzyz.Phase.Graph.SlitData.integrable
#print axioms Krzyz.Phase.Graph.cosine_moment
#print axioms Krzyz.Profile.sin_X_deriv_limit
#print axioms Krzyz.Profile.sin_Z_deriv_limit
#print axioms Krzyz.Profile.Z_right
#print axioms Krzyz.Profile.Z_neg_right
#print axioms Krzyz.Average.match_of_tight
#print axioms Krzyz.HarmonicSeries.periodic_derivative_identity_of_farBounds
#print axioms Krzyz.HarmonicSeries.periodic_derivative_boundary_real_of_farBounds
#print axioms Krzyz.phase_of_period
#print axioms Krzyz.conjecture_of_period
#print axioms Krzyz.Phase.Graph.Reps.comparison
#print axioms Krzyz.Phase.IsPrimary.model
#print axioms Krzyz.Phase.Graph.matchArcs
#print axioms Krzyz.Phase.Graph.match_mass_of_same
#print axioms Krzyz.Phase.Graph.Reps.pairing
#print axioms Krzyz.Phase.Graph.Reps.moments
#print axioms Krzyz.Phase.Graph.Reps.density
#print axioms Krzyz.Phase.Graph.Reps.mem_endpoints_iff_critical
#print axioms Krzyz.Phase.Graph.Reps.density_of_notMem_endpoints
#print axioms Krzyz.Phase.Graph.Reps.same_of_matched
#print axioms Krzyz.Profile.X₀_im_pos_iff
#print axioms Krzyz.Profile.ψ_pos_iff_translated_interval
#print axioms Krzyz.Profile.central_arc
#print axioms Krzyz.Profile.L_increasing
#print axioms Krzyz.Profile.primitive
#print axioms Krzyz.Abel.strictMonoOn_T
#print axioms Krzyz.Abel.convexOn_quotient_u
#print axioms Krzyz.Abel.ModelInverse.T_norm_w_le
#print axioms Krzyz.Abel.ModelInverse.T_U
#print axioms Krzyz.Abel.ModelInverse.im_w_radial_nonneg
#print axioms Krzyz.Abel.radial_integral
#print axioms Krzyz.Abel.bounds_V
#print axioms Krzyz.Abel.ModelInverse.sine_mean
#print axioms Krzyz.Abel.ModelInverse.bounds
#print axioms Krzyz.Abel.ModelInverse.sine_lower
#print axioms Krzyz.Abel.ModelInverse.regular_V
#print axioms Krzyz.Abel.strictMonoOn_F
#print axioms Krzyz.Abel.F_eq
#print axioms Krzyz.Abel.F_two_pi_gt
#print axioms Krzyz.Abel.F_75_gt
#print axioms Krzyz.Abel.positive_correction_gt
#print axioms Krzyz.Abel.sin_lower
#print axioms Krzyz.Abel.integral_p
#print axioms Krzyz.Abel.upper_of_deriv_le
#print axioms Krzyz.Abel.neg_integral_p_short
#print axioms Krzyz.Abel.norm_ray_self_lt
#print axioms Krzyz.Abel.ray_pi_lower
#print axioms Krzyz.Abel.ray_deform
#print axioms Krzyz.Abel.trace_weight_lt
#print axioms Krzyz.Average.Test.correction_eq
#print axioms Krzyz.Average.Test.correction_model
#print axioms Krzyz.Average.Test.F_le_one
#print axioms Krzyz.Average.Test.patch_pos
#print axioms Krzyz.Average.Test.gap_pos
#print axioms Krzyz.Average.Test.gap_nonneg
#print axioms Krzyz.Average.Test.lower
#print axioms Krzyz.Average.Test.tight_iff
#print axioms Krzyz.Phase.Graph.Reps.patches
#print axioms Krzyz.Profile.exists_model_inverse
#print axioms Krzyz.Profile.X₀_gap
#print axioms Krzyz.period_of_test
#print axioms Krzyz.Jet.isCompact_hull
#print axioms Krzyz.Jet.weighted_average_mem
#print axioms Krzyz.Jet.radial_moments_mem_hull
#print axioms Krzyz.Jet.moments_mem_hull
#print axioms Krzyz.Jet.hull_weights
#print axioms Krzyz.Jet.exists_atoms_of_mem_hull
#print axioms Krzyz.Jet.weight_mean
#print axioms Krzyz.Jet.weight_moment
#print axioms Krzyz.Jet.card_le
#print axioms Krzyz.Jet.small_jets
#print axioms Krzyz.Jet.match_all
#print axioms Krzyz.Jet.exists_extremal
#print axioms Krzyz.Jet.attainment
#print axioms Krzyz.Jet.disk_eq_of_coeff
#print axioms Krzyz.Jet.represents_maxima
#print axioms Krzyz.AbelPrefix.integral_rational_kernel
#print axioms Krzyz.AbelPrefix.integral_arcsine_kernel_eval
#print axioms Krzyz.AbelPrefix.integral_kernel
#print axioms Krzyz.AbelPrefix.integrable_swap_rectangle
#print axioms Krzyz.AbelPrefix.abel_fubini_identity
#print axioms Krzyz.AbelPrefix.weighted_prefix_pos
#print axioms Krzyz.AbelPrefix.weighted_prefix_nonneg
#print axioms Krzyz.Abel.J_lower
#print axioms Krzyz.Abel.J_pos_initial
#print axioms Krzyz.Abel.J_pos
#print axioms Krzyz.Profile.primarySine_upper
#print axioms Krzyz.Profile.slitSine_lower
#print axioms Krzyz.Profile.primarySine_integral
#print axioms Krzyz.Profile.sine_lt
#print axioms Krzyz.Profile.J_pos
#print axioms Krzyz.Profile.abel_positive
#print axioms Krzyz.Profile.right_tail
#print axioms Krzyz.Profile.test
#print axioms Krzyz.Profile.mean
#print axioms Krzyz.period_construction
#print axioms Krzyz.Jet.match_kernel
#print axioms Krzyz.Jet.match_exp_neg
#print axioms Krzyz.Jet.match_exp_neg_atom
#print axioms Krzyz.Jet.normalized_log
#print axioms Krzyz.Jet.atomic_jets
#print axioms Krzyz.Jet.representation
#print axioms Krzyz.classical_attainment
#print axioms Krzyz.classical_representation
#print axioms Krzyz.krzyz
#print axioms Krzyz.coefficient_maximum
#print axioms Krzyz.closed_bound
