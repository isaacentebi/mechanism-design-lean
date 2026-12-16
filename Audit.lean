import Vohra
import Lean.Util.CollectAxioms

open Vohra

#print axioms Network.Flow.sum_balance
#print axioms Network.Flow.add_cycle
#print axioms Network.Flow.compose
#print axioms Network.Flow.decomposition
#print axioms Network.Flow.extreme_path
#print axioms Network.Flow.extreme_integral
#print axioms Network.shortest_iff
#print axioms Network.finite_feasible_iff
#print axioms Network.Flow.weak_duality
#print axioms Network.Flow.strong_duality
#print axioms Network.Flow.improve_of_negative
#print axioms Network.potential_bounds
#print axioms Network.infima_iff
#print axioms IC.rochet
#print axioms IC.dominant_iff
#print axioms IC.cyclic_iff
#print axioms IC.cycle_gain
#print axioms IC.profitable
#print axioms IC.balanced_iff
#print axioms IC.columns_insufficient
#print axioms IC.menu_of_honest
#print axioms IC.outcome_iff
#print axioms IC.ordered_iff
#print axioms IC.linear_iff
#print axioms IC.normalize_IR
#print axioms IC.revenue_types
#print axioms IC.revenue_equivalence
#print axioms IC.all_revenue_iff
#print axioms IC.SplitExamples.pointwise_gap
#print axioms IC.SplitExamples.fixed_rule
#print axioms IC.Rationing.exact_demand
#print axioms IC.Rationing.unique
#print axioms IC.Rationing.rationing
#print axioms IC.Rationing.three_cases
#print axioms IC.Rationing.proportional_rule
#print axioms IC.two_connected
#print axioms IC.connected_revenue
#print axioms IC.interval_unique
#print axioms IC.payment_formula
#print axioms IC.Geometry.cheap_round_trip
#print axioms IC.Geometry.saks_yu
#print axioms IC.Geometry.coordinate_iff
#print axioms IC.Geometry.segments_iff
#print axioms IC.Geometry.chord_revenue
#print axioms IC.Geometry.subgradient_iff
#print axioms IC.Geometry.bounded_iff
#print axioms IC.Geometry.Boundary.interior_insufficient
#print axioms IC.Geometry.Obeys.envelope
#print axioms IC.Geometry.path_iff
#print axioms IC.Geometry.polygon_iff
#print axioms IC.Geometry.Pairwise.local_iff
#print axioms IC.ordered_bounds_implement
#print axioms IC.Geometry.Pairwise.decomposes
#print axioms IC.Geometry.Decomposes.segment_prices
#print axioms IC.Geometry.triangle_cycles_iff
#print axioms IC.Geometry.affine_triangles
#print axioms IC.Geometry.Minorants.equivalent
#print axioms IC.Geometry.convex_triangles
#print axioms IC.Geometry.convex_revenue
#print axioms IC.Geometry.gradient_minorants
#print axioms IC.Geometry.convex_integrals
#print axioms Examples.Simplex.agrees
#print axioms Examples.Simplex.pairs
#print axioms Examples.Simplex.path_values
#print axioms Examples.Simplex.segment_counterexample
#print axioms Examples.Simplex.line_counterexample
#print axioms Roberts.Rule.raise
#print axioms Roberts.Rule.no_switch
#print axioms Roberts.Rule.levels_bounded
#print axioms Roberts.Rule.reverse
#print axioms Roberts.Rule.chain
#print axioms Roberts.Rule.add
#print axioms Roberts.Rule.weights
#print axioms Roberts.Rule.affine
#print axioms Roberts.weighted_network
#print axioms Roberts.roberts
#print axioms Roberts.Binary.binary_counterexample
#print axioms Roberts.Restricted.restricted_counterexample
#print axioms Floyd.valid_paths
#print axioms Floyd.row_feasible
#print axioms Checker.check_correct
#print axioms Checker.solve_correct
#print axioms Checker.findLie_sound
#print axioms Checker.audit_iff
#print axioms Checker.optOut_iff
#print axioms Checker.optOut_sound
#print axioms Examples.result11
#print axioms Examples.result5
#print axioms Examples.result9
#print axioms Examples.allPairs11
#print axioms Examples.allPairs5
#print axioms Examples.lie11
#print axioms Examples.lie5
#print axioms Examples.check9
#print axioms IC.Interdependent.marginal_iff
#print axioms IC.Interdependent.epic_iff
#print axioms IC.Interdependent.epic_cycles
#print axioms IC.Interdependent.epic_value
#print axioms IC.Interdependent.epic_mono
#print axioms IC.Interdependent.top_crossing
#print axioms IC.Interdependent.wins_iff
#print axioms IC.Interdependent.priority_highest
#print axioms IC.Interdependent.crossing_iff
#print axioms IC.Interdependent.printed_crossing_counterexample
#print axioms IC.Interdependent.Partial.partial_counterexample
#print axioms IC.bayesian_iff
#print axioms Efficiency.groves_truthful
#print axioms Efficiency.efficient_implementable
#print axioms Efficiency.vcg
#print axioms Efficiency.vcg_IR
#print axioms Efficiency.vcg_exists
#print axioms Efficiency.highest_value
#print axioms Efficiency.second_price
#print axioms Optimal.bic_monotone
#print axioms Optimal.adjacent_iff
#print axioms Optimal.charge_step
#print axioms Optimal.charge_honest
#print axioms Optimal.charge_upper
#print axioms Optimal.binding
#print axioms Optimal.payment_identity
#print axioms Optimal.price_eq
#print axioms Optimal.virtual_identity
#print axioms Optimal.virtual_upper
#print axioms Optimal.hazard_regular
#print axioms Optimal.Prior.prob_sum
#print axioms Optimal.Prior.resample
#print axioms Optimal.bic_iff
#print axioms Optimal.revenue_bound
#print axioms Optimal.revenue_identity
#print axioms Optimal.share_best
#print axioms Optimal.myerson_regular
#print axioms Optimal.ironing_exists
#print axioms Optimal.ironed_optimal
#print axioms Optimal.myerson
#print axioms Optimal.Reserve.interim_is_not_reserve
#print axioms Arrow.Domain.Arrovian.toIP
#print axioms Arrow.Domain.IP.toArrovian
#print axioms Arrow.Domain.program_iff
#print axioms Arrow.program_iff
#print axioms Arrow.triple_profile
#print axioms Arrow.IP.neutral
#print axioms Arrow.IP.dictator
#print axioms Arrow.arrow
#print axioms Arrow.Choice.strategyproof_positive
#print axioms Arrow.Choice.ranking_arrovian
#print axioms Arrow.Choice.dictator_of_coherent
#print axioms Arrow.Choice.muller_satterthwaite
#print axioms Arrow.Choice.gibbard_satterthwaite
#print axioms Arrow.Choice.two_alternatives
#print axioms Arrow.Choice.Stable.loser
#print axioms Arrow.Choice.Stable.above
#print axioms Arrow.Choice.Stable.without
#print axioms Arrow.Choice.Stable.pareto
#print axioms Arrow.Choice.Stable.coherent
#print axioms Arrow.Choice.candidacy
#print axioms Revelation.Realizes.deviate
#print axioms Revelation.revelation
#print axioms Revelation.revelation_iff
#print axioms Revelation.bayesian_revelation
#print axioms Rationality.QuasiDemand.test
#print axioms Rationality.QuasiDemand.mix
#print axioms Rationality.QuasiDemand.slack
#print axioms Rationality.quasi_iff
#print axioms Rationality.quasi_cycles_iff
#print axioms Rationality.affordable_iff
#print axioms Rationality.Diagnostics.affordable_insufficient
#print axioms Rationality.afriat_iff
#print axioms Rationality.scaled_iff
#print axioms Rationality.utility_concave
#print axioms Rationality.utility_interpolates
#print axioms Rationality.utility_nonsatiated
#print axioms Rationality.Demand.exhaust
#print axioms Rationality.demand_iff
#print axioms Rationality.common_budget_iff
#print axioms Rationality.Diagnostics.different_spending

open Lean in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Vohra).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for ax in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} uses {ax}"
        total := total + 1
  logInfo m!"Checked {total} declarations in {modules} Vohra modules."
