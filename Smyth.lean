import Smyth.Limits.Question
import Smyth.Quantitative.Result
import Smyth.Weighted.Uniform
import Smyth.Charts.Result
import Smyth.Levels.Result
import Smyth.Length.Top
import Smyth.Two
import Smyth.Canonical
import Smyth.Saturation
/-! Public theorem and a dependency audit. -/
#check Smyth.smyth_question_2_of_two
#print axioms Smyth.smyth_question_2_of_two
#print axioms Smyth.all_forms
#print axioms Smyth.witness_dimension
#print axioms Smyth.tri_measure_unit
#print axioms Smyth.line_rate
#print axioms Smyth.rows_standard
#print axioms Smyth.standard_rows
#check Smyth.Many.ranks_zero_one
#print axioms Smyth.Many.ranks_zero_one
#print axioms Smyth.Many.normalRow_iff
#print axioms Smyth.Many.primitive_iff
#print axioms Smyth.Many.rank_one
#print axioms Smyth.Many.read_all
#print axioms Smyth.Many.row_value
#print axioms Smyth.Many.product_width
#print axioms Smyth.Many.torus_ne
#check Smyth.Many.all_binary_relations
#check Smyth.Many.all_disjoint_forms
#print axioms Smyth.Many.all_two_coordinate_images
#print axioms Smyth.Many.all_binary_relations
#print axioms Smyth.Many.all_disjoint_forms
#print axioms Smyth.Many.saturated
#print axioms Smyth.Many.hermite
#print axioms Smyth.Many.fullRowRank
#print axioms Smyth.Many.example_collision
#print axioms Smyth.Many.output_product

#check Smyth.Spec.three
#check Smyth.Spec.smyth_question_2_of_three
#check Smyth.Spec.universal
#check Smyth.Spec.four_ranks
#check Smyth.Spec.Data.edges
#check Smyth.Spec.Data.sparse
#check Smyth.Spec.Data.disjoint
#check Smyth.Spec.Data.decreasing
#check Smyth.Spec.Data.low
#check Smyth.Spec.Data.thin
#check Smyth.Many.SHNF.unique
#check Smyth.Many.auxiliary_exists
#check Smyth.Many.Local.measure_unit
#check Smyth.Many.auxiliary_full
#check Smyth.Spec.quantitative
#check Smyth.Spec.bounded_ratio
#check Smyth.Spec.separation_bounds
#check Smyth.Spec.shared_card
#check Smyth.Spec.principal_full
#check Smyth.Spec.Family.bounded_shapes
#check Smyth.Spec.Family.all_spans
#check Smyth.Spec.Family.weighted
#check Smyth.Spec.Family.coordinate_sections
#check Smyth.Spec.Family.allow_span
#check Smyth.Spec.Family.no_terms
#check Smyth.Spec.Family.gap
#check Smyth.Spec.scaled_bound
#check Smyth.Spec.Family.shape_shared
#check Smyth.Spec.Family.joint_span
#check Smyth.Spec.Chart.in_chart
#check Smyth.Spec.Chart.fixed_pivots
#check Smyth.Spec.Chart.chart_same
#check Smyth.Spec.Chart.simultaneous_frame
#check Smyth.Spec.Chart.finite_family
#check Smyth.Spec.Chart.card
#check Smyth.Spec.Chart.joint
#check Smyth.Limits.small
#check Smyth.Limits.Cut.log_integrable
#check Smyth.Limits.two_matrix
#check Smyth.Limits.uniform_length
#check Smyth.Limits.lawton
#check Smyth.Limits.genuine_closed
#check Smyth.Limits.genuine_upper
#check Smyth.Limits.genuine_height
#check Smyth.Limits.true_iff
#check Smyth.Limits.sharp
#check Smyth.Limits.three_pointwise
#check Smyth.Limits.true_limits
#check Smyth.Limits.exact_height
#check Smyth.Limits.values_well_ordered
#check Smyth.Spec.Levels.kernel_readings
#check Smyth.Spec.Levels.short_family
#check Smyth.Spec.Levels.rank_readings
#check Smyth.Spec.Levels.through
#check Smyth.Spec.Levels.next_stage
#check Smyth.Spec.Levels.disjoint_or_same
#check Smyth.Spec.Levels.prefix_unique
#check Smyth.Length.linear_height
#check Smyth.Length.rich_depth
#check Smyth.Length.top_limit
#check Smyth.Length.form_mass
#check Smyth.Length.finite_union
#check Smyth.Length.budget_closed
#check Smyth.Length.budget_lower
#check Smyth.Length.budget_upper
#check Smyth.Length.uppermost
#print axioms Smyth.Spec.three
#print axioms Smyth.Spec.smyth_question_2_of_three
#print axioms Smyth.Spec.universal
#print axioms Smyth.Spec.four_ranks
#print axioms Smyth.Spec.Data.edges
#print axioms Smyth.Spec.Data.sparse
#print axioms Smyth.Spec.Data.disjoint
#print axioms Smyth.Spec.Data.decreasing
#print axioms Smyth.Spec.Data.low
#print axioms Smyth.Spec.Data.thin
#print axioms Smyth.Many.SHNF.unique
#print axioms Smyth.Many.auxiliary_exists
#print axioms Smyth.Many.Local.measure_unit
#print axioms Smyth.Many.auxiliary_full
#print axioms Smyth.Spec.quantitative
#print axioms Smyth.Spec.bounded_ratio
#print axioms Smyth.Spec.separation_bounds
#print axioms Smyth.Spec.shared_card
#print axioms Smyth.Spec.principal_full
#print axioms Smyth.Spec.Family.bounded_shapes
#print axioms Smyth.Spec.Family.all_spans
#print axioms Smyth.Spec.Family.weighted
#print axioms Smyth.Spec.Family.coordinate_sections
#print axioms Smyth.Spec.Family.allow_span
#print axioms Smyth.Spec.Family.no_terms
#print axioms Smyth.Spec.Family.gap
#print axioms Smyth.Spec.scaled_bound
#print axioms Smyth.Spec.Family.shape_shared
#print axioms Smyth.Spec.Family.joint_span
#print axioms Smyth.Spec.Chart.in_chart
#print axioms Smyth.Spec.Chart.fixed_pivots
#print axioms Smyth.Spec.Chart.chart_same
#print axioms Smyth.Spec.Chart.simultaneous_frame
#print axioms Smyth.Spec.Chart.finite_family
#print axioms Smyth.Spec.Chart.card
#print axioms Smyth.Spec.Chart.joint
#print axioms Smyth.Limits.small
#print axioms Smyth.Limits.Cut.log_integrable
#print axioms Smyth.Limits.two_matrix
#print axioms Smyth.Limits.uniform_length
#print axioms Smyth.Limits.lawton
#print axioms Smyth.Limits.genuine_closed
#print axioms Smyth.Limits.genuine_upper
#print axioms Smyth.Limits.genuine_height
#print axioms Smyth.Limits.true_iff
#print axioms Smyth.Limits.sharp
#print axioms Smyth.Limits.three_pointwise
#print axioms Smyth.Limits.true_limits
#print axioms Smyth.Limits.exact_height
#print axioms Smyth.Limits.values_well_ordered
#print axioms Smyth.Spec.Levels.kernel_readings
#print axioms Smyth.Spec.Levels.short_family
#print axioms Smyth.Spec.Levels.rank_readings
#print axioms Smyth.Spec.Levels.through
#print axioms Smyth.Spec.Levels.next_stage
#print axioms Smyth.Spec.Levels.disjoint_or_same
#print axioms Smyth.Spec.Levels.prefix_unique
#print axioms Smyth.Length.linear_height
#print axioms Smyth.Length.rich_depth
#print axioms Smyth.Length.top_limit
#print axioms Smyth.Length.form_mass
#print axioms Smyth.Length.finite_union
#print axioms Smyth.Length.budget_closed
#print axioms Smyth.Length.budget_lower
#print axioms Smyth.Length.budget_upper
#print axioms Smyth.Length.uppermost
