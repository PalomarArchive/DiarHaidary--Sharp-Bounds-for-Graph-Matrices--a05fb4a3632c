import GraphMatrices.CoreColoredUpper
import GraphMatrices.FullExpectedLower
import GraphMatrices.ClassificationAssembly

/-! The unconditional fixed-shape classification for the actual injective
graph matrix under the independent symmetric off-diagonal fair-sign law. -/

namespace GraphMatrices.Classification
noncomputable section
open Filter

theorem moment_upper_all_shapes :
    ∀ (H : Shape) (p : ℝ),0<p → ∃C : ℝ,0<C ∧
      ∀ᶠ n : ℕ in atTop,H.normMoment p n≤C*H.rate n :=
  GlobalUpperAssembly.full_moment_upper_of_core
    GlobalUpperAssembly.core_colored_upper_unconditional

/-- Every finite simple shape, every positive real moment order, with both
constants positive and no graph, counting, or analytic estimate hypotheses. -/
theorem full_dense_sign_classification : FullClassificationStatement :=
  full_of_expected_lower_and_moment_upper expected_lower_all_shapes moment_upper_all_shapes

theorem expected_dense_sign_classification : ExpectedClassificationStatement :=
  expected_of_full full_dense_sign_classification

/-- The logarithmic exponent in the proved classification is a nonnegative half-integer. -/
theorem classification_logarithmic_exponent (H : Shape) :
    ∃b : ℕ,H.g=(b : ℝ)/2 := by
  exact logarithmicExponent_half_integer H.graph H.leftVertices H.rightVertices

end
end GraphMatrices.Classification
