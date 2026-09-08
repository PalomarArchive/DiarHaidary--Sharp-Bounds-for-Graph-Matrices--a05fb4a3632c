import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Order.Field

/-!
# The second-moment no-hit bound

This module proves the probability estimate used in report 63, equation (2.6).
For a finite family of measurable events with pairwise independent real
indicators and positive expected hit count, the probability of zero hits is at
most the reciprocal of the expected hit count. The pairwise-independence
hypothesis is explicit; this file does not prove independence of the particular
truncated Wigner-square entries or estimate their marginal tail probabilities.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal BigOperators Topology

namespace GraphMatrices

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chebyshev controls the zero event by variance divided by squared mean. -/
theorem prob_zero_le_variance_div_mean_sq [IsFiniteMeasure μ]
    {K : Ω → ℝ} (hK : MemLp K 2 μ) (hmean : 0 < μ[K]) :
    μ {ω | K ω = 0} ≤ ENNReal.ofReal (variance K μ / μ[K] ^ 2) := by
  apply (measure_mono ?_).trans (meas_ge_le_variance_div_sq hK hmean)
  intro ω hω
  change μ[K] ≤ |K ω - μ[K]|
  rw [hω, zero_sub, abs_neg, abs_of_pos hmean]

/-- No positivity of `K` itself is needed if its variance is at most its mean. -/
theorem prob_zero_le_inv_mean_of_variance_le_mean [IsFiniteMeasure μ]
    {K : Ω → ℝ} (hK : MemLp K 2 μ) (hmean : 0 < μ[K])
    (hvar : variance K μ ≤ μ[K]) :
    μ {ω | K ω = 0} ≤ ENNReal.ofReal (μ[K]⁻¹) := by
  apply (prob_zero_le_variance_div_mean_sq hK hmean).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    variance K μ / μ[K] ^ 2 ≤ μ[K] / μ[K] ^ 2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = μ[K]⁻¹ := by field_simp

/-- The real-valued indicator of an event. -/
def eventIndicator (s : Set Ω) : Ω → ℝ := s.indicator (fun _ => 1)

/-- The number of events in a finite family which occur at a sample point. -/
def hitCount {ι : Type*} (s : Finset ι) (A : ι → Set Ω) : Ω → ℝ :=
  ∑ i ∈ s, eventIndicator (A i)

theorem eventIndicator_memLp [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) : MemLp (eventIndicator s) 2 μ := by
  exact memLp_indicator_const 2 hs (1 : ℝ) (Or.inr (measure_ne_top μ s))

theorem eventIndicator_integral {s : Set Ω} (hs : MeasurableSet s) :
    μ[eventIndicator s] = μ.real s := by
  simpa [eventIndicator, Pi.one_def] using (integral_indicator_one (μ := μ) hs)

/-- A Bernoulli indicator satisfies `Var(I) ≤ E I`. -/
theorem eventIndicator_variance_le_mean [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) :
    variance (eventIndicator s) μ ≤ μ[eventIndicator s] := by
  have hsq : ∀ ω, (eventIndicator s ω) ^ 2 = eventIndicator s ω := by
    intro ω
    by_cases hω : ω ∈ s
    · simp [eventIndicator, hω]
    · simp [eventIndicator, hω]
  simpa only [Pi.pow_apply, hsq] using
    (variance_le_expectation_sq (eventIndicator_memLp (μ := μ) hs).aestronglyMeasurable)

theorem hitCount_memLp [IsFiniteMeasure μ] {ι : Type*}
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    MemLp (hitCount s A) 2 μ := by
  exact memLp_finsetSum' s (fun i hi => eventIndicator_memLp (μ := μ) (hA i hi))

/-- The expected count is the sum of the individual event probabilities. -/
theorem hitCount_mean [IsFiniteMeasure μ] {ι : Type*}
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ[hitCount s A] = ∑ i ∈ s, μ.real (A i) := by
  have hIntegrable : ∀ i ∈ s, Integrable (eventIndicator (A i)) μ := by
    intro i hi
    exact (eventIndicator_memLp (hA i hi)).integrable (by norm_num)
  calc
    μ[hitCount s A] = ∑ i ∈ s, μ[eventIndicator (A i)] := by
      simpa [hitCount] using integral_finsetSum s hIntegrable
    _ = ∑ i ∈ s, μ.real (A i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact eventIndicator_integral (hA i hi)

/-- Pairwise independence, not joint independence, suffices for `Var(K) ≤ E K`. -/
theorem hitCount_variance_le_mean [IsProbabilityMeasure μ] {ι : Type*}
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hind : Set.Pairwise (s : Set ι) (fun i j =>
      IndepFun (eventIndicator (A i)) (eventIndicator (A j)) μ)) :
    variance (hitCount s A) μ ≤ μ[hitCount s A] := by
  have hLp : ∀ i ∈ s, MemLp (eventIndicator (A i)) 2 μ :=
    fun i hi => eventIndicator_memLp (hA i hi)
  have hIntegrable : ∀ i ∈ s, Integrable (eventIndicator (A i)) μ := by
    intro i hi
    exact (hLp i hi).integrable (by norm_num)
  calc
    variance (hitCount s A) μ = ∑ i ∈ s, variance (eventIndicator (A i)) μ := by
      exact IndepFun.variance_sum hLp hind
    _ ≤ ∑ i ∈ s, μ[eventIndicator (A i)] := by
      exact Finset.sum_le_sum (fun i hi => eventIndicator_variance_le_mean (hA i hi))
    _ = μ[hitCount s A] := by
      simpa [hitCount] using (integral_finsetSum s hIntegrable).symm

/--
Report 63's second-moment no-hit bound for a finite pairwise-independent family.
The denominator is the actual sum of the event probabilities, proved above to
be the expected hit count. A positive denominator is required explicitly.
-/
theorem prob_zero_hitCount_le_inv_mean [IsProbabilityMeasure μ] {ι : Type*}
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hind : Set.Pairwise (s : Set ι) (fun i j =>
      IndepFun (eventIndicator (A i)) (eventIndicator (A j)) μ))
    (hmean : 0 < ∑ i ∈ s, μ.real (A i)) :
    μ {ω | hitCount s A ω = 0} ≤ ENNReal.ofReal ((∑ i ∈ s, μ.real (A i))⁻¹) := by
  have hpos : 0 < μ[hitCount s A] := by
    rwa [hitCount_mean s A hA]
  simpa [hitCount_mean s A hA] using
    prob_zero_le_inv_mean_of_variance_le_mean
      (hitCount_memLp s A hA) hpos (hitCount_variance_le_mean s A hA hind)

/-- The equal-marginal specialization gives the exact `1 / (number * p)` bound. -/
theorem prob_zero_hitCount_le_inv_card_mul [IsProbabilityMeasure μ] {ι : Type*}
    (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hind : Set.Pairwise (s : Set ι) (fun i j =>
      IndepFun (eventIndicator (A i)) (eventIndicator (A j)) μ))
    (p : ℝ) (hp : ∀ i ∈ s, μ.real (A i) = p)
    (hmean : 0 < (s.card : ℝ) * p) :
    μ {ω | hitCount s A ω = 0} ≤ ENNReal.ofReal (((s.card : ℝ) * p)⁻¹) := by
  have hsum : (∑ i ∈ s, μ.real (A i)) = (s.card : ℝ) * p := by
    calc
      (∑ i ∈ s, μ.real (A i)) = ∑ _i ∈ s, p := Finset.sum_congr rfl hp
      _ = (s.card : ℝ) * p := by simp
  have hpos : 0 < ∑ i ∈ s, μ.real (A i) := by rwa [hsum]
  simpa [hsum] using prob_zero_hitCount_le_inv_mean s A hA hind hpos

/--
If a sequence of square-integrable counts has variance at most its mean and
the means diverge, its no-hit probabilities tend to zero. This is the analytic
consequence of the second-moment bound used in report 63; no rate is assumed.
-/
theorem no_hit_probability_tends_to_zero [IsFiniteMeasure μ]
    (K : ℕ → Ω → ℝ)
    (hK : ∀ n, MemLp (K n) 2 μ)
    (hvar : ∀ n, variance (K n) μ ≤ μ[K n])
    (hmean : Tendsto (fun n => μ[K n]) atTop atTop) :
    Tendsto (fun n => μ {ω | K n ω = 0}) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (μ[K n])⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hmean
  have hbound : Tendsto (fun n => ENNReal.ofReal ((μ[K n])⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [hmean.eventually_gt_atTop 0] with n hn
    exact prob_zero_le_inv_mean_of_variance_le_mean (hK n) hn (hvar n)

end

end GraphMatrices
