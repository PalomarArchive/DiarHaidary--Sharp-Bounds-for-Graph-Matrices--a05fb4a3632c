import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Conditional asymptotic reductions for the graph-matrix project

These are deterministic theorems about real sequences.  They formalize the
last squeeze and change-of-normalization steps in report 63. Conditional
almost-everywhere and convergence-in-measure wrappers are also provided. They do
**not** establish the random-matrix estimates supplied as hypotheses,
almost-sure exceptional-event estimates, or uniform integrability.
-/

open Filter
open scoped Topology

namespace GraphMatrices

/-- The exact normalized localized-block lower bound from report 63, §3. -/
theorem normalize_crossed_lower_bound {n L M : ℝ}
    (hn : 0 < n) (hL : 0 < L)
    (h : (n - 3) * (L - 2) ≤ M) :
    (1 - 3 / n) * (1 - 2 / L) ≤ M / (n * L) := by
  have hidentity :
      (1 - 3 / n) * (1 - 2 / L) = (n - 3) * (L - 2) / (n * L) := by
    field_simp
  rw [hidentity]
  exact div_le_div_of_nonneg_right h (le_of_lt (mul_pos hn hL))

/-- Normalize an upper bound with a main coefficient and an additive error. -/
theorem normalize_crossed_upper_bound {n L M B E : ℝ}
    (hn : 0 < n) (hL : 0 < L) (h : M ≤ B * L + E) :
    M / (n * L) ≤ B / n + E / (n * L) := by
  have hidentity : (B * L + E) / (n * L) = B / n + E / (n * L) := by
    field_simp
  rw [← hidentity]
  exact div_le_div_of_nonneg_right h (le_of_lt (mul_pos hn hL))

/--
The pathwise squeeze in report 63, §5, with its required analytic inputs exposed.

Here `M n` is intended to be the matrix norm, `L n` the largest derived entry,
`B n` the squared norm of the largest allowed column restriction, and `E n`
the sum of the small-coefficient and collision errors.  No matrix or probability
theorem is assumed implicitly: all four required inputs are explicit arguments.
-/
theorem crossed_edges_pathwise_limit
    (M L B E : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hB : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 1))
    (hE : Tendsto (fun n => E n / ((n : ℝ) * L n)) atTop (𝓝 0))
    (hlower : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 3) * (L n - 2) ≤ M n)
    (hupper : ∀ᶠ n in atTop, M n ≤ B n * L n + E n) :
    Tendsto (fun n => M n / ((n : ℝ) * L n)) atTop (𝓝 1) := by
  have hinvn : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinvL : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hfirst : Tendsto (fun n : ℕ => 1 - 3 / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinvn) :
        Tendsto (fun n : ℕ => (1 : ℝ) - 3 * ((n : ℝ))⁻¹) atTop (𝓝 (1 - 3 * 0)))
  have hsecond : Tendsto (fun n => 1 - 2 / L n) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinvL) :
        Tendsto (fun n => (1 : ℝ) - 2 * (L n)⁻¹) atTop (𝓝 (1 - 2 * 0)))
  have hlowlim : Tendsto (fun n : ℕ => (1 - 3 / (n : ℝ)) * (1 - 2 / L n))
      atTop (𝓝 1) := by
    simpa using hfirst.mul hsecond
  have huplim : Tendsto (fun n : ℕ => B n / (n : ℝ) + E n / ((n : ℝ) * L n))
      atTop (𝓝 1) := by
    simpa using hB.add hE
  have hnpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_gt_atTop 0
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim huplim
  · filter_upwards [hnpos, hLpos, hlower] with n hn hln hl
    exact normalize_crossed_lower_bound hn hln hl
  · filter_upwards [hnpos, hLpos, hupper] with n hn hln hu
    exact normalize_crossed_upper_bound hn hln hu

/-- The finite-size convention `max L 1` has no effect once `L` diverges. -/
theorem max_one_normalization_eventually_eq (M L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    (fun n => M n / ((n : ℝ) * max (L n) 1)) =ᶠ[atTop]
      (fun n => M n / ((n : ℝ) * L n)) := by
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  simp [max_eq_left hn]

/-- A total-denominator version of the same conditional pathwise conclusion. -/
theorem crossed_edges_pathwise_limit_max_one
    (M L B E : ℕ → ℝ)
    (hL : Tendsto L atTop atTop)
    (hB : Tendsto (fun n => B n / (n : ℝ)) atTop (𝓝 1))
    (hE : Tendsto (fun n => E n / ((n : ℝ) * L n)) atTop (𝓝 0))
    (hlower : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 3) * (L n - 2) ≤ M n)
    (hupper : ∀ᶠ n in atTop, M n ≤ B n * L n + E n) :
    Tendsto (fun n => M n / ((n : ℝ) * max (L n) 1)) atTop (𝓝 1) := by
  exact (crossed_edges_pathwise_limit M L B E hL hB hE hlower hupper).congr'
    (max_one_normalization_eventually_eq M L hL).symm

/--
The algebraic identity needed to transfer from a random/derived normalization
`N * L` to `N * D`.  Only `L` must be nonzero; `N` and `D` may vanish.
-/
theorem normalization_product_identity (M N L D : ℝ) (hL : L ≠ 0) :
    M / (N * D) = (M / (N * L)) * (L / D) := by
  by_cases hN : N = 0
  · simp [hN]
  by_cases hD : D = 0
  · simp [hD]
  field_simp

/--
Deterministic change of normalization: two convergent real ratios imply the
convergence of their product. This is a filter theorem, not a probability theorem.
-/
theorem normalization_transfer {α : Type*} {f : Filter α}
    (M N L D : α → ℝ) (c : ℝ)
    (hL : ∀ᶠ n in f, L n ≠ 0)
    (hfirst : Tendsto (fun n => M n / (N n * L n)) f (𝓝 1))
    (hsecond : Tendsto (fun n => L n / D n) f (𝓝 c)) :
    Tendsto (fun n => M n / (N n * D n)) f (𝓝 c) := by
  have hprod : Tendsto (fun n => (M n / (N n * L n)) * (L n / D n)) f (𝓝 c) := by
    simpa using hfirst.mul hsecond
  apply hprod.congr'
  filter_upwards [hL] with n hn
  exact (normalization_product_identity (M n) (N n) (L n) (D n) hn).symm

open MeasureTheory

/--
Almost-everywhere assembly of the five explicit pathwise inputs. In particular,
the order of quantifiers in the last two hypotheses is `a.e. ω, eventually n`.
Summable bounds for exceptional events, if available, still require a separate
Borel--Cantelli argument before these hypotheses can be supplied.
-/
theorem crossed_edges_almost_everywhere_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M L B E : ℕ → Ω → ℝ)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop atTop)
    (hB : ∀ᵐ ω ∂μ, Tendsto (fun n => B n ω / (n : ℝ)) atTop (𝓝 1))
    (hE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => E n ω / ((n : ℝ) * L n ω)) atTop (𝓝 0))
    (hlower : ∀ᵐ ω ∂μ,
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 3) * (L n ω - 2) ≤ M n ω)
    (hupper : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop, M n ω ≤ B n ω * L n ω + E n ω) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω / ((n : ℝ) * max (L n ω) 1)) atTop (𝓝 1) := by
  filter_upwards [hL, hB, hE, hlower, hupper] with ω hl hb he hlo hup
  exact crossed_edges_pathwise_limit_max_one
    (fun n => M n ω) (fun n => L n ω) (fun n => B n ω) (fun n => E n ω)
    hl hb he hlo hup

/--
On a finite measure space (hence on a probability space), the conditional
almost-everywhere result also implies convergence in measure. Measurability of
the actual ratios is explicit; the random-matrix model is not defined here.
-/
theorem crossed_edges_convergence_in_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (M L B E : ℕ → Ω → ℝ)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n => L n ω) atTop atTop)
    (hB : ∀ᵐ ω ∂μ, Tendsto (fun n => B n ω / (n : ℝ)) atTop (𝓝 1))
    (hE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => E n ω / ((n : ℝ) * L n ω)) atTop (𝓝 0))
    (hlower : ∀ᵐ ω ∂μ,
      ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 3) * (L n ω - 2) ≤ M n ω)
    (hupper : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop, M n ω ≤ B n ω * L n ω + E n ω)
    (hMeas : ∀ n, AEStronglyMeasurable
      (fun ω => M n ω / ((n : ℝ) * max (L n ω) 1)) μ) :
    TendstoInMeasure μ (fun n ω => M n ω / ((n : ℝ) * max (L n ω) 1))
      atTop (fun _ => 1) := by
  exact tendstoInMeasure_of_tendsto_ae hMeas
    (crossed_edges_almost_everywhere_limit μ M L B E hL hB hE hlower hupper)

end GraphMatrices
