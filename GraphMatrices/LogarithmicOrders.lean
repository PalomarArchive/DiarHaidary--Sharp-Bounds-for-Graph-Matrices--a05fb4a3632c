import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace GraphMatrices.LogarithmicOrders

noncomputable section
open Filter
open scoped Topology

def logSize (n : ℕ) : ℝ := Real.log (2*(n : ℝ))
def lowerOrder (δ : ℝ) (n : ℕ) : ℕ := ⌊δ*logSize n⌋₊
def upperOrder (A : ℝ) (n : ℕ) : ℕ := ⌈A*logSize n⌉₊

theorem tendsto_logSize : Tendsto logSize atTop atTop :=
  Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2)
    tendsto_natCast_atTop_atTop)

theorem logSize_pos {n : ℕ} (hn : 0<n) : 0<logSize n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_pos (by linarith)

theorem eventual_lowerOrder_bounds {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop, 0<lowerOrder δ n ∧
      δ/2*logSize n ≤ (lowerOrder δ n : ℝ) ∧
      (lowerOrder δ n : ℝ) ≤ δ*logSize n := by
  have ht := Tendsto.const_mul_atTop hδ tendsto_logSize
  filter_upwards [ht.eventually_ge_atTop 2] with n hn
  have hfloor := Nat.floor_le (show 0 ≤ δ*logSize n by linarith)
  have hnear := Nat.lt_floor_add_one (δ*logSize n)
  change (⌊δ*logSize n⌋₊ : ℝ) ≤ δ*logSize n at hfloor
  refine ⟨?_,?_,hfloor⟩
  · apply (Nat.cast_pos (α := ℝ)).mp
    change 0 < (⌊δ*logSize n⌋₊ : ℝ)
    linarith
  · change δ/2*logSize n ≤ (⌊δ*logSize n⌋₊ : ℝ)
    linarith

/-- Every fixed power of an affine logarithm is eventually below any positive power. -/
theorem eventually_affine_log_pow_le (A B : ℝ) (d : ℕ) {ε δ : ℝ}
    (hA : 0<A) (hB : 0≤B) (hε : 0<ε) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, (A*logSize n+B)^d ≤ δ*(n : ℝ)^ε := by
  let C : ℝ := (A+B)^d
  have hC : 0<C := by dsimp [C]; positivity
  have htwo : 0<(2 : ℝ)^ε := Real.rpow_pos_of_pos (by norm_num) ε
  have ht : Tendsto (fun n : ℕ => 2*(n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) tendsto_natCast_atTop_atTop
  have hlo := (_root_.isLittleO_log_rpow_rpow_atTop (d : ℝ) hε).comp_tendsto ht
  have hsmall := hlo.def (show 0<δ/(C*(2 : ℝ)^ε) by positivity)
  filter_upwards [hsmall,tendsto_logSize.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hn hl hn1
  have hnR : (0 : ℝ) ≤ n := by positivity
  have hl0 : 0≤logSize n := by linarith
  have hlog : (logSize n)^d ≤ (δ/(C*(2 : ℝ)^ε))*((2*(n : ℝ))^ε) := by
    unfold logSize
    have hp0 : 0≤(Real.log (2*(n : ℝ)))^d := pow_nonneg hl0 d
    have hb0 : 0≤(2*(n : ℝ))^ε := Real.rpow_nonneg (by positivity) ε
    simpa only [Function.comp_apply,Real.rpow_natCast,Real.norm_of_nonneg hp0,
      Real.norm_of_nonneg hb0] using hn
  have haf : A*logSize n+B ≤ (A+B)*logSize n := by nlinarith
  calc
    _ ≤ ((A+B)*logSize n)^d := pow_le_pow_left₀ (by positivity) haf d
    _ = C*(logSize n)^d := by rw [mul_pow]
    _ ≤ C*((δ/(C*(2 : ℝ)^ε))*((2*(n : ℝ))^ε)) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = δ*(n : ℝ)^ε := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤2) hnR]
      field_simp

theorem exists_affine_log_pow_threshold (A B : ℝ) (d : ℕ) {ε δ : ℝ}
    (hA : 0<A) (hB : 0≤B) (hε : 0<ε) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → (A*logSize n+B)^d ≤ δ*(n : ℝ)^ε :=
  eventually_atTop.mp (eventually_affine_log_pow_le A B d hA hB hε hδ)

end
end GraphMatrices.LogarithmicOrders
