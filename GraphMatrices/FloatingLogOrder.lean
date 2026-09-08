import GraphMatrices.FloatingProductMaxBounds

namespace GraphMatrices.FloatingProductMax

noncomputable section
open Filter LogarithmicOrders SeparatorFactorization FloatingComponentScalar
open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α)

theorem momentGrowth_gt_one : 1<momentGrowth := by
  have he : 1≤Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  unfold momentGrowth
  nlinarith

def samplingBase : ℝ := momentGrowth^(componentCount G U V S+1)
def productOrder (m : ℕ) : ℕ := lowerOrder (samplingRate (samplingBase G U V S)) m

theorem samplingBase_gt_one : 1<samplingBase G U V S :=
  one_lt_pow₀ momentGrowth_gt_one (Nat.succ_ne_zero _)

theorem eventually_product_conditions :
    ∀ᶠ m : ℕ in atTop,
      0<m ∧ 0<productOrder G U V S m ∧
      samplingRate (samplingBase G U V S)/2*logSize m ≤ (productOrder G U V S m : ℝ) ∧
      productOrder G U V S m≤m ∧
      (∀ C : FloatingComponent G U V S,
        2*Fintype.card (Interior G U V S C)*productOrder G U V S m*productOrder G U V S m≤m) ∧
      (∀ C : FloatingComponent G U V S,
        2*(4*productOrder G U V S m+1)^(6*Fintype.card (Interior G U V S C)+8)≤m) ∧
      128*((2 : ℝ)^componentCount G U V S)^6*
        (momentGrowth^componentCount G U V S)^productOrder G U V S m ≤ (m : ℝ) := by
  let K := samplingBase G U V S
  let M : ℝ := 128*((2 : ℝ)^componentCount G U V S)^6
  have hK : 1<K := samplingBase_gt_one G U V S
  have hall : ∀ᶠ m : ℕ in atTop, ∀ C : FloatingComponent G U V S,
      2*Fintype.card (Interior G U V S C)*productOrder G U V S m*productOrder G U V S m≤m ∧
      2*(4*productOrder G U V S m+1)^(6*Fintype.card (Interior G U V S C)+8)≤m := by
    apply Filter.eventually_all.mpr
    intro C
    filter_upwards [eventual_scalar_conditions (Fintype.card (Interior G U V S C)) hK] with m hm
    exact ⟨hm.2.2.2.2.1,hm.2.2.2.2.2.1⟩
  filter_upwards [eventual_scalar_conditions 0 hK,hall,
    eventually_sampling_count hK M (by dsimp [M]; positivity)] with m hm hc hs
  refine ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,
    fun C => (hc C).1,fun C => (hc C).2,?_⟩
  have hpow : momentGrowth^componentCount G U V S≤K :=
    pow_le_pow_right₀ momentGrowth_gt_one.le (Nat.le_succ _)
  have h := pow_le_pow_left₀ (pow_nonneg momentGrowth_pos.le _)
    hpow (productOrder G U V S m)
  exact (mul_le_mul_of_nonneg_left h (show 0≤M by dsimp [M]; positivity)).trans hs

end
end GraphMatrices.FloatingProductMax
