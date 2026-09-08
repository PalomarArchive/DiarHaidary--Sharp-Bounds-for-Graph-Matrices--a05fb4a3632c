import GraphMatrices.ConnectedScalarMaxBounds

namespace GraphMatrices.MomentProductBounds

noncomputable section
open ConnectedScalarMoments ConnectedScalarMax ScalarMomentBounds
open scoped BigOperators
variable {J : Type*} [Fintype J]

theorem baseline_ge_normalized (c n q : ℕ) (hn : 0<n) (hsmall : 2*c*q*q≤n) :
    (pairingNumber q : ℝ)*(n : ℝ)^(c*q)/2 ≤ baseline c n q := by
  have hp : 0≤(pairingNumber q : ℝ) := by positivity
  simpa only [baseline,mul_div_assoc] using mul_le_mul_of_nonneg_left
    (descFactorial_pow_ge_half n q c hn hsmall) hp

theorem replicaSeries_le_normalized (c n q : ℕ) (hs : 2*(4*q+1)^(6*c+8)≤n) :
    replicaSeries c n q ≤ 2*(n : ℝ)^((c*q)*2) := by
  have h := defectSeries_le_twice ((4*q+1)^(6*c+8)) n (c*(2*q)) hs
  have hr : (defectSeries ((4*q+1)^(6*c+8)) n (c*(2*q)) : ℝ) ≤
      2*(n : ℝ)^(c*(2*q)) := by exact_mod_cast h
  simpa only [replicaSeries,Nat.mul_assoc,Nat.mul_comm 2 q] using hr

theorem replicaBound_le_normalized (c n q : ℕ) (hs : 2*(4*q+1)^(6*c+8)≤n) :
    replicaBound c n q ≤ 2*(pairingNumber q : ℝ)^2*(n : ℝ)^((c*q)*2) := by
  have h := mul_le_mul_of_nonneg_left (replicaSeries_le_normalized c n q hs)
    (sq_nonneg (pairingNumber q : ℝ))
  simpa only [replicaBound,mul_assoc,mul_left_comm,mul_comm] using h

theorem fourthBound_le_normalized (c n q : ℕ) (hs : 2*(4*q+1)^(6*c+8)≤n) :
    fourthBound c n q ≤ 2*(pairingNumber (2*q) : ℝ)*(n : ℝ)^((c*q)*2) := by
  have h := mul_le_mul_of_nonneg_left (replicaSeries_le_normalized c n q hs)
    (show 0≤(pairingNumber (2*q) : ℝ) by positivity)
  simpa only [fourthBound,mul_assoc,mul_left_comm,mul_comm] using h

theorem product_baseline_ge (c : J → ℕ) (n q : ℕ) (hn : 0<n)
    (hsmall : ∀ j, 2*c j*q*q≤n) :
    (pairingNumber q : ℝ)^Fintype.card J*(n : ℝ)^((∑ j, c j)*q)/2^Fintype.card J ≤
      ∏ j, baseline (c j) n q := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun (j : J) _ => show 0≤(pairingNumber q : ℝ)*(n : ℝ)^(c j*q)/2 by positivity)
    (fun j _ => baseline_ge_normalized (c j) n q hn (hsmall j))
  simpa only [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Finset.prod_pow_eq_pow_sum,←Finset.sum_mul] using h

theorem product_replicaBound_le (c : J → ℕ) (n q : ℕ) (hn : 0<n)
    (hs : ∀ j, 2*(4*q+1)^(6*c j+8)≤n) :
    (∏ j, replicaBound (c j) n q) ≤
      2^Fintype.card J*((pairingNumber q : ℝ)^Fintype.card J)^2*
        ((n : ℝ)^((∑ j, c j)*q))^2 := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun (j : J) _ => (replicaBound_pos (c j) n q hn).le)
    (fun j _ => replicaBound_le_normalized (c j) n q (hs j))
  have hpow : ((pairingNumber q : ℝ)^2)^Fintype.card J =
      ((pairingNumber q : ℝ)^Fintype.card J)^2 := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Finset.prod_pow_eq_pow_sum,←Finset.sum_mul,hpow,←pow_mul] using h

theorem product_fourthBound_le (c : J → ℕ) (n q : ℕ) (hn : 0<n)
    (hs : ∀ j, 2*(4*q+1)^(6*c j+8)≤n) :
    (∏ j, fourthBound (c j) n q) ≤
      2^Fintype.card J*(pairingNumber (2*q) : ℝ)^Fintype.card J*
        ((n : ℝ)^((∑ j, c j)*q))^2 := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun (j : J) _ => (fourthBound_pos (c j) n q hn).le)
    (fun j _ => fourthBound_le_normalized (c j) n q (hs j))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Finset.prod_pow_eq_pow_sum,←Finset.sum_mul,←pow_mul] using h

end
end GraphMatrices.MomentProductBounds
