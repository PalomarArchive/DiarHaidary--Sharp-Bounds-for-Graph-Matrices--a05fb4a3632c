import GraphMatrices.PairingAnalyticBounds
import GraphMatrices.ConditionalScalarMoments

namespace GraphMatrices.SampleAmplification

noncomputable section
open ConnectedScalarMoments ConditionalScalarMoments
attribute [local instance] Classical.propDecidable

theorem pairingNumber_sq_le_double (q : ℕ) : pairingNumber q^2 ≤ pairingNumber (2*q) := by
  have hinj : Function.Injective (replicaPairingFull q) := by
    intro p r h
    funext b
    apply Subtype.ext
    funext i
    exact congrArg (fun t : ConnectedScalarMoments.Pairing (Bool × Fin (2*q)) =>
      (t.val (b,i)).2) h
  have h := Fintype.card_le_of_injective _ hinj
  have he : Bool × Fin (2*q) ≃ Fin (2*(2*q)) := Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_congr (ConnectedScalarMoments.Pairing.congr he),card_replicaPairing] at h
  exact h

theorem failure_pow_bound (p : ℝ) (hp0 : 0≤p) (hp1 : p≤1) (m : ℕ) :
    (1-p)^m*(1+(m : ℝ)*p) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hf : (1-p)*(1+((m : ℝ)+1)*p) ≤ 1+(m : ℝ)*p := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ m+1 by positivity) (sq_nonneg p)]
    calc
      _ = (1-p)^m*((1-p)*(1+((m : ℝ)+1)*p)) := by rw [pow_succ,Nat.cast_succ]; ring
      _ ≤ (1-p)^m*(1+(m : ℝ)*p) := mul_le_mul_of_nonneg_left hf (pow_nonneg (by linarith) m)
      _ ≤ 1 := ih

theorem success_ge_half (p : ℝ) (hp0 : 0≤p) (hp1 : p≤1) (m : ℕ)
    (hmp : 1 ≤ (m : ℝ)*p) : (1/2 : ℝ) ≤ 1-(1-p)^m := by
  have h := failure_pow_bound p hp0 hp1 m
  have hpow := pow_nonneg (show 0≤1-p by linarith) m
  nlinarith [mul_nonneg hpow (show 0 ≤ (m : ℝ)*p-1 by linarith)]

def scalarSuccessRate (q : ℕ) : ℝ :=
  (pairingNumber q : ℝ)^2/(8192*(pairingNumber (2*q) : ℝ))

theorem scalarSuccessRate_pos (q : ℕ) : 0<scalarSuccessRate q := by
  have hq : 0<(pairingNumber q : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos q)
  have h2q : 0<(pairingNumber (2*q) : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos (2*q))
  unfold scalarSuccessRate
  positivity

theorem scalarSuccessRate_le_one (q : ℕ) : scalarSuccessRate q≤1 := by
  have hsq : (pairingNumber q : ℝ)^2≤(pairingNumber (2*q) : ℝ) := by
    exact_mod_cast pairingNumber_sq_le_double q
  have h2q : 0<(pairingNumber (2*q) : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos (2*q))
  unfold scalarSuccessRate
  apply (div_le_one (by positivity)).mpr
  nlinarith

theorem scalarSuccessRate_lower (q : ℕ) :
    1/(8192*((16*Real.exp 1)^2)^q) ≤ scalarSuccessRate q := by
  have h := pairingNumber_double_le q
  have hq : 0<(pairingNumber q : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos q)
  have h2q : 0<(pairingNumber (2*q) : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos (2*q))
  unfold scalarSuccessRate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

end
end GraphMatrices.SampleAmplification
