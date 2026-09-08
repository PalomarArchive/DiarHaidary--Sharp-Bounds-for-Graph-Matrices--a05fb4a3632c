import GraphMatrices.SeparatorSideBounds
import GraphMatrices.FloatingProductMaxBounds
import GraphMatrices.HalfPowerRates

/-! Exact role counts and power normalization in the separator lower estimate. -/

namespace GraphMatrices.SeparatorFactorization
noncomputable section
open FloatingComponentScalar FloatingProductMax
open scoped Classical BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_parts (tag : α → Fin 4) :
    Fintype.card (Part tag 0) + Fintype.card (Part tag 1) +
      Fintype.card (Part tag 2) + Fintype.card (Part tag 3) = Fintype.card α := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
  simpa [Fintype.card_sigma, Fin.sum_univ_succ, Part, add_assoc] using h

theorem card_separator_part (G : SimpleGraph α) (U V S : Finset α) :
    Fintype.card (Part (separatorTag G U V S) 0) = S.card := by
  let e : Part (separatorTag G U V S) 0 ≃ S :=
    Equiv.subtypeEquivRight (fun x => separatorTag_zero G U V S x)
  simpa using Fintype.card_congr e

theorem card_floating_part (G : SimpleGraph α) (U V S : Finset α) :
    Fintype.card (Part (separatorTag G U V S) 3) = interiorCount G U V S := by
  have h := (Fintype.card_congr (Equiv.sigmaFiberEquiv (floatingComponentOf G U V S))).symm
  rw [Fintype.card_sigma] at h
  unfold interiorCount
  rw [h]
  apply Finset.sum_congr rfl
  intro C _
  exact Fintype.card_congr (floatingFiberEquiv G U V S C)

theorem side_interior_count (G : SimpleGraph α) (U V S : Finset α) :
    Fintype.card (Part (separatorTag G U V S) 1) +
      Fintype.card (Part (separatorTag G U V S) 2) + interiorCount G U V S =
      Fintype.card α - S.card := by
  have h := card_parts (separatorTag G U V S)
  rw [card_separator_part, card_floating_part] at h
  omega

theorem componentCount_eq_attachedFloatingCount {G : SimpleGraph α} {U V : Finset α}
    (hcore : BoundaryCore G U V) (S : Finset α) :
    componentCount G U V S = attachedFloatingCount G U V S := by
  rw [attachedFloatingCount_eq_floatingCount_of_boundaryCore hcore]
  exact Nat.card_eq_fintype_card.symm

theorem core_polynomialExponent_eq {G : SimpleGraph α} {U V S : Finset α}
    (hcore : BoundaryCore G U V) (hS : IsMinimumSeparator G U V S) :
    polynomialExponent G U V = (((Fintype.card α-S.card : ℕ) : ℝ)/2) := by
  rw [polynomialExponent,isolatedInteriorCount_eq_zero_of_boundaryCore hcore,←hS.2,
    Nat.cast_sub (Finset.card_le_univ S)]
  simp

def sideRateConstant (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) : ℝ :=
  Real.sqrt (1/2 : ℝ) / (4 * (9 : ℝ)^shapeEdgeCount (partGraph G tag k))

theorem sideRateConstant_pos (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) :
    0 < sideRateConstant G tag k := by unfold sideRateConstant; positivity

theorem sideLowerConstant_eq_rate (G : SimpleGraph α) (tag : α → Fin 4)
    (k : Fin 4) (m : ℕ) :
    sideLowerConstant G tag k m = sideRateConstant G tag k *
      (m : ℝ)^((Fintype.card (Part tag k) : ℝ)/2) := by
  unfold sideLowerConstant sideRateConstant
  rw [div_eq_mul_inv ((m : ℝ)^_), Real.sqrt_mul (by positivity), sqrt_nat_pow _ (by positivity)]
  ring

theorem side_floating_rate (G : SimpleGraph α) (U V S : Finset α) (m : ℕ) (hm : 0 < m) :
    sideLowerConstant G (separatorTag G U V S) 1 m *
      sideLowerConstant G (separatorTag G U V S) 2 m *
      (m : ℝ)^((interiorCount G U V S : ℝ)/2) =
      (sideRateConstant G (separatorTag G U V S) 1 *
        sideRateConstant G (separatorTag G U V S) 2) *
        (m : ℝ)^(((Fintype.card α-S.card : ℕ) : ℝ)/2) := by
  rw [sideLowerConstant_eq_rate, sideLowerConstant_eq_rate]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := congrArg (fun k : ℕ => (k : ℝ)/2) (side_interior_count G U V S)
  simp only [Nat.cast_add] at hc
  calc
    _ = (sideRateConstant G (separatorTag G U V S) 1 * sideRateConstant G (separatorTag G U V S) 2) *
        ((m : ℝ)^((Fintype.card (Part (separatorTag G U V S) 1) : ℝ)/2) *
          (m : ℝ)^((Fintype.card (Part (separatorTag G U V S) 2) : ℝ)/2) *
          (m : ℝ)^((interiorCount G U V S : ℝ)/2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hmR, ← Real.rpow_add hmR]
      congr 2
      rw [← hc]
      ring

end
end GraphMatrices.SeparatorFactorization
