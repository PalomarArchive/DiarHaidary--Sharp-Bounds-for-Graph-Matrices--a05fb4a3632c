import GraphMatrices.NoIsolateLowerBound
import GraphMatrices.CoreLowerBound
import GraphMatrices.EmptyShape

namespace GraphMatrices

noncomputable section
open Filter LogarithmicOrders SeparatorFactorization ColoredSecondMoment OffDiagonalModel ColorProjectionNorm
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem boundary_automorphism_count_pos (G : SimpleGraph α) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α) :
    0<(Nat.card {f : G ≃g G // ∀x∈boundarySet left right,f x=x} : ℝ) := by
  letI : Nonempty {f : G ≃g G // ∀x∈boundarySet left right,f x=x} :=
    ⟨⟨RelIso.refl _,fun _ _ => rfl⟩⟩
  letI : Finite {f : G ≃g G // ∀x∈boundarySet left right,f x=x} :=
    Finite.of_injective (fun f : {f : G ≃g G // ∀x∈boundarySet left right,f x=x} => (f.val : α→α))
      (by intro f g h; apply Subtype.ext; ext x; exact congrFun h x)
  exact Nat.cast_pos.mpr Nat.card_pos

theorem no_isolate_expected_lower (G : SimpleGraph α) (U V : Finset α)
    (hno : NoIsolatedInterior G U V) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (offDiagonalGraphMatrix G left right σ)) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    letI := h
    obtain ⟨hf,hg⟩ := exponents_of_isEmpty G U V
    refine ⟨1,by norm_num,Filter.Eventually.of_forall (fun n => ?_)⟩
    simp_rw [graphNorm_of_isEmpty G left right]
    simp [hf,hg]
  | inr h =>
    letI := h
    have hh : 0<Fintype.card α := Fintype.card_pos
    have hcovered : FourierColorProjection.NoIsolatedInterior G (boundarySet left right) := by
      intro x
      by_cases hxU : x∈U
      · obtain ⟨i,hi⟩ := hUl x hxU
        exact Or.inl (Or.inl ⟨i,hi⟩)
      by_cases hxV : x∈V
      · obtain ⟨i,hi⟩ := hVr x hxV
        exact Or.inl (Or.inr ⟨i,hi⟩)
      exact Or.inr (hno x hxU hxV)
    obtain ⟨a,ha,hpool⟩ := no_isolate_colored_expected_lower G U V hno left right hl hr hUl hVr
    let aut : ℝ := Nat.card {f : G ≃g G // ∀x∈boundarySet left right,f x=x}
    have haut : 0<aut := boundary_automorphism_count_pos G left right
    let D := (1/(2*Fintype.card α : ℝ))^(polynomialExponent G U V)*(1/2 : ℝ)^(logarithmicExponent G U V)
    have hD : 0<D := by dsimp [D]; positivity
    refine ⟨aut*a*D,mul_pos (mul_pos haut ha) hD,?_⟩
    have hpool' := (tendsto_nat_div_atTop (Fintype.card α) hh).eventually hpool
    filter_upwards [hpool',eventually_ge_atTop (2*(Fintype.card α)^2)] with n hlo hn
    let χ := equalPoolColor (floor_pools_fit (α := α) n)
    have hm (x) : poolSize χ x=n/Fintype.card α := equalPoolColor_size (floor_pools_fit n) x
    have hcol := hlo n χ hm
    have hproj := expected_norm_pool_lower_comparison G left right hcovered χ
    have hamb := (mul_le_mul_of_nonneg_left hcol haut.le).trans hproj
    have hrate := pool_rate_lower n (Fintype.card α) hh hn
      (polynomialExponent G U V) (logarithmicExponent G U V)
      (polynomialExponent_nonneg _ _ _) (logarithmicExponent_nonneg _ _ _)
    have h := mul_le_mul_of_nonneg_left hrate (mul_pos haut ha).le
    calc
      _ = (aut*a)*(D*((n : ℝ)^(polynomialExponent G U V)*
        (logSize n)^(logarithmicExponent G U V))) := by ring
      _ ≤ (aut*a)*((n/Fintype.card α : ℕ)^(polynomialExponent G U V)*
        (logSize (n/Fintype.card α))^(logarithmicExponent G U V)) := h
      _ = aut*(a*((n/Fintype.card α : ℕ)^(polynomialExponent G U V)*
        (logSize (n/Fintype.card α))^(logarithmicExponent G U V))) := by ring
      _ ≤ _ := hamb

end
end GraphMatrices
