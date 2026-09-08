import GraphMatrices.FloatingMaximumLower
import GraphMatrices.EqualRolePoolConstruction
import GraphMatrices.PoolRateComparison
import GraphMatrices.ClassificationTarget

namespace GraphMatrices

noncomputable section
open Filter LogarithmicOrders SeparatorFactorization FloatingProductMax
open scoped Classical

theorem tendsto_nat_div_atTop (h : ℕ) (hh : 0<h) :
    Tendsto (fun n : ℕ => n/h) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*h)] with n hn
  exact (Nat.le_div_iff_mul_le hh).mpr hn

namespace Classification

/-- The complete lower estimate at the actual classification exponents for a nonempty core. -/
theorem core_expected_lower_of_pos (H : Shape) (hh : 0<H.vertexCount)
    (hcore : BoundaryCore H.graph H.leftVertices H.rightVertices) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c*H.rate n≤H.expectedNorm n := by
  obtain ⟨S,hS,hmax⟩ := maximumAttachedFloatingCount_attained H.graph H.leftVertices H.rightVertices
  have hl (i) : H.left i∈H.leftVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hr (i) : H.right i∈H.rightVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hUl (x) (hx : x∈H.leftVertices) : ∃i,H.left i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  have hVr (x) (hx : x∈H.rightVertices) : ∃i,H.right i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  have hevent := eventually_expected_graph_norm_lower_equal_pools H.graph H.leftVertices H.rightVertices S
    hS hcore H.left H.right hl hr hUl hVr
  have hevent' := (tendsto_nat_div_atTop H.vertexCount hh).eventually hevent
  let C := coreSeparatorLowerConstant H.graph H.leftVertices H.rightVertices S H.left H.right
  have hC : 0<C := coreSeparatorLowerConstant_pos _ _ _ _ _ _
  let D := (1/(2*H.vertexCount : ℝ))^H.f*(1/2 : ℝ)^H.g
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hevent',eventually_ge_atTop (2*H.vertexCount^2)] with n hpool hn
  let χ := equalPoolColor (α := Fin H.vertexCount) (floor_pools_fit (α := Fin H.vertexCount) n)
  have hm (x) : ColoredSecondMoment.poolSize χ x=n/H.vertexCount := by
    simpa only [χ,Fintype.card_fin] using
      equalPoolColor_size (floor_pools_fit (α := Fin H.vertexCount) n) x
  have hlo := hpool n χ hm
  have hf : H.f=(((H.vertexCount-S.card : ℕ) : ℝ)/2) := by
    simpa only [Shape.f,Fintype.card_fin] using core_polynomialExponent_eq hcore hS
  have hg : H.g=((componentCount H.graph H.leftVertices H.rightVertices S : ℝ)/2) := by
    unfold Shape.g logarithmicExponent
    rw [←hmax,←componentCount_eq_attachedFloatingCount hcore S]
  have hrates := pool_rate_lower n H.vertexCount hh hn H.f H.g
    H.exponents_nonneg.1 H.exponents_nonneg.2
  have hp : C*((n/H.vertexCount : ℕ)^H.f*(logSize (n/H.vertexCount))^H.g)≤H.expectedNorm n := by
    unfold Shape.expectedNorm Shape.randomNorm
    simpa only [hf,hg,Fintype.card_fin,C,Shape.expectedNorm,Shape.randomNorm] using hlo
  have h := mul_le_mul_of_nonneg_left hrates hC.le
  calc
    (C*D)*H.rate n = C*(D*((n : ℝ)^H.f*(logSize n)^H.g)) := by
      unfold Shape.rate logSize
      ring
    _ ≤ C*((n/H.vertexCount : ℕ)^H.f*(logSize (n/H.vertexCount))^H.g) := h
    _ ≤ H.expectedNorm n := hp

end Classification
end
end GraphMatrices
