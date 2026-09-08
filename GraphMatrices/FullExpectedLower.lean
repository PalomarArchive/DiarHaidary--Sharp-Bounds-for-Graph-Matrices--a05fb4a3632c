import GraphMatrices.GenericExpectedLower
import GraphMatrices.IsolatedInteriorReduction
import GraphMatrices.IsolatedFactorRates

namespace GraphMatrices

noncomputable section
open Filter LogarithmicOrders IsolatedInteriorReduction OffDiagonalModel
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The unconditional expected-norm lower estimate for every finite simple shape. -/
theorem full_expected_lower (G : SimpleGraph α) (U V : Finset α) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,
      a*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (offDiagonalGraphMatrix G left right σ)) := by
  let D := remainingVertices G U V
  have hU : ∀x∈U,x∈D := fun x hx => boundary_remaining G U V (Finset.mem_union_left _ hx)
  have hV : ∀x∈V,x∈D := fun x hx => boundary_remaining G U V (Finset.mem_union_right _ hx)
  let l := restrictBoundaryEmbedding D left (fun i => hU _ (hl i))
  let r' := restrictBoundaryEmbedding D right (fun i => hV _ (hr i))
  have hl' (i) : l i∈reducedBoundary G U V U := (mem_restrictBoundary _ _ _).mpr (hl i)
  have hr' (i) : r' i∈reducedBoundary G U V V := (mem_restrictBoundary _ _ _).mpr (hr i)
  have hUl' (x : D) (hx : x∈reducedBoundary G U V U) : ∃i,l i=x := by
    obtain ⟨i,hi⟩ := hUl x.val ((mem_restrictBoundary _ _ _).mp hx)
    exact ⟨i,Subtype.ext hi⟩
  have hVr' (x : D) (hx : x∈reducedBoundary G U V V) : ∃i,r' i=x := by
    obtain ⟨i,hi⟩ := hVr x.val ((mem_restrictBoundary _ _ _).mp hx)
    exact ⟨i,Subtype.ext hi⟩
  obtain ⟨a,ha,hred⟩ := no_isolate_expected_lower (reducedGraph G U V)
    (reducedBoundary G U V U) (reducedBoundary G U V V) (reduced_noIsolatedInterior G U V)
    l r' hl' hr' hUl' hVr'
  let d := isolatedInteriorCount G U V
  refine ⟨(1/2 : ℝ)^d*a,mul_pos (by positivity) ha,?_⟩
  filter_upwards [hred,eventually_shifted_descFactorial_bounds D.card d,eventually_ge_atTop 1] with n hn hd hn1
  have hn0 : 0<n := by omega
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn0
  have hlog0 : 0≤logSize n := (logSize_pos hn0).le
  have hmul := mul_le_mul hd.1 hn (by positivity) (Nat.cast_nonneg _)
  have he :
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (offDiagonalGraphMatrix G left right σ)) =
      ((n-D.card).descFactorial d : ℝ)*
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (offDiagonalGraphMatrix (reducedGraph G U V) l r' σ)) := by
    simp_rw [spectralNorm_offDiagonal_isolated_factor G U V left right hl hr]
    rw [independentSignLaw.expect_smul]
  have hf := polynomialExponent_reduced G U V
  have hg := logarithmicExponent_reduced G U V
  have hrate :
      (n : ℝ)^d*((n : ℝ)^(polynomialExponent (reducedGraph G U V)
        (reducedBoundary G U V U) (reducedBoundary G U V V))*
        (logSize n)^(logarithmicExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V))) =
      (n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V) := by
    rw [←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hnR,add_comm,hf,hg]
  calc
    _ = ((1/2 : ℝ)^d*(n : ℝ)^d)*
        (a*((n : ℝ)^(polynomialExponent (reducedGraph G U V)
          (reducedBoundary G U V U) (reducedBoundary G U V V))*
          (logSize n)^(logarithmicExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)))) := by
      rw [←hrate]
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := hmul
    _ = _ := he.symm

namespace Classification

theorem expected_lower_all_shapes :
    ∀H : Shape, ∃a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop,a*H.rate n≤H.expectedNorm n := by
  intro H
  have hl (i) : H.left i∈H.leftVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hr (i) : H.right i∈H.rightVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hUl (x) (hx : x∈H.leftVertices) : ∃i,H.left i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  have hVr (x) (hx : x∈H.rightVertices) : ∃i,H.right i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  obtain ⟨a,ha,he⟩ := full_expected_lower H.graph H.leftVertices H.rightVertices
    H.left H.right hl hr hUl hVr
  refine ⟨a,ha,?_⟩
  unfold Shape.rate Shape.f Shape.g Shape.expectedNorm Shape.randomNorm
  exact he

end Classification
end
end GraphMatrices
