import GraphMatrices.ColoredCoreLowerBound
import GraphMatrices.GlobalRootlessBounds
import GraphMatrices.GlobalFactorIndependence
import GraphMatrices.InstanceTransport

namespace GraphMatrices

noncomputable section
open Filter LogarithmicOrders SeparatorFactorization GlobalComponentReduction
open GlobalColoredFactorization GlobalFactorIndependence ColoredSecondMoment
open OffDiagonalModel ColorProjectionNorm UnrootedScalarMoments
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Original components missing the boundary preserve the core rate in expectation. -/
theorem no_isolate_colored_expected_lower (G : SimpleGraph α) (U V : Finset α)
    (hno : NoIsolatedInterior G U V) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ m : ℕ in atTop, ∀(n : ℕ) (χ : Fin n → Option α)
      (hm : ∀x,poolSize χ x=m),
      a*((m : ℝ)^(polynomialExponent G U V)*(logSize m)^(logarithmicExponent G U V)) ≤
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
  let D : Set α := {x | x∈coreVertices G U V}
  have hclosed : ∀{x y},G.Adj x y → x∈D → y∈D := coreVertices_closed G U V
  have hU : ∀x∈U,x∈D := fun x hx => boundary_subset_coreVertices G U V (Finset.mem_union_left _ hx)
  have hV : ∀x∈V,x∈D := fun x hx => boundary_subset_coreVertices G U V (Finset.mem_union_right _ hx)
  let l := restrictEmbedding D left (fun i => hU _ (hl i))
  let r' := restrictEmbedding D right (fun i => hV _ (hr i))
  have hl' (i) : l i∈coreBoundary G U V U := (mem_restrictBoundary _ _ _).mpr (hl i)
  have hr' (i) : r' i∈coreBoundary G U V V := (mem_restrictBoundary _ _ _).mpr (hr i)
  have hUl' (x : D) (hx : x∈coreBoundary G U V U) : ∃i,l i=x := by
    obtain ⟨i,hi⟩ := hUl x.val ((mem_restrictBoundary _ _ _).mp hx)
    exact ⟨i,Subtype.ext hi⟩
  have hVr' (x : D) (hx : x∈coreBoundary G U V V) : ∃i,r' i=x := by
    obtain ⟨i,hi⟩ := hVr x.val ((mem_restrictBoundary _ _ _).mp hx)
    exact ⟨i,Subtype.ext hi⟩
  obtain ⟨a,ha,hea⟩ := colored_core_expected_lower (coreGraph G U V)
    (coreBoundary G U V U) (coreBoundary G U V V) (core_is_boundaryCore G U V)
    l r' hl' hr' hUl' hVr'
  let b := Real.sqrt (1/2 : ℝ)*(1/(4*fixedMomentConstant (Fintype.card ↥(Dᶜ)) 2))
  have hb : 0<b := by
    have hc := fixedMomentConstant_pos (Fintype.card ↥(Dᶜ)) 2 (by norm_num)
    dsimp [b]
    positivity
  refine ⟨b*a,mul_pos hb ha,?_⟩
  filter_upwards [hea,eventually_ge_atTop 1] with m hma hm1
  intro n χ hm
  have hm0 : 0<m := by omega
  have hcore := hma n (restrictedPool D χ) (restrictedPool_equal D χ hm)
  have hrless := rootlessField_lp_lower D hclosed hU hV hno χ hm hm0 1 (by norm_num)
  have hrless' : b*(m : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2) ≤
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool => |rootlessSignField G D χ σ|) := by
    simp only [FiniteLaw.lpSize_one,one_div_one,Real.rpow_one] at hrless
    unfold rootlessSignField b
    convert! hrless using 1 <;> congr!
  have hlog0 : 0≤logSize m := (logSize_pos hm0).le
  have hmul := mul_le_mul hrless' hcore (by positivity)
    (independentSignLaw.expect_nonneg (fun σ => abs_nonneg (rootlessSignField G D χ σ)))
  have he := lpSize_norm_split G D hclosed left (fun i => hU _ (hl i))
    right (fun i => hV _ (hr i)) χ 1
  simp only [FiniteLaw.lpSize_one] at he
  have hf := core_polynomialExponent_add_complement hno
  have hg := logarithmicExponent_core G U V
  have hmR : (0 : ℝ)<m := Nat.cast_pos.mpr hm0
  have hrate :
      (m : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2)*
        ((m : ℝ)^(polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))*
          (logSize m)^(logarithmicExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))) =
        (m : ℝ)^(polynomialExponent G U V)*(logSize m)^(logarithmicExponent G U V) := by
    rw [←mul_assoc,←Real.rpow_add hmR,hg,add_comm]
    have hf' : (Fintype.card ↥(Dᶜ) : ℝ)/2+
        polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) =
        polynomialExponent G U V := by
      rw [add_comm]
      convert! hf using 1 <;> congr!
    rw [add_comm] at hf'
    rw [hf']
  calc
    _ = (b*(m : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2))*
        (a*((m : ℝ)^(polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))*
          (logSize m)^(logarithmicExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)))) := by
      rw [←hrate]
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by
      convert! hmul using 1 <;> congr!
    _ = _ := by
      apply Eq.trans _ he.symm
      apply congrArg (fun z : ℝ =>
        (independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          |rootlessSignField G D χ σ|))*z)
      apply independentSignLaw.expect_congr
      intro σ
      apply congrArg spectralNorm
      exact poolSignGraphMatrix_instances _ _ _ _ _ _ _ _ _

end
end GraphMatrices
