import GraphMatrices.GlobalFactorIndependence
import GraphMatrices.GlobalRootlessBounds
import GraphMatrices.ColoredMomentTransfer
import GraphMatrices.IsolatedInteriorReduction
import GraphMatrices.IsolatedFactorRates
import GraphMatrices.EmptyShape
import GraphMatrices.InstanceTransport

/-! All global upper-bound reductions, conditional only on the colored boundary
core estimate.  The rootless and isolated factors are the actual graph factors. -/

namespace GraphMatrices.GlobalUpperAssembly

noncomputable section
open Filter LogarithmicOrders GlobalComponentReduction GlobalColoredFactorization
open GlobalFactorIndependence ColorProjectionNorm OffDiagonalModel UnrootedScalarMoments
open scoped Classical
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

/-- The single remaining local upper estimate used by the global reduction.
Every pool, including unequal and empty pools, is quantified uniformly. -/
def CoreColoredUpperStatement : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (U V : Finset α) (r s : ℕ)
    (left : Fin r ↪ α) (right : Fin s ↪ α),
    BoundaryCore G U V →
    (∀ i, left i∈U) → (∀ x∈U, ∃ i, left i=x) →
    (∀ j, right j∈V) → (∀ x∈V, ∃ j, right j=x) →
    ∀ p : ℝ, 0<p → ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ χ : Fin n → Option α,
        independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix G left right χ σ)) p ≤
          C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V))

variable {α : Type} [Fintype α] [DecidableEq α]

theorem no_isolate_colored_upper_of_core (hcoreUpper : CoreColoredUpperStatement)
    (G : SimpleGraph α) (U V : Finset α) (hno : NoIsolatedInterior G U V) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (p : ℝ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ χ : Fin n → Option α,
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) p ≤
        C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by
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
  obtain ⟨a,ha,hea⟩ := hcoreUpper D (coreGraph G U V)
    (coreBoundary G U V U) (coreBoundary G U V V) r s l r'
    (core_is_boundaryCore G U V) hl' hUl' hr' hVr' p hp
  obtain ⟨q,hq⟩ := exists_nat_gt p
  have hq0 : 0<q := by exact_mod_cast (hp.trans hq)
  have hqp : p≤2*(q : ℝ) := by linarith
  let b := fixedMomentConstant (Fintype.card ↥(Dᶜ)) q ^ (1/((2*q : ℕ) : ℝ))
  have hb : 0<b := Real.rpow_pos_of_pos (fixedMomentConstant_pos _ _ hq0) _
  refine ⟨b*a,mul_pos hb ha,?_⟩
  filter_upwards [hea,eventually_ge_atTop 1] with n hna hn1
  intro χ
  have hn0 : 0<n := by omega
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn0
  have hlog0 : 0≤logSize n := (logSize_pos hn0).le
  have hc := hna (restrictedPool D χ)
  have hs := rootlessField_lp_upper D hclosed hU hV hno χ hn0 q hq0 p hp hqp
  have hs' : independentSignLaw.lpSize
      (fun σ : EdgeCoordinate n → Bool => |rootlessSignField G D χ σ|) p ≤
      b*(n : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2) := by
    unfold rootlessSignField b
    convert! hs using 1 <;> congr!
  have hm := mul_le_mul hs' hc
    (independentSignLaw.lpSize_nonneg _ (fun _ => spectralNorm_nonneg _) p)
    (by positivity : 0≤b*(n : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2))
  have he := lpSize_norm_split G D hclosed left (fun i => hU _ (hl i))
    right (fun i => hV _ (hr i)) χ p
  have hf := core_polynomialExponent_add_complement hno
  have hg := logarithmicExponent_core G U V
  have hrate : (n : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2)*
      ((n : ℝ)^(polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))*
        (logSize n)^(logarithmicExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))) =
      (n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V) := by
    rw [←mul_assoc,←Real.rpow_add hnR,hg,add_comm]
    have hf' : (Fintype.card ↥(Dᶜ) : ℝ)/2+
        polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) =
        polynomialExponent G U V := by
      rw [add_comm]
      convert! hf using 1 <;> congr!
    rw [add_comm] at hf'
    rw [hf']
  calc
    _ = independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool => |rootlessSignField G D χ σ|) p *
        independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix (coreGraph G U V) l r' (restrictedPool D χ) σ)) p := by
      refine he.trans ?_
      apply congrArg (fun z : ℝ =>
        independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
          |rootlessSignField G D χ σ|) p * z)
      unfold FiniteLaw.lpSize
      apply congrArg (fun z : ℝ => z^(1/p))
      apply independentSignLaw.expect_congr
      intro σ
      apply congrArg (fun M => spectralNorm M ^ p)
      exact poolSignGraphMatrix_instances _ _ _ _ _ _ _ _ _
    _ ≤ (b*(n : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2))*
        (a*((n : ℝ)^(polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V))*
          (logSize n)^(logarithmicExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V)))) := hm
    _ = _ := by rw [mul_mul_mul_comm,hrate]

theorem no_isolate_upper_of_core (hcoreUpper : CoreColoredUpperStatement)
    (G : SimpleGraph α) (U V : Finset α) (hno : NoIsolatedInterior G U V) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (p : ℝ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (offDiagonalGraphMatrix G left right σ)) p ≤
        C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by
  cases isEmpty_or_nonempty α with
  | inl h =>
    letI := h
    obtain ⟨hf,hg⟩ := exponents_of_isEmpty G U V
    refine ⟨1,zero_lt_one,Filter.Eventually.of_forall ?_⟩
    intro n
    simp_rw [graphNorm_of_isEmpty G left right]
    simp [FiniteLaw.lpSize,hf,hg]
  | inr h =>
    letI := h
    have hp' : 0<max 1 p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨C,hC,he⟩ := no_isolate_colored_upper_of_core hcoreUpper G U V hno
      left right hl hr hUl hVr (max 1 p) hp'
    have hcard : 0<(Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨(Fintype.card α : ℝ)^Fintype.card α*C,mul_pos (pow_pos hcard _) hC,?_⟩
    filter_upwards [he,eventually_ge_atTop 1] with n hn hn1
    have hn0 : 0<n := by omega
    have hlog0 : 0≤logSize n := (logSize_pos hn0).le
    have hB : 0≤C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by positivity
    have ht := lpSize_graph_upper_from_uniform_pools G left right (max 1 p) _
      (le_max_left _ _) hB hn
    have hmono := independentSignLaw.lpSize_mono_exponent
      (fun σ : EdgeCoordinate n → Bool => spectralNorm (offDiagonalGraphMatrix G left right σ))
      (fun _ => spectralNorm_nonneg _) hp (le_max_right 1 p)
    exact hmono.trans (by simpa only [mul_assoc] using ht)

open IsolatedInteriorReduction in
theorem full_upper_of_core (hcoreUpper : CoreColoredUpperStatement)
    (G : SimpleGraph α) (U V : Finset α) {r s : ℕ}
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (p : ℝ) (hp : 0<p) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (offDiagonalGraphMatrix G left right σ)) p ≤
        C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by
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
  obtain ⟨C,hC,hred⟩ := no_isolate_upper_of_core hcoreUpper (reducedGraph G U V)
    (reducedBoundary G U V U) (reducedBoundary G U V V) (reduced_noIsolatedInterior G U V)
    l r' hl' hr' hUl' hVr' p hp
  let d := isolatedInteriorCount G U V
  refine ⟨C,hC,?_⟩
  filter_upwards [hred,eventually_shifted_descFactorial_bounds D.card d,eventually_ge_atTop 1]
    with n hn hd hn1
  have hn0 : 0<n := by omega
  have hnR : (0 : ℝ)<n := Nat.cast_pos.mpr hn0
  have hlog0 : 0≤logSize n := (logSize_pos hn0).le
  have hm := mul_le_mul hd.2 hn
    (independentSignLaw.lpSize_nonneg _ (fun _ => spectralNorm_nonneg _) p)
    (pow_nonneg hnR.le d)
  have he := lpSize_offDiagonal_isolated_factor G U V left right hl hr p hp
    (independentSignLaw (E := EdgeCoordinate n))
  have hf := polynomialExponent_reduced G U V
  have hg := logarithmicExponent_reduced G U V
  have hrate : (n : ℝ)^d*((n : ℝ)^(polynomialExponent (reducedGraph G U V)
      (reducedBoundary G U V U) (reducedBoundary G U V V))*
      (logSize n)^(logarithmicExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V))) =
      (n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V) := by
    rw [←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hnR,add_comm,hf,hg]
  calc
    _ = ((n-D.card).descFactorial d : ℝ)*
        independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (offDiagonalGraphMatrix (reducedGraph G U V) l r' σ)) p := he
    _ ≤ (n : ℝ)^d*(C*((n : ℝ)^(polynomialExponent (reducedGraph G U V)
        (reducedBoundary G U V U) (reducedBoundary G U V V))*
        (logSize n)^(logarithmicExponent (reducedGraph G U V) (reducedBoundary G U V U) (reducedBoundary G U V V)))) := hm
    _ = _ := by rw [mul_left_comm,hrate]

/-- All finite shapes and all positive moments, with only the explicitly named
boundary-core estimate pending. No global factor estimate is assumed. -/
theorem full_moment_upper_of_core (hcoreUpper : CoreColoredUpperStatement) :
    ∀ (H : Classification.Shape) (p : ℝ), 0<p → ∃ C : ℝ, 0<C ∧
      ∀ᶠ n : ℕ in atTop, H.normMoment p n≤C*H.rate n := by
  intro H p hp
  have hl (i) : H.left i∈H.leftVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hr (i) : H.right i∈H.rightVertices := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hUl (x) (hx : x∈H.leftVertices) : ∃i,H.left i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  have hVr (x) (hx : x∈H.rightVertices) : ∃i,H.right i=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩
  obtain ⟨C,hC,he⟩ := full_upper_of_core hcoreUpper H.graph H.leftVertices H.rightVertices
    H.left H.right hl hr hUl hVr p hp
  exact ⟨C,hC,he⟩

end
end GraphMatrices.GlobalUpperAssembly
