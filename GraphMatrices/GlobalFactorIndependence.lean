import GraphMatrices.GlobalColoredFactorization
import GraphMatrices.IndependentBlocks
import GraphMatrices.PositiveMoments

/-! The core and rootless factors depend on disjoint actual sign coordinates. -/

namespace GraphMatrices.GlobalFactorIndependence
noncomputable section
open GlobalColoredFactorization ColorProjectionNorm OffDiagonalModel FiniteLocalMoments
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def labelBlock (χ : Fin n → Option α) (D : Set α) : Finset (EdgeCoordinate n) :=
  Finset.univ.filter (fun e => ∀i∈e.val,∃x∈D,χ i=some x)

theorem labelBlock_disjoint (χ : Fin n → Option α) (D T : Set α) (hDT : Disjoint D T) :
    Disjoint (labelBlock χ D) (labelBlock χ T) := by
  apply Finset.disjoint_left.mpr
  intro e heD heT
  have hD := (Finset.mem_filter.mp heD).2
  have hT := (Finset.mem_filter.mp heT).2
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨x,hxD,hχx⟩ := hD i (by simp)
    obtain ⟨y,hyT,hχy⟩ := hT i (by simp)
    have hxy : x=y := Option.some.inj (hχx.symm.trans hχy)
    exact Set.disjoint_left.mp hDT hxD (hxy.symm ▸ hyT)

theorem colored_subtype_injective (D : Set α) (χ : Fin n → Option α)
    (ψ : D → Fin n) (hc : ∀x,χ (ψ x)=some x.val) : Function.Injective ψ := by
  intro x y h
  apply Subtype.ext
  exact Option.some.inj ((hc x).symm.trans ((congrArg χ h).trans (hc y)))

theorem embeddingEdge_mem_labelBlock (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (ψ : D → Fin n) (hc : ∀x,χ (ψ x)=some x.val) (e : (G.induce D).edgeSet) :
    embeddingEdge (G.induce D) ψ (colored_subtype_injective D χ ψ hc) e∈labelBlock χ D := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro i hi
  obtain ⟨x,hxe,hxi⟩ := Sym2.mem_map.mp hi
  exact ⟨x.val,x.property,hxi ▸ hc x⟩

theorem induced_monomial_depends (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (ψ : D → Fin n) (hc : ∀x,χ (ψ x)=some x.val) :
    DependsOn (labelBlock χ D) (fun σ : EdgeCoordinate n → Bool =>
      shapeMonomial (G.induce D) (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric ψ) := by
  intro σ τ hστ
  simp only [shapeMonomial_offDiagonal_eq _ ψ (colored_subtype_injective D χ ψ hc)]
  apply Finset.prod_congr rfl
  intro e _
  rw [hστ _ (embeddingEdge_mem_labelBlock G D χ ψ hc e)]

theorem poolMatrix_eq_of_labels_eq (G : SimpleGraph α) (D : Set α)
    (left : Fin r ↪ D) (right : Fin s ↪ D) (χ : Fin n → Option α)
    (σ τ : EdgeCoordinate n → Bool) (hστ : ∀e∈labelBlock χ D,σ e=τ e) :
    poolSignGraphMatrix (G.induce D) left right (restrictedPool D χ) σ =
      poolSignGraphMatrix (G.induce D) left right (restrictedPool D χ) τ := by
  ext row col
  unfold poolSignGraphMatrix poolGraphMatrix
  apply Finset.sum_congr rfl
  intro ψ _
  split_ifs with hc
  · exact induced_monomial_depends G D χ ψ
      (fun x => (restrictedPool_eq_some D χ (ψ x) x).mp (hc.2 x)) σ τ hστ
  · rfl

def rootlessSignField (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (σ : EdgeCoordinate n → Bool) : ℝ :=
  rootlessField G D χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric

theorem rootlessSignField_depends (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α) :
    DependsOn (labelBlock χ Dᶜ) (rootlessSignField G D χ) := by
  intro σ τ hστ
  unfold rootlessSignField rootlessField
  apply Finset.sum_congr rfl
  intro ψ _
  split_ifs with hc
  · convert! induced_monomial_depends G Dᶜ χ ψ hc σ τ hστ using 1 <;> congr!
  · rfl

/-- Arbitrary functions of the two literal factors are independent. -/
theorem expect_factor_observables (G : SimpleGraph α) (D : Set α)
    (left : Fin r ↪ D) (right : Fin s ↪ D) (χ : Fin n → Option α)
    (f : ℝ→ℝ) (g : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ → ℝ) :
    independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
      f (rootlessSignField G D χ σ) * g (poolSignGraphMatrix (G.induce D) left right (restrictedPool D χ) σ)) =
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool => f (rootlessSignField G D χ σ)) *
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          g (poolSignGraphMatrix (G.induce D) left right (restrictedPool D χ) σ)) := by
  apply expect_mul_of_disjoint (S := labelBlock χ Dᶜ) (T := labelBlock χ D)
  · intro σ τ h
    exact congrArg f (rootlessSignField_depends G D χ σ τ h)
  · intro σ τ h
    exact congrArg g (poolMatrix_eq_of_labels_eq G D left right χ σ τ h)
  · exact labelBlock_disjoint χ Dᶜ D (Set.disjoint_compl_left_iff_subset.mpr Set.Subset.rfl)

theorem spectralNorm_poolSignGraphMatrix_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (σ : EdgeCoordinate n → Bool) :
    spectralNorm (poolSignGraphMatrix G left right χ σ) = |rootlessSignField G D χ σ| *
      spectralNorm (poolSignGraphMatrix (G.induce D) (restrictEmbedding D left hl) (restrictEmbedding D right hr)
        (restrictedPool D χ) σ) := by
  unfold poolSignGraphMatrix
  rw [poolGraphMatrix_split G D hclosed left hl right hr χ]
  open scoped Matrix.Norms.L2Operator in
    simp only [spectralNorm_eq_l2Operator,norm_smul,Real.norm_eq_abs,rootlessSignField]

theorem expected_norm_rpow_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (p : ℝ) :
    independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool => spectralNorm (poolSignGraphMatrix G left right χ σ)^p) =
      independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool => |rootlessSignField G D χ σ|^p) *
        independentSignLaw.expect (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix (G.induce D) (restrictEmbedding D left hl) (restrictEmbedding D right hr)
            (restrictedPool D χ) σ)^p) := by
  simp_rw [spectralNorm_poolSignGraphMatrix_split G D hclosed left hl right hr χ,
    Real.mul_rpow (abs_nonneg _) (spectralNorm_nonneg _)]
  exact expect_factor_observables G D _ _ χ (fun x => |x|^p) (fun M => spectralNorm M^p)

theorem lpSize_norm_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (p : ℝ) :
    independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool => spectralNorm (poolSignGraphMatrix G left right χ σ)) p =
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool => |rootlessSignField G D χ σ|) p *
        independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
          spectralNorm (poolSignGraphMatrix (G.induce D) (restrictEmbedding D left hl) (restrictEmbedding D right hr)
            (restrictedPool D χ) σ)) p := by
  unfold FiniteLaw.lpSize
  rw [expected_norm_rpow_split G D hclosed left hl right hr χ p]
  exact Real.mul_rpow (independentSignLaw.expect_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) p))
    (independentSignLaw.expect_nonneg (fun _ => Real.rpow_nonneg (spectralNorm_nonneg _) p))

end
end GraphMatrices.GlobalFactorIndependence
