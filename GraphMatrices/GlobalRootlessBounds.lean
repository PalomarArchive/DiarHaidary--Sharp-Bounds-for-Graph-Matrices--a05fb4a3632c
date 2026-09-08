import GraphMatrices.GlobalColoredFactorization
import GraphMatrices.UnrootedPoolUpper

/-! Quantitative bounds for the literal boundary-free complement factor. -/
namespace GraphMatrices.GlobalColoredFactorization
noncomputable section
open GlobalComponentReduction ColorProjectionNorm UnrootedPoolScalar
open OffDiagonalModel BoundaryCreation ColoredSecondMoment
open scoped BigOperators Classical
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}

theorem restrictedPool_size (D : Set α) (χ : Fin n → Option α) (x : D) :
    poolSize (restrictedPool D χ) x=poolSize χ x.val := by
  unfold poolSize
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,restrictedPool_eq_some]

theorem restrictedPool_equal (D : Set α) (χ : Fin n → Option α) (hm : ∀x,poolSize χ x=m) :
    ∀x,poolSize (restrictedPool D χ) x=m := fun x => (restrictedPool_size D χ x).trans (hm x.val)

theorem rootlessField_eq_poolScalar (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (σ : EdgeCoordinate n → Bool) :
    rootlessField G D χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric =
      poolScalar (G.induce Dᶜ) (restrictedPool Dᶜ χ) σ := by
  unfold rootlessField poolScalar PoolColored
  simp only [restrictedPool_eq_some]

theorem complement_nonisolated {G : SimpleGraph α} {U V : Finset α} (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (hU : ∀x∈U,x∈D) (hV : ∀x∈V,x∈D) (hno : NoIsolatedInterior G U V)
    (x : ↥(Dᶜ)) : ∃y : ↥(Dᶜ),(G.induce Dᶜ).Adj x y := by
  have hxU : x.val∉U := fun h => x.property (hU x.val h)
  have hxV : x.val∉V := fun h => x.property (hV x.val h)
  obtain ⟨y,hxy⟩ := hno x.val hxU hxV
  have hy : y∉D := fun h => x.property (hclosed hxy.symm h)
  exact ⟨⟨y,hy⟩,hxy⟩

theorem complement_covered {G : SimpleGraph α} {U V : Finset α} (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (hU : ∀x∈U,x∈D) (hV : ∀x∈V,x∈D) (hno : NoIsolatedInterior G U V) :
    ∀x,∃d,x∈graphIncident (G.induce Dᶜ) d := by
  intro x
  obtain ⟨y,hxy⟩ := complement_nonisolated D hclosed hU hV hno x
  obtain ⟨d,hxd,_⟩ := graphIncident_represents (G.induce Dᶜ) x y hxy
  exact ⟨d,hxd⟩

theorem rootlessField_lp_upper {G : SimpleGraph α} {U V : Finset α} (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (hU : ∀x∈U,x∈D) (hV : ∀x∈V,x∈D) (hno : NoIsolatedInterior G U V)
    (χ : Fin n → Option α) (hn : 0<n) (q : ℕ) (hq : 0<q) (p : ℝ) (hp : 0<p) (hqp : p≤2*q) :
    independentSignLaw.lpSize
      (fun σ => |rootlessField G D χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric|) p ≤
        UnrootedScalarMoments.fixedMomentConstant (Fintype.card ↥(Dᶜ)) q ^ (1/((2*q : ℕ) : ℝ))*
          (n : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2) := by
  simp_rw [rootlessField_eq_poolScalar]
  convert! poolScalar_lp_upper (G.induce Dᶜ) (complement_covered D hclosed hU hV hno)
    (restrictedPool Dᶜ χ) hn q hq p hp hqp using 1 <;> congr!

theorem rootlessField_expect (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (hm : ∀x,poolSize χ x=m) (f : ℝ → ℝ) :
    independentSignLaw.expect
      (fun σ => f (rootlessField G D χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric)) =
      independentSignLaw.expect (fun τ => f (ColoredScalarExpectation.connectedScalar m (graphIncident (G.induce Dᶜ)) τ)) := by
  simp_rw [rootlessField_eq_poolScalar]
  convert! poolScalar_expect (G.induce Dᶜ) (restrictedPool Dᶜ χ) (restrictedPool_equal Dᶜ χ hm) f using 1 <;> congr!

theorem rootlessField_lp_lower {G : SimpleGraph α} {U V : Finset α} (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (hU : ∀x∈U,x∈D) (hV : ∀x∈V,x∈D) (hno : NoIsolatedInterior G U V)
    (χ : Fin n → Option α) (hm : ∀x,poolSize χ x=m) (hm0 : 0<m) (p : ℝ) (hp : 0<p) :
    (Real.sqrt (1/2 : ℝ)*(1/(4*UnrootedScalarMoments.fixedMomentConstant (Fintype.card ↥(Dᶜ)) 2))^(1/p))*
        (m : ℝ)^((Fintype.card ↥(Dᶜ) : ℝ)/2) ≤
      independentSignLaw.lpSize
        (fun σ => |rootlessField G D χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric|) p := by
  have he := rootlessField_expect G D χ hm (fun x => |x|^p)
  unfold FiniteLaw.lpSize
  rw [he]
  exact UnrootedScalarMoments.scalar_lp_lower (graphIncident (G.induce Dᶜ))
    (complement_covered D hclosed hU hV hno) m hm0 p hp

theorem core_polynomialExponent_add_complement {G : SimpleGraph α} {U V : Finset α}
    (hno : NoIsolatedInterior G U V) :
    polynomialExponent (coreGraph G U V) (coreBoundary G U V U) (coreBoundary G U V V) +
      (Fintype.card {x : α // x∉coreVertices G U V} : ℝ)/2 = polynomialExponent G U V := by
  have hi0 := (isolatedInteriorCount_eq_zero_iff G U V).mpr hno
  have hic := isolatedInteriorCount_eq_zero_of_boundaryCore (core_is_boundaryCore G U V)
  have hcard : Fintype.card ↑{x : α | x∈coreVertices G U V} +
      Fintype.card {x : α // x∉coreVertices G U V}=Fintype.card α := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun x : α => x∈coreVertices G U V))
    rw [Fintype.card_sum] at h
    convert! h using 1
  unfold polynomialExponent
  rw [hi0,hic,minimumSeparatorSize_core]
  have hc : (Fintype.card ↑{x : α | x∈coreVertices G U V} : ℝ) +
      Fintype.card {x : α // x∉coreVertices G U V}=Fintype.card α := by exact_mod_cast hcard
  push_cast
  linarith

end
end GraphMatrices.GlobalColoredFactorization
