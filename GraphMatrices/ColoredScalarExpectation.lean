import GraphMatrices.ConnectedScalarLower
import GraphMatrices.ConditionalScalarMoments
import GraphMatrices.FourierColorProjection
import GraphMatrices.WalshFiniteL2

/-! Exact finite Walsh moment expansions into explicit parity counts. -/
namespace GraphMatrices.ColoredScalarExpectation

noncomputable section
open ConnectedMomentCounting ConnectedScalarMoments OccupationCreation.Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512

variable {E K A : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
  [Fintype A]

abbrev Slots (S : K → Finset E) := (i : K) × S i

def slotBlock (S : K → Finset E) (z : Slots S) : E := z.2.val

def slotFiberEquiv (S : K → Finset E) (e : E) :
    {z : Slots S // slotBlock S z = e} ≃ {i : K // e ∈ S i} where
  toFun z := ⟨z.val.1,Eq.mp (congrArg (fun a => a ∈ S z.val.1) z.property) z.val.2.property⟩
  invFun i := ⟨⟨i.val,⟨e,i.property⟩⟩,rfl⟩
  left_inv z := by
    apply Subtype.ext
    obtain ⟨⟨i,a,ha⟩,h⟩ := z
    change a = e at h
    subst a
    rfl
  right_inv i := rfl

theorem product_characters (S : K → Finset E) (σ : E → Bool) :
    (∏ i, Walsh.character (S i) σ) = ∏ z : Slots S, Walsh.sign (σ (slotBlock S z)) := by
  simp only [Slots,Fintype.prod_sigma,slotBlock,Walsh.character_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (Finset.prod_coe_sort (S i) (fun e => Walsh.sign (σ e))).symm

theorem expect_product_characters (S : K → Finset E) :
    Walsh.expectation (fun σ => ∏ i, Walsh.character (S i) σ) =
      if ∀ e, Even ((Finset.univ.filter (fun i => e ∈ S i)).card) then 1 else 0 := by
  have h := FourierColorProjection.parityProjectionCoefficient_eq (slotBlock S) (fun _ => 0)
  have hc (e : E) : FourierColorProjection.blockMultiplicity (slotBlock S) e =
      (Finset.univ.filter (fun i => e ∈ S i)).card := by
    unfold FourierColorProjection.blockMultiplicity
    rw [Fintype.card_congr (slotFiberEquiv S e)]
    exact Fintype.card_subtype _
  simp only [FourierColorProjection.parityProjectionCoefficient,pow_zero,Finset.prod_const_one,
    one_mul,Nat.add_zero,hc] at h
  simpa only [product_characters] using h

def scalar (S : A → Finset E) (σ : E → Bool) : ℝ := ∑ a, Walsh.character (S a) σ

theorem scalar_pow_expand (S : A → Finset E) (k : ℕ) (σ : E → Bool) :
    scalar S σ ^ k = ∑ f : Fin k → A, ∏ i, Walsh.character (S (f i)) σ := by
  simpa only [scalar,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin k) a => Walsh.character (S a) σ))

theorem expectation_sum {J : Type*} [Fintype J] (f : J → (E → Bool) → ℝ) :
    Walsh.expectation (fun σ => ∑ j, f j σ) = ∑ j, Walsh.expectation (f j) := by
  unfold Walsh.expectation
  rw [Finset.sum_comm,Finset.sum_div]

/-- The actual independent-sign kth moment is the number of surviving ordered lists. -/
theorem scalar_moment_eq_card (S : A → Finset E) (k : ℕ) :
    Walsh.expectation (fun σ => scalar S σ ^ k) =
      (Fintype.card {f : Fin k → A //
        ∀ e, Even ((Finset.univ.filter (fun i => e ∈ S (f i))).card)} : ℝ) := by
  simp_rw [scalar_pow_expand]
  rw [expectation_sum]
  simp_rw [expect_product_characters]
  simp [Fintype.card_subtype]

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] (n : ℕ)

def connectedScalar (incident : D → Finset C) : (Primitive incident n → Bool) → ℝ :=
  scalar (edges incident)

theorem connectedScalar_moment_eq_card (incident : D → Finset C) (q : ℕ) :
    Walsh.expectation (fun σ => connectedScalar n incident σ ^ (2*q)) =
      (Fintype.card {φ : Fin (2*q) → C → Fin n // EvenEdges incident φ} : ℝ) := by
  have h := scalar_moment_eq_card (edges (n := n) incident) (2*q)
  convert h using 1
  · rfl
  · apply congrArg (fun x : ℕ => (x : ℝ))
    exact Fintype.card_congr (Equiv.refl {φ : Fin (2*q) → C → Fin n // EvenEdges incident φ})

end
end GraphMatrices.ColoredScalarExpectation





