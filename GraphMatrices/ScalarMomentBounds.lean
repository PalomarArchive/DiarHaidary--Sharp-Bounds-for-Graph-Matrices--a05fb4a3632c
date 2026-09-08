import GraphMatrices.ColoredScalarExpectation

namespace GraphMatrices.ScalarMomentBounds
noncomputable section
open ConnectedMomentCounting ConnectedScalarMoments ConditionalScalarMoments
open OccupationCreation.Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {C D K : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype K] [LinearOrder K] {n : ℕ}

/-- Finite homogeneous geometric polynomial used in all defect sums. -/
def defectSeries (B n t : ℕ) : ℕ := ∑ d ∈ Finset.range (t+1), B^d*n^(t-d)

abbrev Surviving (incident : D → Finset C) (n : ℕ) :=
  {φ : K → C → Fin n // EvenEdges incident φ}

def survivingDefectEquiv (incident : D → Finset C) (q : ℕ) :
    Surviving (K := K) incident n ≃
      ((d : Fin (Fintype.card C*q+1)) × DefectAssignments (K := K) incident q d.val n) where
  toFun a := ⟨⟨defect q a.val,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,⟨a.val,a.property,rfl⟩⟩
  invFun a := ⟨a.2.val,a.2.property.1⟩
  left_inv a := rfl
  right_inv a := by
    obtain ⟨⟨d,hd⟩,φ,hφ,heq⟩ := a
    dsimp
    change defect q φ = d at heq
    subst d
    rfl

theorem card_surviving_eq_sum (incident : D → Finset C) (q : ℕ) :
    Fintype.card (Surviving (K := K) incident n) =
      ∑ d : Fin (Fintype.card C*q+1), Fintype.card (DefectAssignments (K := K) incident q d.val n) := by
  rw [Fintype.card_congr (survivingDefectEquiv incident q)]
  exact Fintype.card_sigma

theorem card_surviving_le_series [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q : ℕ) (hK : Fintype.card K = 2*q) :
    Fintype.card (Surviving (K := K) incident n) ≤
      pairingNumber q * defectSeries ((2*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*q) := by
  rw [card_surviving_eq_sum incident q]
  have hcount (d : ℕ) : Fintype.card (DefectAssignments (K := K) incident q d n) ≤
      pairingNumber q * ((2*q+1)^(6*Fintype.card C+8))^d * n^(Fintype.card C*q-d) := by
    by_cases hd : d=0
    · subst d
      simpa using card_defectAssignments_zero_le incident hincident hconnected q hK
    · simpa only [←pow_mul] using card_defectAssignments_le incident hincident hconnected q d (by omega) hK
  calc
    _ ≤ ∑ d : Fin (Fintype.card C*q+1),
        pairingNumber q * ((2*q+1)^(6*Fintype.card C+8))^d.val * n^(Fintype.card C*q-d.val) :=
      Finset.sum_le_sum (fun d _ => hcount d.val)
    _ = _ := by
      simp only [defectSeries,Finset.mul_sum,mul_assoc]
      exact Fin.sum_univ_eq_sum_range (fun d : ℕ => pairingNumber q *
        (((2*q+1)^(6*Fintype.card C+8))^d * n^(Fintype.card C*q-d))) _

theorem card_surviving_ge_baseline [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (q : ℕ) (hK : Fintype.card K = 2*q) :
    pairingNumber q*(n.descFactorial q)^Fintype.card C ≤
      Fintype.card (Surviving (K := K) incident n) := by
  apply (ConnectedScalarLower.card_defectAssignments_zero_ge incident hincident q hK).trans
  exact Fintype.card_le_of_injective
    (fun a : DefectAssignments (K := K) incident q 0 n => (⟨a.val,a.property.1⟩ : Surviving incident n))
    (fun a b h => Subtype.ext (congrArg (fun z : Surviving (K := K) incident n => z.val) h))

/-- Actual connected scalar moments are bounded above by the explicit finite defect sum. -/
theorem connectedScalar_moment_le_series [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident) (q : ℕ) :
    Walsh.expectation (fun σ => ColoredScalarExpectation.connectedScalar n incident σ ^ (2*q)) ≤
      (pairingNumber q * defectSeries ((2*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*q) : ℕ) := by
  rw [ColoredScalarExpectation.connectedScalar_moment_eq_card]
  have h := card_surviving_le_series (K := Fin (2*q)) (n := n) incident hincident hconnected q (by simp)
  apply Nat.cast_le.mpr
  convert h using 1
  exact congrArg (@Fintype.card {φ : Fin (2*q) → C → Fin n // EvenEdges incident φ}) (Subsingleton.elim _ _)

/-- The corresponding actual scalar moment includes the entire Gaussian baseline. -/
theorem connectedScalar_moment_ge_baseline [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (q : ℕ) :
    (pairingNumber q*(n.descFactorial q)^Fintype.card C : ℕ) ≤
      Walsh.expectation (fun σ => ColoredScalarExpectation.connectedScalar n incident σ ^ (2*q)) := by
  rw [ColoredScalarExpectation.connectedScalar_moment_eq_card]
  have h := card_surviving_ge_baseline (K := Fin (2*q)) (n := n) incident hincident q (by simp)
  apply Nat.cast_le.mpr
  convert h using 1
  exact congrArg (@Fintype.card {φ : Fin (2*q) → C → Fin n // EvenEdges incident φ}) (Subsingleton.elim _ _)

end
end GraphMatrices.ScalarMomentBounds




