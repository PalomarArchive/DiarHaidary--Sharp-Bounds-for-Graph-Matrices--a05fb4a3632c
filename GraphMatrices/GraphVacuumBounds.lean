import GraphMatrices.GradedVacuumBound

namespace GraphMatrices.Walsh

noncomputable section
open scoped BigOperators symmDiff
open GradedVacuumBound
variable {E I J L : Type*} [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J]

theorem symmDiff_card_le_sum (S T : Finset E) : (S ∆ T).card ≤ S.card + T.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le S T)

theorem lift_sum_characters_banded (c : L → Matrix I J ℝ) (edges : L → Finset E)
    (d : ℕ) (hd : ∀ l, (edges l).card ≤ d) :
    Banded ((weightedONBasis (E := E)).rectangularMulOp
      (fun σ => ∑ l, character (edges l) σ • c l))
      (fun i => i.2.card) (fun j => j.2.card) d := by
  intro i j h
  rw [rectangular_lift_sum_characters] at h
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i.2 = edges l ∆ j.2 := by
    by_contra hneq
    simp [hneq] at hl
  change i.2.card ≤ j.2.card+d
  rw [heq]
  have hs := symmDiff_card_le_sum (edges l) j.2
  have he := hd l
  omega

theorem lift_sum_characters_transpose_banded (c : L → Matrix I J ℝ) (edges : L → Finset E)
    (d : ℕ) (hd : ∀ l, (edges l).card ≤ d) :
    Banded ((weightedONBasis (E := E)).rectangularMulOp
      (fun σ => ∑ l, character (edges l) σ • c l)).transpose
      (fun j => j.2.card) (fun i => i.2.card) d := by
  intro j i h
  change (weightedONBasis (E := E)).rectangularMulOp
      (fun σ => ∑ l, character (edges l) σ • c l) i j ≠ 0 at h
  rw [rectangular_lift_sum_characters] at h
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i.2 = edges l ∆ j.2 := by
    by_contra hneq
    simp [hneq] at hl
  have hj : j.2 = edges l ∆ i.2 := by rw [heq]; simp
  change j.2.card ≤ i.2.card+d
  rw [hj]
  have hs := symmDiff_card_le_sum (edges l) i.2
  have he := hd l
  omega

theorem expected_gram_trace_le_cutoff_lift (c : L → Matrix I J ℝ)
    (edges : L → Finset E) (d K q : ℕ) (hd : ∀ l, (edges l).card ≤ d)
    (hK : q*(2*d) ≤ K) :
    independentSignLaw.expect (fun σ => Matrix.trace
      (((∑ l, character (edges l) σ • c l) *
        (∑ l, character (edges l) σ • c l).transpose)^q)) ≤
      (Fintype.card I : ℝ) * (spectralNorm (maskMatrix
        ((weightedONBasis (E := E)).rectangularMulOp
          (fun σ => ∑ l, character (edges l) σ • c l))
        (fun i => i.2.card ≤ K) (fun j => j.2.card ≤ K+d)))^(2*q) := by
  rw [← rectangular_gram_vacuum_moment_independent]
  exact gram_vacuum_sum_le _ _ _ d K q
    (lift_sum_characters_banded c edges d hd)
    (lift_sum_characters_transpose_banded c edges d hd)
    (fun i => (i,∅)) (fun _ => rfl) hK

end
end GraphMatrices.Walsh

namespace GraphMatrices.GraphWalshTransitions

noncomputable section
open scoped BigOperators symmDiff Classical
open OffDiagonalModel
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

theorem expected_graph_trace_le_cutoff_lift (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (K q : ℕ)
    (hK : q*(2*shapeEdgeCount G) ≤ K) :
    independentSignLaw.expect (offDiagonalGraphMoment (n := n) G left right q) ≤
      (n : ℝ)^r * (spectralNorm (maskMatrix
        ((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
          (offDiagonalGraphMatrix (n := n) G left right))
        (fun i => i.2.card ≤ K) (fun j => j.2.card ≤ K+shapeEdgeCount G)))^(2*q) := by
  have h := Walsh.expected_gram_trace_le_cutoff_lift
    (boundaryCoefficient (n := n) left right) (assignmentEdges G)
    (shapeEdgeCount G) K q (assignmentEdges_card_le G) hK
  have heq := funext (graphMatrix_walsh_expansion (n := n) G left right)
  rw [← heq] at h
  unfold offDiagonalGraphMoment
  simpa only [← graphMatrix_walsh_expansion G left right,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using h

end
end GraphMatrices.GraphWalshTransitions
