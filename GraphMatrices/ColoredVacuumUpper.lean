import GraphMatrices.GraphPoolWalshLift
import GraphMatrices.VacuumMomentExtraction

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open SeparatorFactorization ColorProjectionNorm OffDiagonalModel GraphWalshTransitions
open scoped Classical BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

theorem colored_lpSize_upper_from_cutoff (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (K q : ℕ) (hq : 0<q) (hn : 0<n)
    (hK : (2*q)*(2*shapeEdgeCount G)≤K)
    (hlog : Real.log (n : ℝ)≤4*q) (B p : ℝ)
    (hB : 0≤B) (hp : 0<p) (hpk : p≤4*q)
    (hbound : spectralNorm (maskMatrix
      ((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
        (fun σ => (poolSignGraphMatrix G left right χ σ).transpose))
      (fun i => i.2.card≤K) (fun j => j.2.card≤K+shapeEdgeCount G))≤B) :
    independentSignLaw.lpSize
      (fun σ : EdgeCoordinate n → Bool => spectralNorm (poolSignGraphMatrix G left right χ σ)) p ≤
      Real.exp s*B := by
  have he := funext (poolForward_walsh_expansion G left right χ)
  have hb : spectralNorm (maskMatrix
      ((Walsh.weightedONBasis (E := EdgeCoordinate n)).rectangularMulOp
        (fun σ => ∑ φ : PoolAssignment χ, Walsh.character (assignmentEdges G φ.val) σ •
          (poolBoundaryCoefficient left right χ φ).transpose))
      (fun i => i.2.card≤K) (fun j => j.2.card≤K+shapeEdgeCount G))≤B := by
    rw [←he]
    exact hbound
  have h := Walsh.lpSize_upper_from_cutoff_lift
    (fun φ : PoolAssignment χ => (poolBoundaryCoefficient left right χ φ).transpose)
    (fun φ : PoolAssignment χ => assignmentEdges G φ.val)
    (shapeEdgeCount G) K q n s hq hn
    (fun φ => assignmentEdges_card_le G φ.val) hK
    (by simp [Fintype.card_fun]) hlog B p hB hp hpk hb
  have heNorm : (fun σ : EdgeCoordinate n → Bool => spectralNorm
      (∑ φ : PoolAssignment χ, Walsh.character (assignmentEdges G φ.val) σ •
        (poolBoundaryCoefficient left right χ φ).transpose)) =
      (fun σ => spectralNorm (poolSignGraphMatrix G left right χ σ)) := by
    funext σ
    rw [←poolForward_walsh_expansion,spectralNorm_transpose]
  rw [heNorm] at h
  exact h

end
end GraphMatrices.GraphCriticalPatterns
