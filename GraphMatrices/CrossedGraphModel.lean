import GraphMatrices.GraphMatrix
import GraphMatrices.CrossedEdges
import GraphMatrices.SpectralNorm
import GraphMatrices.CrossedLowerBound
import Mathlib.Tactic

/-! The explicit five-vertex crossed shape and its generic graph-matrix model. -/

namespace GraphMatrices.CrossedGraphModel

noncomputable section
open scoped BigOperators
set_option maxHeartbeats 800000

abbrev Vertex := Option (Fin 4)

def edges : Finset (Sym2 Vertex) :=
  {s(some 0, some 2), s(some 1, some 3), s(some 0, none), s(none, some 3)}

def shape : SimpleGraph Vertex := SimpleGraph.fromEdgeSet (↑edges)

local instance : DecidableRel shape.Adj := Classical.decRel _

def leftBoundary : Fin 2 ↪ Vertex :=
  ⟨fun i => some (Fin.castAdd 2 i), by
    intro i j h
    have hv : Fin.castAdd 2 i = Fin.castAdd 2 j := Option.some.inj h
    exact Fin.ext (congrArg (fun k : Fin 4 => k.val) hv)⟩

def rightBoundary : Fin 2 ↪ Vertex :=
  ⟨fun i => some (Fin.natAdd 2 i), by
    intro i j h
    have hv := congrArg Fin.val (Option.some.inj h)
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)⟩

theorem shape_edges : shape.edgeFinset = edges := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset]
  refine Sym2.inductionOn e ?_
  intro a b
  cases a with
  | none =>
    cases b with
    | none => simp [shape, edges]
    | some b => fin_cases b <;>
        simp [shape, edges]
  | some a =>
    cases b with
    | none => fin_cases a <;>
        simp [shape, edges]
    | some b => fin_cases a <;> fin_cases b <;>
        simp [shape, edges]

def labels {n : ℕ} (a b c d e : Fin n) : Vertex → Fin n :=
  fun v => v.elim e ![a, b, c, d]

theorem sum_fixed_boundary {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ]
    (boundary : ι → τ) (f : (Option ι → τ) → ℝ) :
    (∑ φ : Option ι → τ, if (∀ i, φ (some i) = boundary i) then f φ else 0) =
      ∑ e : τ, f (fun v => v.elim e boundary) := by
  classical
  rw [Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option ι => τ))
    (fun φ => if (∀ i, φ (some i) = boundary i) then f φ else 0)
    (fun p => if p.2 = boundary then f (fun v => v.elim p.1 p.2) else 0)]
  · simp [Fintype.sum_prod_type]
  · intro φ
    simp only [Equiv.piOptionEquivProd_apply]
    have heq : (fun i => φ (some i)) = boundary ↔ ∀ i, φ (some i) = boundary i :=
      funext_iff
    have hφ : (fun v => v.elim (φ none) (fun i => φ (some i))) = φ := by
      funext v
      cases v <;> rfl
    simp only [heq, hφ]

theorem labels_injective_iff {n : ℕ} (a b c d e : Fin n) :
    Function.Injective (labels a b c d e) ↔
      CrossedEdges.BoundaryDistinct a b c d ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  change (∀ v w : Option (Fin 4), labels a b c d e v = labels a b c d e w → v = w) ↔ _
  simp [Option.forall, labels, CrossedEdges.BoundaryDistinct, Fin.forall_fin_succ]
  grind

theorem boundary_condition_iff {n : ℕ} (φ : Vertex → Fin n) (a b c d : Fin n) :
    ((∀ i, φ (leftBoundary i) = ![a, b] i) ∧
      (∀ i, φ (rightBoundary i) = ![c, d] i)) ↔
      ∀ i, φ (some i) = ![a, b, c, d] i := by
  simp [Fin.forall_fin_succ, leftBoundary, rightBoundary]
  tauto

theorem labels_weight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (a b c d e : Fin n) :
    (∏ f ∈ shape.edgeFinset, edgeWeight W hW (labels a b c d e) f) =
      W a c * W b d * (W a e * W e d) := by
  classical
  rw [shape_edges]
  simp [edges, labels]
  ring

/-- The specialized crossed matrix is exactly the generic globally injective
graph matrix for the explicit four-edge, five-vertex shape. -/
theorem graphMatrix_eq_crossed_entry {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (a b c d : Fin n) :
    graphMatrix shape leftBoundary rightBoundary W hW ![a, b] ![c, d] =
      CrossedEdges.crossedMatrix W (a, b) (c, d) := by
  classical
  unfold graphMatrix
  calc
    _ = ∑ φ : Vertex → Fin n,
        if (∀ i, φ (some i) = ![a, b, c, d] i) then
          (if Function.Injective φ then ∏ f ∈ shape.edgeFinset, edgeWeight W hW φ f
          else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro φ _
      simp only [← boundary_condition_iff]
      by_cases hi : Function.Injective φ <;> simp [hi, ite_and]
    _ = ∑ e : Fin n, if Function.Injective (labels a b c d e) then
        ∏ f ∈ shape.edgeFinset, edgeWeight W hW (labels a b c d e) f else 0 :=
      by
        convert (sum_fixed_boundary ![a, b, c, d]
          (fun φ => if Function.Injective φ then
            ∏ f ∈ shape.edgeFinset, edgeWeight W hW φ f else 0)) using 1
        · apply Finset.sum_congr rfl
          intro φ _
          split_ifs <;> rfl
        · rfl
    _ = _ := by
      simp_rw [labels_injective_iff, labels_weight]
      by_cases h : CrossedEdges.BoundaryDistinct a b c d
      · simp only [h, true_and, CrossedEdges.crossedMatrix, if_true]
        simp [CrossedEdges.interiorSum, Finset.mul_sum, mul_ite]
      · simp [h, CrossedEdges.crossedMatrix]

def boundaryEquiv {n : ℕ} : (Fin n × Fin n) ≃ (Fin 2 → Fin n) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by cases p; rfl
  right_inv f := by funext i; fin_cases i <;> rfl

theorem graphMatrix_eq_crossed {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    (graphMatrix shape leftBoundary rightBoundary W hW).submatrix
        boundaryEquiv boundaryEquiv = CrossedEdges.crossedMatrix W := by
  ext ⟨a, b⟩ ⟨c, d⟩
  exact graphMatrix_eq_crossed_entry W hW a b c d

theorem spectralNorm_submatrix_equiv {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]
    (A : Matrix m n ℝ) (e : p ≃ m) (f : q ≃ n) :
    spectralNorm (A.submatrix e f) = spectralNorm A := by
  apply le_antisymm (spectralNorm_submatrix_le A e.toEmbedding f.toEmbedding)
  have h := spectralNorm_submatrix_le (A.submatrix e f)
    e.symm.toEmbedding f.symm.toEmbedding
  simpa [Matrix.submatrix_submatrix] using h

/-- The generic and specialized crossed matrices also have exactly the same
Euclidean operator norm, since their boundary indexing differs by bijections. -/
theorem spectralNorm_generic_eq_crossed {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    spectralNorm (graphMatrix shape leftBoundary rightBoundary W hW) =
      spectralNorm (CrossedEdges.crossedMatrix W) := by
  rw [← graphMatrix_eq_crossed W hW,
    spectralNorm_submatrix_equiv _ boundaryEquiv boundaryEquiv]

/-- The corrected deterministic lower bound for the generic graph-matrix definition. -/
theorem generic_crossed_lower {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : IsSignMatrix W) (hn : 3 ≤ n) :
    ((n : ℝ) - 3) * (CrossedEdges.offDiagonalMaximum W - 2) ≤
      spectralNorm (graphMatrix shape leftBoundary rightBoundary W hW.symmetric) := by
  rw [spectralNorm_generic_eq_crossed W hW.symmetric]
  exact CrossedEdges.crossed_maximum_lower hn W hW

end
end GraphMatrices.CrossedGraphModel
