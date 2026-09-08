import GraphMatrices.GhostEmbedding
import GraphMatrices.OffDiagonalModel
import GraphMatrices.GraphWalshTransitions

/-! Actual off-diagonal edges for arbitrary disjoint role pools. -/

namespace GraphMatrices.PoolPrimitive

noncomputable section
attribute [local instance] Classical.propDecidable
open OccupationCreation OccupationCreation.Colored BoundaryCreation GhostEmbedding

variable {C : Type*} [Fintype C] [DecidableEq C]

def Good (G : SimpleGraph C) {n : ℕ} (χ : Fin n → Option C)
    (p : Primitive (graphIncident G) n) : Prop :=
  ∀ x : {x // x ∈ graphIncident G p.1}, χ (p.2 x) = some x.val

abbrev PoolAllowed {n : ℕ} (χ : Fin n → Option C) (φ : C → Fin n) : Prop :=
  ∀ x, χ (φ x) = some x

theorem poolAllowed_injective {n : ℕ} (χ : Fin n → Option C) (φ : C → Fin n)
    (hφ : PoolAllowed χ φ) : Function.Injective φ := by
  intro x y h
  apply Option.some_injective C
  rw [← hφ x, ← hφ y, h]

theorem poolAllowed_edges_good (G : SimpleGraph C) {n : ℕ} (χ : Fin n → Option C)
    (φ : C → Fin n) (hφ : PoolAllowed χ φ) :
    ∀ p ∈ edges (graphIncident G) φ, Good G χ p := by
  intro p hp
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hp
  intro x
  exact hφ x.val

theorem good_graphPrimitive_member (G : SimpleGraph C) {n : ℕ}
    (χ : Fin n → Option C) (p : Primitive (graphIncident G) n) (hp : Good G χ p)
    (x : C × Fin n) (hx : x ∈ graphPrimitive G p) : χ x.2 = some x.1 := by
  obtain ⟨hx', ha⟩ := (graphPrimitive_member G p x.1 x.2).1 hx
  rw [ha]
  exact hp ⟨x.1, hx'⟩

theorem recover_colored_edge (G : SimpleGraph C) {n : ℕ}
    (χ : Fin n → Option C) (p : Primitive (graphIncident G) n) (hp : Good G χ p) :
    ((graphPrimitive G p).map Prod.snd).map (fun i => (χ i, i)) =
      (graphPrimitive G p).map (fun x => (some x.1, x.2)) := by
  rw [Sym2.map_map]
  apply Sym2.map_congr
  intro x hx
  exact Prod.ext (good_graphPrimitive_member G χ p hp x hx) rfl

theorem good_edge_injective (G : SimpleGraph C) {n : ℕ} (χ : Fin n → Option C) :
    Function.Injective (fun p : {p // Good G χ p} => (graphPrimitive G p.val).map Prod.snd) := by
  intro p q hpq
  apply Subtype.ext
  apply graphPrimitive_injective G n
  have hrecover := congrArg (Sym2.map (fun i => (χ i, i))) hpq
  rw [recover_colored_edge G χ p.val p.property,
    recover_colored_edge G χ q.val q.property] at hrecover
  apply Sym2.map.injective (f := fun x : C × Fin n => (some x.1, x.2)) ?_ hrecover
  intro x y h
  apply Prod.ext
  · exact Option.some_injective C (congrArg Prod.fst h)
  · exact congrArg (fun z : Option C × Fin n => z.2) h

theorem good_edge_nondiagonal (G : SimpleGraph C) {n : ℕ}
    (χ : Fin n → Option C) (p : Primitive (graphIncident G) n) (hp : Good G χ p) :
    ¬ ((graphPrimitive G p).map Prod.snd).IsDiag := by
  intro hd
  have hrec : ((graphPrimitive G p).map Prod.snd).map χ = p.1.val.map some := by
    rw [← graphPrimitive_roles G p, Sym2.map_map, Sym2.map_map]
    apply Sym2.map_congr
    intro x hx
    exact good_graphPrimitive_member G χ p hp x hx
  have hd' := hd.map (f := χ)
  rw [hrec, Sym2.isDiag_map (Option.some_injective C)] at hd'
  exact G.not_isDiag_of_mem_edgeSet p.1.property hd'

/-- The primitive coordinates used by a pool-consistent assignment are an
injective family of the actual unordered off-diagonal random-sign coordinates. -/
def embedding (G : SimpleGraph C) {n : ℕ} (χ : Fin n → Option C) :
    {p // Good G χ p} ↪ OffDiagonalModel.EdgeCoordinate n where
  toFun p := ⟨(graphPrimitive G p.val).map Prod.snd,
    good_edge_nondiagonal G χ p.val p.property⟩
  inj' := by
    intro p q h
    exact good_edge_injective G χ (congrArg Subtype.val h)

theorem embedding_primitive (G : SimpleGraph C) {n : ℕ} (χ : Fin n → Option C)
    (φ : C → Fin n) (hφ : PoolAllowed χ φ) (d : G.edgeSet) :
    (embedding G χ ⟨primitive (graphIncident G) φ d,
      poolAllowed_edges_good G χ φ hφ _ (Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩)⟩).val =
      d.val.map φ := by
  change (graphPrimitive G (primitive (graphIncident G) φ d)).map Prod.snd = _
  rw [graphPrimitive_of_assignment, Sym2.map_map]
  rfl

/-- Exact agreement with the edge set used by the actual graph Walsh lift. -/
theorem realEdges_eq_assignmentEdges (G : SimpleGraph C) {n : ℕ}
    (χ : Fin n → Option C) (φ : C → Fin n) (hφ : PoolAllowed χ φ) :
    realEdges (Good G χ) (embedding G χ) (edges (graphIncident G) φ) =
      GraphWalshTransitions.assignmentEdges G φ := by
  have hinj := poolAllowed_injective χ φ hφ
  simp only [GraphWalshTransitions.assignmentEdges, dif_pos hinj,
    GraphWalshTransitions.embeddedEdges]
  ext e
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨d, _, hd⟩ := Finset.mem_image.1 (Finset.mem_subtype.1 hp)
    refine Finset.mem_map.2 ⟨d, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    rw [ColorProjectionNorm.embeddingEdge_val]
    have hp' : p.val = primitive (graphIncident G) φ d := hd.symm
    change d.val.map φ = (graphPrimitive G p.val).map Prod.snd
    rw [hp', graphPrimitive_of_assignment, Sym2.map_map]
    rfl
  · intro he
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.1 he
    have hp := poolAllowed_edges_good G χ φ hφ _
      (Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩)
    refine Finset.mem_image.2 ⟨⟨primitive (graphIncident G) φ d, hp⟩, ?_, ?_⟩
    · exact Finset.mem_subtype.2 (Finset.mem_image.2 ⟨d, Finset.mem_univ _, rfl⟩)
    · apply Subtype.ext
      exact embedding_primitive G χ φ hφ d

theorem actual_pool_sideCreator_norm_sq_le (G : SimpleGraph C) (S U : Finset C)
    (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (n : ℕ) (χ : Fin n → Option C) (K : ℕ) :
    spectralNorm (boundedRealCreator (graphIncident G) S U (Good G χ)
      (embedding G χ) (PoolAllowed χ) K) ^ 2 ≤
      (n ^ (Fintype.card C - S.card) +
        (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
          (1 + 2 * K) ^ (Fintype.card C + 1) : ℕ) := by
  exact boundedRealCreator_norm_sq_le G S U hmin hnf (Good G χ) (embedding G χ)
    (PoolAllowed χ) (poolAllowed_edges_good G χ) K

end
end GraphMatrices.PoolPrimitive
