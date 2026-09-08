import GraphMatrices.GraphCriticalPatterns
import GraphMatrices.GraphPoolAssignments

/-! Edge-coordinate compatibility between global assignments and the actual
graphs appearing in the separator register factors. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped Classical
open SeparatorFactorization ColorProjectionNorm
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem poolPair_map_scoped {B : Type*} {n : ℕ} (χ : Fin n → Option α)
    (φ : B → Fin n) (role : B → α) (hφ : ∀ x, χ (φ x) = some (role x)) (e : Sym2 B) :
    poolPair χ (e.map φ) = some (e.map role) := by
  induction e using Sym2.inductionOn with
  | _ x y => simp [hφ x, hφ y]

def partEdgeEmbedding (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) :
    (partGraph G tag k).edgeSet ↪ G.edgeSet where
  toFun d := ⟨d.val.map Subtype.val, by
    rcases d with ⟨d, hd⟩
    induction d using Sym2.inductionOn with
    | _ x y => exact hd.1⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)

@[simp] theorem partEdgeEmbedding_val (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (d : (partGraph G tag k).edgeSet) :
    (partEdgeEmbedding G tag k d).val = d.val.map Subtype.val := rfl

theorem partEdgeEmbedding_image (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) (k : Fin 4) :
    Finset.univ.image (partEdgeEmbedding G tag k) = partEdges G tag k := by
  ext e
  constructor
  · intro he
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 he
    rw [mem_partEdges]
    rcases d with ⟨d, hd⟩
    induction d using Sym2.inductionOn with
    | _ x y => exact hd.2
  · intro he
    have he' : e.val ∈ G.edgeFinset.filter (fun e => edgeClass tag e = k) :=
      Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 e.property,
        (mem_partEdges G tag k e).1 he⟩
    rw [← partGraph_edgeFinset_image G tag ha k] at he'
    obtain ⟨d, hd, hde⟩ := Finset.mem_image.1 he'
    refine Finset.mem_image.2 ⟨⟨d, SimpleGraph.mem_edgeFinset.1 hd⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext hde

def scopeEdges (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) {n : ℕ}
    (χ : Fin n → Option α) (ψ : Scope tag k → Fin n) (hψ : ScopeColored χ ψ) :
    Finset (OffDiagonalModel.EdgeCoordinate n) :=
  actualEdges (partGraph G tag k) ψ (scopeColored_injective χ tag k ψ hψ) Finset.univ

/-- Restricting a global embedding to the scope graph gives exactly its original
edges in that edge class, on the same off-diagonal coordinates. -/
theorem scopeEdges_restriction (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) (k : Fin 4) {n : ℕ} (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : PoolColored χ φ) :
    scopeEdges G tag k χ (fun x => φ x.val) (fun x => hφ x.val) =
      actualEdges G φ (PoolPrimitive.poolAllowed_injective χ φ hφ) (partEdges G tag k) := by
  rw [← partEdgeEmbedding_image G tag ha k]
  unfold scopeEdges actualEdges
  rw [Finset.image_image]
  apply Finset.image_congr
  intro d _
  apply Subtype.ext
  simp only [Function.comp_apply, embeddingEdge_val, partEdgeEmbedding_val, Sym2.map_map]

def sideEdges (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) {n : ℕ}
    (χ : Fin n → Option α) (a : PartAssignment χ tag 0) (b : PartAssignment χ tag k) :
    Finset (OffDiagonalModel.EdgeCoordinate n) :=
  scopeEdges G tag k χ (joinPoolScope χ tag k a b) (joinPoolScope_colored χ tag k a b)

theorem joinPoolParts_scope_one {n : ℕ} (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) :
    (fun x : Scope tag 1 => joinPoolParts χ tag a x.val) = joinPoolScope χ tag 1 a.1 a.2.1 := by
  funext x
  unfold joinPoolScope joinScope
  split_ifs with hx
  · exact joinPoolParts_zero χ tag a ⟨x.val, hx⟩
  · exact joinPoolParts_one χ tag a ⟨x.val, x.property.resolve_left hx⟩

theorem joinPoolParts_scope_zero {n : ℕ} (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) :
    (fun x : Scope tag 0 => joinPoolParts χ tag a x.val) = joinPoolScope χ tag 0 a.1 a.1 := by
  funext x
  have hx : tag x.val = 0 := x.property.elim id id
  simpa only [joinPoolScope, joinScope, dif_pos hx] using
    joinPoolParts_zero χ tag a ⟨x.val, hx⟩

theorem joinPoolParts_scope_two {n : ℕ} (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) :
    (fun x : Scope tag 2 => joinPoolParts χ tag a x.val) = joinPoolScope χ tag 2 a.1 a.2.2.1 := by
  funext x
  unfold joinPoolScope joinScope
  split_ifs with hx
  · exact joinPoolParts_zero χ tag a ⟨x.val, hx⟩
  · exact joinPoolParts_two χ tag a ⟨x.val, x.property.resolve_left hx⟩

theorem joinPoolParts_scope_three {n : ℕ} (χ : Fin n → Option α) (tag : α → Fin 4)
    (a : PoolParts χ tag) :
    (fun x : Scope tag 3 => joinPoolParts χ tag a x.val) = joinPoolScope χ tag 3 a.1 a.2.2.2 := by
  funext x
  unfold joinPoolScope joinScope
  split_ifs with hx
  · exact joinPoolParts_zero χ tag a ⟨x.val, hx⟩
  · exact joinPoolParts_three χ tag a ⟨x.val, x.property.resolve_left hx⟩

theorem sideEdges_one (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    {n : ℕ} (χ : Fin n → Option α) (a : PoolParts χ tag) :
    sideEdges G tag 1 χ a.1 a.2.1 =
      actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (partEdges G tag 1) := by
  rw [← scopeEdges_restriction G tag ha 1 χ _ (joinPoolParts_colored χ tag a)]
  unfold sideEdges
  congr 1
  exact (joinPoolParts_scope_one χ tag a).symm

theorem sideEdges_two (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    {n : ℕ} (χ : Fin n → Option α) (a : PoolParts χ tag) :
    sideEdges G tag 2 χ a.1 a.2.2.1 =
      actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (partEdges G tag 2) := by
  rw [← scopeEdges_restriction G tag ha 2 χ _ (joinPoolParts_colored χ tag a)]
  unfold sideEdges
  congr 1
  exact (joinPoolParts_scope_two χ tag a).symm

theorem sideEdges_zero (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    {n : ℕ} (χ : Fin n → Option α) (a : PoolParts χ tag) :
    sideEdges G tag 0 χ a.1 a.1 =
      actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (partEdges G tag 0) := by
  rw [← scopeEdges_restriction G tag ha 0 χ _ (joinPoolParts_colored χ tag a)]
  unfold sideEdges
  congr 1
  exact (joinPoolParts_scope_zero χ tag a).symm

theorem sideEdges_three (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    {n : ℕ} (χ : Fin n → Option α) (a : PoolParts χ tag) :
    sideEdges G tag 3 χ a.1 a.2.2.2 =
      actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (partEdges G tag 3) := by
  rw [← scopeEdges_restriction G tag ha 3 χ _ (joinPoolParts_colored χ tag a)]
  unfold sideEdges
  congr 1
  exact (joinPoolParts_scope_three χ tag a).symm

def middleEdges (G : SimpleGraph α) (tag : α → Fin 4) {n : ℕ}
    (χ : Fin n → Option α) (a : PartAssignment χ tag 0) (d : PartAssignment χ tag 3) :
    Finset (OffDiagonalModel.EdgeCoordinate n) :=
  sideEdges G tag 0 χ a a ∪ sideEdges G tag 3 χ a d

theorem middleEdges_tuple (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    {n : ℕ} (χ : Fin n → Option α) (a : PoolParts χ tag) :
    middleEdges G tag χ a.1 a.2.2.2 =
      actualEdges G (joinPoolParts χ tag a)
        (PoolPrimitive.poolAllowed_injective χ _ (joinPoolParts_colored χ tag a))
        (partEdges G tag 0 ∪ partEdges G tag 3) := by
  rw [middleEdges, sideEdges_zero G tag ha χ a, sideEdges_three G tag ha χ a,
    actualEdges_union]

def filterPattern {n : ℕ} (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (A : Finset (OffDiagonalModel.EdgeCoordinate n)) : Finset (OffDiagonalModel.EdgeCoordinate n) :=
  A.filter (fun e => ∃ d ∈ F, poolPair χ e.val = some d)

theorem filterPattern_union {n : ℕ} (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (A B : Finset (OffDiagonalModel.EdgeCoordinate n)) :
    filterPattern χ F (A ∪ B) = filterPattern χ F A ∪ filterPattern χ F B :=
  Finset.filter_union _ _ _

theorem filterPattern_biUnion {I : Type*} [Fintype I] {n : ℕ}
    (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (A : I → Finset (OffDiagonalModel.EdgeCoordinate n)) :
    filterPattern χ F (Finset.univ.biUnion A) =
      Finset.univ.biUnion (fun i => filterPattern χ F (A i)) := by
  ext e
  simp only [filterPattern, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  aesop

theorem filterPattern_actualEdges (G : SimpleGraph α) {n : ℕ} (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : PoolColored χ φ) (F : Finset (Sym2 α)) (A : Finset G.edgeSet) :
    filterPattern χ F (actualEdges G φ (PoolPrimitive.poolAllowed_injective χ φ hφ) A) =
      actualEdges G φ (PoolPrimitive.poolAllowed_injective χ φ hφ) (abstractPattern G F ∩ A) := by
  ext e
  simp only [filterPattern, Finset.mem_filter, actualEdges, Finset.mem_image,
    Finset.mem_inter, abstractPattern, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨d, hdA, rfl⟩, b, hbF, hb⟩
    have hp := poolPair_map_of_roleMap χ φ id hφ d.val
    rw [congrFun Sym2.map_id d.val] at hp
    rw [embeddingEdge_val, hp] at hb
    have hdb : d.val = b := Option.some_injective _ hb
    exact ⟨d, ⟨hdb.symm ▸ hbF, hdA⟩, rfl⟩
  · rintro ⟨d, ⟨hdF, hdA⟩, rfl⟩
    refine ⟨⟨d, hdA, rfl⟩, d.val, hdF, ?_⟩
    rw [embeddingEdge_val]
    have hp := poolPair_map_of_roleMap χ φ id hφ d.val
    rw [congrFun Sym2.map_id d.val] at hp
    exact hp

end
end GraphMatrices.GraphCriticalPatterns
