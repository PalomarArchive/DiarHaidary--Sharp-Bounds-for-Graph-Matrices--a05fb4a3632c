import GraphMatrices.SeparatorSideIso
import GraphMatrices.CriticalFactorization
import GraphMatrices.PoolPrimitive

/-! Actual edge partitions of critical occupation patterns. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open SeparatorFactorization ColorProjectionNorm PoolPrimitive CriticalFactorization

variable {α : Type*} [Fintype α] [DecidableEq α]

def partEdges (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => edgeClass tag e.val = k)

@[simp] theorem mem_partEdges (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (e : G.edgeSet) : e ∈ partEdges G tag k ↔ edgeClass tag e.val = k := by
  simp [partEdges]

theorem partEdges_disjoint (G : SimpleGraph α) (tag : α → Fin 4) {j k : Fin 4}
    (hjk : j ≠ k) : Disjoint (partEdges G tag j) (partEdges G tag k) := by
  rw [Finset.disjoint_left]
  intro e he hf
  exact hjk ((mem_partEdges G tag j e).1 he |>.symm.trans ((mem_partEdges G tag k e).1 hf))

def actualEdges (G : SimpleGraph α) {n : ℕ} (φ : α → Fin n)
    (hφ : Function.Injective φ) (A : Finset G.edgeSet) : Finset (OffDiagonalModel.EdgeCoordinate n) :=
  A.image (embeddingEdge G φ hφ)

theorem actualEdges_disjoint (G : SimpleGraph α) {n : ℕ} (χ : Fin n → Option α)
    (φ ψ : α → Fin n) (hφ : PoolAllowed χ φ) (hψ : PoolAllowed χ ψ)
    (A B : Finset G.edgeSet) (hAB : Disjoint A B) :
    Disjoint (actualEdges G φ (poolAllowed_injective χ φ hφ) A)
      (actualEdges G ψ (poolAllowed_injective χ ψ hψ) B) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  obtain ⟨a, ha, hea⟩ := Finset.mem_image.1 heA
  obtain ⟨b, hb, heb⟩ := Finset.mem_image.1 heB
  have heq : a.val.map φ = b.val.map ψ := congrArg Subtype.val (hea.trans heb.symm)
  have hp := congrArg (poolPair χ) heq
  rw [poolPair_map_of_roleMap χ φ id hφ a.val,
    poolPair_map_of_roleMap χ ψ id hψ b.val] at hp
  have hab : a = b := Subtype.ext (by simpa using Option.some_injective _ hp)
  exact Finset.disjoint_left.1 hAB ha (hab.symm ▸ hb)

theorem actualEdges_union (G : SimpleGraph α) {n : ℕ} (φ : α → Fin n)
    (hφ : Function.Injective φ) (A B : Finset G.edgeSet) :
    actualEdges G φ hφ (A ∪ B) = actualEdges G φ hφ A ∪ actualEdges G φ hφ B :=
  Finset.image_union _ _

theorem actualEdges_inter (G : SimpleGraph α) {n : ℕ} (φ : α → Fin n)
    (hφ : Function.Injective φ) (A B : Finset G.edgeSet) :
    actualEdges G φ hφ (A ∩ B) = actualEdges G φ hφ A ∩ actualEdges G φ hφ B :=
  Finset.image_inter A B (embeddingEdge G φ hφ).injective

theorem actualEdges_univ (G : SimpleGraph α) {n : ℕ} (φ : α → Fin n)
    (hφ : Function.Injective φ) :
    actualEdges G φ hφ Finset.univ = GraphWalshTransitions.assignmentEdges G φ := by
  simp only [actualEdges, GraphWalshTransitions.assignmentEdges, dif_pos hφ,
    GraphWalshTransitions.embeddedEdges, Finset.map_eq_image]

theorem partEdges_partition (G : SimpleGraph α) (tag : α → Fin 4) :
    partEdges G tag 1 ∪ (partEdges G tag 0 ∪ partEdges G tag 3) ∪ partEdges G tag 2 =
      Finset.univ := by
  ext e
  simp only [Finset.mem_union, mem_partEdges, Finset.mem_univ, iff_true]
  have h := (edgeClass tag e.val).isLt
  omega

theorem signature_left_edge_occupied (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (e : G.edgeSet)
    (he : e ∈ partEdges G (separatorTag G U V (signatureS G U V F)) 1) : e.val ∈ F := by
  have hc := (mem_partEdges _ _ _ _).1 he
  rcases e with ⟨e, heG⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : G.Adj x y := heG
    change max (separatorTag G U V (signatureS G U V F) x)
      (separatorTag G U V (signatureS G U V F) y) = 1 at hc
    rw [max_def] at hc
    split_ifs at hc
    · have hy := signature_leftInterior_subset_R G U V F (separatorTag_one y |>.1 hc)
      simpa [Sym2.eq_swap] using ((mem_signatureR G V F y).1 hy).2 x hadj.symm
    · have hx := signature_leftInterior_subset_R G U V F (separatorTag_one x |>.1 hc)
      exact ((mem_signatureR G V F x).1 hx).2 y hadj

theorem signature_right_edge_unoccupied (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (e : G.edgeSet)
    (he : e ∈ partEdges G (separatorTag G U V (signatureS G U V F)) 2) : e.val ∉ F := by
  have hc := (mem_partEdges _ _ _ _).1 he
  rcases e with ⟨e, heG⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hadj : G.Adj x y := heG
    change max (separatorTag G U V (signatureS G U V F) x)
      (separatorTag G U V (signatureS G U V F) y) = 2 at hc
    rw [max_def] at hc
    split_ifs at hc
    · have hy := signature_rightInterior_subset_Z G U V F
        ((separatorTag_two (signature_separator G U V F) y).1 hc)
      simpa [Sym2.eq_swap] using ((mem_signatureZ G U F y).1 hy).2 x hadj.symm
    · have hx := signature_rightInterior_subset_Z G U V F
        ((separatorTag_two (signature_separator G U V F) x).1 hc)
      exact ((mem_signatureZ G U F x).1 hx).2 y hadj

def abstractPattern (G : SimpleGraph α) (F : Finset (Sym2 α)) : Finset G.edgeSet :=
  Finset.univ.filter (fun e => e.val ∈ F)

theorem signature_abstractPattern_decomposition (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) :
    abstractPattern G F =
      partEdges G (separatorTag G U V (signatureS G U V F)) 1 ∪
        (abstractPattern G F ∩
          (partEdges G (separatorTag G U V (signatureS G U V F)) 0 ∪
            partEdges G (separatorTag G U V (signatureS G U V F)) 3)) := by
  ext e
  simp only [abstractPattern, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_inter, mem_partEdges]
  have hc := (edgeClass (separatorTag G U V (signatureS G U V F)) e.val).isLt
  have hL := signature_left_edge_occupied G U V F e
  have hR := signature_right_edge_unoccupied G U V F e
  simp only [mem_partEdges] at hL hR
  constructor
  · intro heF
    by_cases heL : edgeClass (separatorTag G U V (signatureS G U V F)) e.val = 1
    · exact Or.inl heL
    · exact Or.inr ⟨heF, by have hne := mt hR (not_not.2 heF); omega⟩
  · rintro (heL | ⟨heF, _⟩)
    · exact hL heL
    · exact heF

/-- Exact critical factorization for each actual globally injective embedding.
The statement does not assume its desired factorization or any norm bound. -/
theorem signature_atom_factor (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) {n : ℕ} (φ : α → Fin n) (hφ : Function.Injective φ) :
    let tag := separatorTag G U V (signatureS G U V F)
    let L := actualEdges G φ hφ (partEdges G tag 1)
    let M := actualEdges G φ hφ (partEdges G tag 0 ∪ partEdges G tag 3)
    let R := actualEdges G φ hφ (partEdges G tag 2)
    let F' := actualEdges G φ hφ (abstractPattern G F)
    OccupationCreation.creationAtom R * patternAtom M (F' ∩ M) *
        OccupationCreation.annihilationAtom L =
      patternAtom (GraphWalshTransitions.assignmentEdges G φ) F' := by
  dsimp only
  let tag := separatorTag G U V (signatureS G U V F)
  let A := partEdges G tag 1
  let B := partEdges G tag 0 ∪ partEdges G tag 3
  let C := partEdges G tag 2
  have hAB : Disjoint A B := Finset.disjoint_union_right.2
    ⟨partEdges_disjoint G tag (by decide), partEdges_disjoint G tag (by decide)⟩
  have hAC : Disjoint A C := partEdges_disjoint G tag (by decide)
  have hBC : Disjoint B C := Finset.disjoint_union_left.2
    ⟨partEdges_disjoint G tag (by decide), partEdges_disjoint G tag (by decide)⟩
  have hdis (X Y : Finset G.edgeSet) (hXY : Disjoint X Y) :
      Disjoint (actualEdges G φ hφ X) (actualEdges G φ hφ Y) :=
    (Finset.disjoint_image (embeddingEdge G φ hφ).injective).2 hXY
  rw [critical_atom_factor _ _ _ _ (hdis A B hAB) (hdis A C hAC) (hdis B C hBC)
    Finset.inter_subset_right]
  have hall : actualEdges G φ hφ A ∪ actualEdges G φ hφ B ∪ actualEdges G φ hφ C =
      GraphWalshTransitions.assignmentEdges G φ := by
    rw [← actualEdges_union, ← actualEdges_union]
    rw [show A ∪ B ∪ C = Finset.univ from partEdges_partition G tag, actualEdges_univ]
  have hocc : actualEdges G φ hφ A ∪
      (actualEdges G φ hφ (abstractPattern G F) ∩ actualEdges G φ hφ B) =
        actualEdges G φ hφ (abstractPattern G F) := by
    rw [← actualEdges_inter, ← actualEdges_union]
    exact congrArg (actualEdges G φ hφ) (signature_abstractPattern_decomposition G U V F).symm
  rw [hall, hocc]

end
end GraphMatrices.GraphCriticalPatterns
