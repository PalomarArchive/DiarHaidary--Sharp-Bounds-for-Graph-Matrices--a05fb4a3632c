import GraphMatrices.FloatingOccupationFactors
import GraphMatrices.OccupationPatternNorm

/-! The separator-internal gate and all actual floating occupation factors. -/

namespace GraphMatrices.GraphCriticalPatterns

noncomputable section
open scoped BigOperators Classical
open SeparatorFactorization ColorProjectionNorm CriticalFactorization OccupationCreation
variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

theorem partEdgeEmbedding_class (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (d : (partGraph G tag k).edgeSet) :
    edgeClass tag (partEdgeEmbedding G tag k d).val = k := by
  rcases d with ⟨d, hd⟩
  induction d using Sym2.inductionOn with
  | _ x y => exact hd.2

theorem scopeEdges_disjoint (G : SimpleGraph α) (tag : α → Fin 4) (k l : Fin 4)
    (hne : k ≠ l) (χ : Fin n → Option α)
    (φ : Scope tag k → Fin n) (hφ : ScopeColored χ φ)
    (ψ : Scope tag l → Fin n) (hψ : ScopeColored χ ψ) :
    Disjoint (scopeEdges G tag k χ φ hφ) (scopeEdges G tag l χ ψ hψ) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨d, _, hd⟩ := Finset.mem_image.1 he
  obtain ⟨f, _, hf⟩ := Finset.mem_image.1 hf
  have hv : d.val.map φ = f.val.map ψ := congrArg Subtype.val (hd.trans hf.symm)
  have hr := congrArg (poolPair χ) hv
  rw [poolPair_map_scoped χ φ Subtype.val hφ,
    poolPair_map_scoped χ ψ Subtype.val hψ] at hr
  have hc := congrArg (edgeClass tag) (Option.some_injective _ hr)
  exact hne ((partEdgeEmbedding_class G tag k d).symm.trans
    (hc.trans (partEdgeEmbedding_class G tag l f)))

theorem middle_pattern_factor (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (a : PartAssignment χ tag 0) (b : PartAssignment χ tag 3) :
    patternAtom (middleEdges G tag χ a b) (filterPattern χ F (middleEdges G tag χ a b)) =
      patternAtom (sideEdges G tag 0 χ a a) (filterPattern χ F (sideEdges G tag 0 χ a a)) *
        patternAtom (sideEdges G tag 3 χ a b) (filterPattern χ F (sideEdges G tag 3 χ a b)) := by
  unfold middleEdges
  rw [filterPattern_union]
  exact patternAtom_disjoint_factor _ _ _ _
    (scopeEdges_disjoint G tag 0 3 (by decide) χ _ (joinPoolScope_colored χ tag 0 a a)
      _ (joinPoolScope_colored χ tag 3 a b))
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

def separatorGate (G : SimpleGraph α) (U V : Finset α) (F : Finset (Sym2 α))
    (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :=
  patternAtom (sideEdges G (separatorTag G U V (signatureS G U V F)) 0 χ a a)
    (filterPattern χ F (sideEdges G (separatorTag G U V (signatureS G U V F)) 0 χ a a))

theorem separatorGate_norm_le_one (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    spectralNorm (separatorGate G U V F χ a) ≤ 1 :=
  patternAtom_norm_le_one _ _ (Finset.filter_subset _ _)

/-- Literal middle block: a norm-one root gate followed by the ordered product
of the actual connected component creators and annihilators. -/
theorem middle_sum_component_factorization (G : SimpleGraph α) (U V : Finset α)
    (F : Finset (Sym2 α)) (χ : Fin n → Option α)
    (a : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 0) :
    (∑ b : PartAssignment χ (separatorTag G U V (signatureS G U V F)) 3,
      patternAtom (middleEdges G (separatorTag G U V (signatureS G U V F)) χ a b)
        (filterPattern χ F (middleEdges G (separatorTag G U V (signatureS G U V F)) χ a b))) =
      separatorGate G U V F χ a * finiteProduct (fun C => componentFactor G U V F C χ a) := by
  simp_rw [middle_pattern_factor]
  rw [← Matrix.mul_sum, floating_pattern_sum_factorization]
  rfl

end
end GraphMatrices.GraphCriticalPatterns
