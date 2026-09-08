import GraphMatrices.SeparatorFactorization
import GraphMatrices.IndependentBlocks

/-! The three separator factors depend on disjoint actual primitive-sign blocks. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColorProjectionNorm FiniteLocalMoments OffDiagonalModel

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def primitivePart (χ : Fin n → Option α) (tag : α → Fin 4) (k : Fin 4) :
    Finset (EdgeCoordinate n) :=
  Finset.univ.filter (fun e => (poolPair χ e.val).map (edgeClass tag) = some k)

theorem primitivePart_disjoint (χ : Fin n → Option α) (tag : α → Fin 4)
    (i j : Fin 4) (hij : i ≠ j) : Disjoint (primitivePart χ tag i) (primitivePart χ tag j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  exact hij (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

theorem ScopeColored.injective {χ : Fin n → Option α} {tag : α → Fin 4} {k : Fin 4}
    {ψ : Scope tag k → Fin n} (hc : ScopeColored χ ψ) : Function.Injective ψ := by
  intro x y he
  apply Subtype.ext
  exact Option.some.inj ((hc x).symm.trans ((congrArg χ he).trans (hc y)))

theorem embeddingEdge_mem_primitivePart (G : SimpleGraph α) (tag : α → Fin 4)
    (k : Fin 4) (χ : Fin n → Option α) (ψ : Scope tag k → Fin n) (hc : ScopeColored χ ψ)
    (e : (partGraph G tag k).edgeSet) :
    embeddingEdge (partGraph G tag k) ψ hc.injective e ∈ primitivePart χ tag k := by
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    change (poolPair χ s(ψ x, ψ y)).map (edgeClass tag) = some k
    simp only [poolPair_mk, hc x, hc y, Option.bind_some, Option.map_some]
    exact congrArg some he.2

theorem part_monomial_depends (G : SimpleGraph α) (tag : α → Fin 4)
    (k : Fin 4) (χ : Fin n → Option α) (ψ : Scope tag k → Fin n) (hc : ScopeColored χ ψ) :
    DependsOn (primitivePart χ tag k) (fun σ : EdgeCoordinate n → Bool =>
      shapeMonomial (partGraph G tag k) (offDiagonalInput σ)
        (offDiagonalInput_isSignMatrix σ).symmetric ψ) := by
  intro σ τ hστ
  simp only [shapeMonomial_offDiagonal_eq _ ψ hc.injective]
  apply Finset.prod_congr rfl
  intro e _
  rw [hστ _ (embeddingEdge_mem_primitivePart G tag k χ ψ hc e)]

theorem zeroTerm_depends (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (a : Part tag 0 → Fin n) :
    DependsOn (primitivePart χ tag 0) (fun σ : EdgeCoordinate n → Bool =>
      zeroTerm G tag χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric a) := by
  intro σ τ hστ
  unfold zeroTerm
  split_ifs with hc
  · exact part_monomial_depends G tag 0 χ _ hc σ τ hστ
  · rfl

theorem sideTerm_depends {r : ℕ} (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (χ : Fin n → Option α) (row : Fin r → Fin n)
    (a : Part tag 0 → Fin n) (b : Part tag k → Fin n) :
    DependsOn (primitivePart χ tag k) (fun σ : EdgeCoordinate n → Bool =>
      sideTerm G tag k boundary hb χ (offDiagonalInput σ)
        (offDiagonalInput_isSignMatrix σ).symmetric row a b) := by
  intro σ τ hστ
  unfold sideTerm
  split_ifs with hc
  · exact part_monomial_depends G tag k χ _ hc.1 σ τ hστ
  · rfl

theorem floatingTerm_depends (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (a : Part tag 0 → Fin n) (b : Part tag 3 → Fin n) :
    DependsOn (primitivePart χ tag 3) (fun σ : EdgeCoordinate n → Bool =>
      floatingTerm G tag χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric a b) := by
  intro σ τ hστ
  unfold floatingTerm
  split_ifs with hc
  · exact part_monomial_depends G tag 3 χ _ hc σ τ hστ
  · rfl

theorem leftFactor_eq_of_signs_eq {r : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (left : Fin r ↪ α) (hl : ∀ i, tag (left i) = 0 ∨ tag (left i) = 1)
    (χ : Fin n → Option α) (σ τ : EdgeCoordinate n → Bool)
    (h : ∀ e ∈ primitivePart χ tag 1, σ e = τ e) :
    leftFactor G tag left hl χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric =
      leftFactor G tag left hl χ (offDiagonalInput τ) (offDiagonalInput_isSignMatrix τ).symmetric := by
  ext row a
  apply Finset.sum_congr rfl
  intro b _
  exact sideTerm_depends G tag 1 left hl χ row a b σ τ h

theorem rightFactor_eq_of_signs_eq {s : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (right : Fin s ↪ α) (hr : ∀ i, tag (right i) = 0 ∨ tag (right i) = 2)
    (χ : Fin n → Option α) (σ τ : EdgeCoordinate n → Bool)
    (h : ∀ e ∈ primitivePart χ tag 2, σ e = τ e) :
    rightFactor G tag right hr χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric =
      rightFactor G tag right hr χ (offDiagonalInput τ) (offDiagonalInput_isSignMatrix τ).symmetric := by
  ext a col
  apply Finset.sum_congr rfl
  intro b _
  exact sideTerm_depends G tag 2 right hr χ col a b σ τ h

theorem diagonalFactor_eq_of_signs_eq (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (σ τ : EdgeCoordinate n → Bool)
    (h : ∀ e ∈ primitivePart χ tag 0 ∪ primitivePart χ tag 3, σ e = τ e) :
    diagonalFactor G tag χ (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric =
      diagonalFactor G tag χ (offDiagonalInput τ) (offDiagonalInput_isSignMatrix τ).symmetric := by
  funext a
  unfold diagonalFactor
  apply congrArg₂ (· * ·)
  · exact zeroTerm_depends G tag χ a σ τ (fun e he => h e (Finset.mem_union_left _ he))
  · apply Finset.sum_congr rfl
    intro b _
    exact floatingTerm_depends G tag χ a b σ τ (fun e he => h e (Finset.mem_union_right _ he))

end
end GraphMatrices.SeparatorFactorization
