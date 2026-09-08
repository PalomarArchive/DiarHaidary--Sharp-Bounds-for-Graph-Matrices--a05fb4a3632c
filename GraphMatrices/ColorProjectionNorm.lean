import GraphMatrices.FourierColorProjection
import GraphMatrices.OffDiagonalModel
import GraphMatrices.PartialBlockParity
import GraphMatrices.MatrixAverageContraction
import GraphMatrices.MatrixMask

/-! Exact fixed-pool graph-monomial orbit identities used in the Fourier lower projection. -/

open scoped BigOperators Classical

namespace GraphMatrices.ColorProjectionNorm

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

def boundarySet (left : Fin r ↪ α) (right : Fin s ↪ α) : Set α :=
  Set.range left ∪ Set.range right

def Compatible (left : Fin r ↪ α) (right : Fin s ↪ α)
    (row : Fin r → Fin n) (col : Fin s → Fin n) (φ : α → Fin n) : Prop :=
  Function.Injective φ ∧ (∀ i, φ (left i) = row i) ∧ (∀ j, φ (right j) = col j)

/-- `none` means an ambient label lies in no role pool. -/
def PoolColored (χ : Fin n → Option α) (φ : α → Fin n) : Prop :=
  ∀ x, χ (φ x) = some x

def HasRoleMap (χ : Fin n → Option α) (φ : α → Fin n) (f : α → α) : Prop :=
  ∀ x, χ (φ x) = some (f x)

def shapeMonomial (G : SimpleGraph α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (φ : α → Fin n) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset, edgeWeight W hW φ e

def poolGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) : Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ := by
  classical
  exact fun row col => ∑ φ : α → Fin n,
    if Compatible left right row col φ ∧ PoolColored χ φ
    then shapeMonomial G W hW φ else 0

theorem automorphism_edgeFinset_image (G : SimpleGraph α) (f : G ≃g G) :
    G.edgeFinset.image (Sym2.map f) = G.edgeFinset := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr
      (f.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp hd))
  · intro he
    refine Finset.mem_image.mpr ⟨Sym2.map f.symm e, ?_, ?_⟩
    · exact SimpleGraph.mem_edgeFinset.mpr
        (f.symm.map_mem_edgeSet_iff.mpr (SimpleGraph.mem_edgeFinset.mp he))
    · induction e using Sym2.inductionOn with
      | _ a b => simp

theorem shapeMonomial_comp_automorphism (G : SimpleGraph α) (f : G ≃g G)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (φ : α → Fin n) : shapeMonomial G W hW (φ ∘ f) = shapeMonomial G W hW φ := by
  classical
  have hw (e : Sym2 α) :
      edgeWeight W hW (φ ∘ f) e = edgeWeight W hW φ (Sym2.map f e) := by
    induction e using Sym2.inductionOn with
    | _ a b => simp [Function.comp_apply]
  unfold shapeMonomial
  simp_rw [hw]
  rw [← Finset.prod_image (f := edgeWeight W hW φ)
    (s := G.edgeFinset) (Sym2.map.injective f.injective).injOn]
  rw [automorphism_edgeFinset_image]

/-- Reindex all ambient assignments by a permutation of the abstract roles. -/
def precomposeEquiv (f : α ≃ α) : (α → Fin n) ≃ (α → Fin n) where
  toFun φ := φ ∘ f
  invFun φ := φ ∘ f.symm
  left_inv φ := by ext x; simp
  right_inv φ := by ext x; simp

theorem compatible_comp_automorphism (G : SimpleGraph α) (f : G ≃g G)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hfixed : ∀ x ∈ boundarySet left right, f x = x)
    (row : Fin r → Fin n) (col : Fin s → Fin n) (φ : α → Fin n) :
    Compatible left right row col (φ ∘ f) ↔ Compatible left right row col φ := by
  have hl (i : Fin r) : f (left i) = left i := hfixed _ (Or.inl ⟨i, rfl⟩)
  have hr (j : Fin s) : f (right j) = right j := hfixed _ (Or.inr ⟨j, rfl⟩)
  constructor
  · rintro ⟨hi, hl', hr'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      have hx : (φ ∘ f) (f.symm x) = (φ ∘ f) (f.symm y) := by simpa using hxy
      simpa using congrArg f (hi hx)
    · simpa [Function.comp_apply, hl] using hl'
    · simpa [Function.comp_apply, hr] using hr'
  · rintro ⟨hi, hl', hr'⟩
    exact ⟨hi.comp f.injective, by simpa [Function.comp_apply, hl] using hl',
      by simpa [Function.comp_apply, hr] using hr'⟩

theorem hasRoleMap_comp_automorphism (G : SimpleGraph α) (f : G ≃g G)
    (χ : Fin n → Option α) (φ : α → Fin n) :
    HasRoleMap χ (φ ∘ f) f ↔ PoolColored χ φ := by
  constructor
  · intro h x
    simpa [Function.comp_apply] using h (f.symm x)
  · intro h x
    exact h (f x)

/-- Each boundary-fixing automorphism contributes one complete colored graph matrix. -/
theorem automorphism_fiber_sum (G : SimpleGraph α) (f : G ≃g G)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hfixed : ∀ x ∈ boundarySet left right, f x = x)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) :
    (∑ φ : α → Fin n, if Compatible left right row col φ ∧ HasRoleMap χ φ f
      then shapeMonomial G W hW φ else 0) = poolGraphMatrix G left right χ W hW row col := by
  classical
  have hsum := (precomposeEquiv (n := n) f.toEquiv).sum_comp
    (fun φ => if Compatible left right row col φ ∧ HasRoleMap χ φ f
      then shapeMonomial G W hW φ else 0)
  rw [← hsum]
  unfold poolGraphMatrix
  apply Finset.sum_congr rfl
  intro φ _
  change (if Compatible left right row col (φ ∘ f) ∧ HasRoleMap χ (φ ∘ f) f
    then shapeMonomial G W hW (φ ∘ f) else 0) = _
  rw [compatible_comp_automorphism G f left right hfixed,
    hasRoleMap_comp_automorphism, shapeMonomial_comp_automorphism]

open FourierColorProjection

theorem hasRoleMap_unique (G : SimpleGraph α) (boundary : Set α)
    (χ : Fin n → Option α) (φ : α → Fin n)
    (f g : SurvivingRoleMap G boundary)
    (hf : HasRoleMap χ φ f.toFun) (hg : HasRoleMap χ φ g.toFun) : f = g := by
  apply SurvivingRoleMap.ext
  funext x
  exact Option.some.inj ((hf x).symm.trans (hg x))

/-- The entire surviving role-map sum has exactly the asserted automorphism multiplicity. -/
theorem survivor_orbit_sum (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) :
    (∑ f : SurvivingRoleMap G (boundarySet left right),
      ∑ φ : α → Fin n, if Compatible left right row col φ ∧ HasRoleMap χ φ f.toFun
        then shapeMonomial G W hW φ else 0) =
      (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) *
        poolGraphMatrix G left right χ W hW row col := by
  have hfiber (f : SurvivingRoleMap G (boundarySet left right)) :
      (∑ φ : α → Fin n, if Compatible left right row col φ ∧ HasRoleMap χ φ f.toFun
        then shapeMonomial G W hW φ else 0) = poolGraphMatrix G left right χ W hW row col :=
    automorphism_fiber_sum G (roleMapAutomorphism G _ hcovered f) left right
      (roleMapAutomorphism_fixed G _ hcovered f) χ W hW row col
  simp_rw [hfiber]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (survivingRoleMapEquiv G _ hcovered)]

/-- Pool membership of an unordered ambient pair, before checking it is a shape edge. -/
def poolPair (χ : Fin n → Option α) : Sym2 (Fin n) → Option (Sym2 α) :=
  Sym2.lift ⟨fun i j => (χ i).bind (fun a => (χ j).map (fun b => s(a, b))), by
    intro i j
    cases hi : χ i <;> cases hj : χ j <;> simp [hi, hj, Sym2.eq_swap]⟩

@[simp] theorem poolPair_mk (χ : Fin n → Option α) (i j : Fin n) :
    poolPair χ s(i, j) = (χ i).bind (fun a => (χ j).map (fun b => s(a, b))) := rfl

/-- Each allowed primitive edge has exactly one abstract role-edge block. -/
def edgeBlock (G : SimpleGraph α) (χ : Fin n → Option α)
    (e : OffDiagonalModel.EdgeCoordinate n) : Option G.edgeSet :=
  (poolPair χ e.val).bind (fun b => if hb : b ∈ G.edgeSet then some ⟨b, hb⟩ else none)

/-- An injective graph embedding induces an injection of its abstract edges into primitive signs. -/
def embeddingEdge (G : SimpleGraph α) (φ : α → Fin n) (hφ : Function.Injective φ) :
    G.edgeSet ↪ OffDiagonalModel.EdgeCoordinate n where
  toFun e := ⟨Sym2.map φ e.val,
    fun h => G.not_isDiag_of_mem_edgeSet e.property ((Sym2.isDiag_map hφ).mp h)⟩
  inj' e d h := Subtype.ext ((Sym2.map.injective hφ) (congrArg Subtype.val h))

@[simp] theorem embeddingEdge_val (G : SimpleGraph α) (φ : α → Fin n)
    (hφ : Function.Injective φ) (e : G.edgeSet) :
    (embeddingEdge G φ hφ e).val = Sym2.map φ e.val := rfl

theorem poolPair_mk_eq_some_iff (χ : Fin n → Option α) (i j : Fin n) (e : Sym2 α) :
    poolPair χ s(i, j) = some e ↔
      ∃ x y, χ i = some x ∧ χ j = some y ∧ s(x, y) = e := by
  cases hi : χ i <;> cases hj : χ j <;> simp [poolPair_mk, hi, hj]

theorem edgeBlock_eq_some_iff (G : SimpleGraph α) (χ : Fin n → Option α)
    (e : OffDiagonalModel.EdgeCoordinate n) (b : G.edgeSet) :
    edgeBlock G χ e = some b ↔ poolPair χ e.val = some b.val := by
  cases h : poolPair χ e.val with
  | none => simp [edgeBlock, h]
  | some v =>
    by_cases hv : v ∈ G.edgeSet
    · simp only [edgeBlock, h, Option.bind_some, dif_pos hv, Option.some.injEq]
      exact Subtype.ext_iff
    · have hne : v ≠ b.val := by
        intro heq
        subst v
        exact hv b.property
      simp [edgeBlock, h, hv, hne]

theorem poolPair_map_of_roleMap (χ : Fin n → Option α) (φ : α → Fin n)
    (f : α → α) (hf : HasRoleMap χ φ f) (e : Sym2 α) :
    poolPair χ (Sym2.map φ e) = some (Sym2.map f e) := by
  induction e using Sym2.inductionOn with
  | _ x y => simp [hf x, hf y]

def BoundaryInPools (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (row : Fin r → Fin n) (col : Fin s → Fin n) : Prop :=
  (∀ i, χ (row i) = some (left i)) ∧ (∀ j, χ (col j) = some (right j))

theorem partialCoverage_of_roleMap (G : SimpleGraph α) (boundary : Set α)
    (χ : Fin n → Option α) (φ : α → Fin n) (hφ : Function.Injective φ)
    (f : SurvivingRoleMap G boundary) (hf : HasRoleMap χ φ f.toFun) :
    PartialCoverage (edgeBlock G χ) (embeddingEdge G φ hφ) := by
  constructor
  · intro e
    have hm : Sym2.map f.toFun e.val ∈ G.edgeSet := by
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y => exact f.map_adj he
    refine ⟨⟨Sym2.map f.toFun e.val, hm⟩, ?_⟩
    apply (edgeBlock_eq_some_iff G χ _ _).mpr
    exact poolPair_map_of_roleMap χ φ f.toFun hf e.val
  · rintro ⟨b, hb⟩
    induction b using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨a, d, had, heq⟩ := f.edge_surjective x y hb
      refine ⟨⟨s(a, d), had⟩, ?_⟩
      apply (edgeBlock_eq_some_iff G χ _ _).mpr
      simpa [heq] using poolPair_map_of_roleMap χ φ f.toFun hf s(a, d)

/-- Every surviving monomial determines its unique boundary-fixing role automorphism. -/
theorem exists_roleMap_of_partialCoverage (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (φ : α → Fin n)
    (row : Fin r → Fin n) (col : Fin s → Fin n)
    (hφ : Compatible left right row col φ) (hboundary : BoundaryInPools left right χ row col)
    (hc : PartialCoverage (edgeBlock G χ) (embeddingEdge G φ hφ.1)) :
    ∃ f : SurvivingRoleMap G (boundarySet left right), HasRoleMap χ φ f.toFun := by
  have hall (x : α) : ∃ a, χ (φ x) = some a := by
    rcases hcovered x with hx | ⟨y, hxy⟩
    · rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨left i, by rw [hφ.2.1 i]; exact hboundary.1 i⟩
      · exact ⟨right j, by rw [hφ.2.2 j]; exact hboundary.2 j⟩
    · obtain ⟨b, hb⟩ := hc.1 ⟨s(x, y), hxy⟩
      have hp := (edgeBlock_eq_some_iff G χ _ b).mp hb
      obtain ⟨a, d, ha, _, _⟩ := (poolPair_mk_eq_some_iff χ (φ x) (φ y) b.val).mp hp
      exact ⟨a, ha⟩
  let f : α → α := fun x => Classical.choose (hall x)
  have hf : HasRoleMap χ φ f := fun x => Classical.choose_spec (hall x)
  have hmap : ∀ {x y}, G.Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    obtain ⟨b, hb⟩ := hc.1 ⟨s(x, y), hxy⟩
    have hp := (edgeBlock_eq_some_iff G χ _ b).mp hb
    have heq : s(f x, f y) = b.val := by
      have hm := poolPair_map_of_roleMap χ φ f hf s(x, y)
      exact Option.some.inj (hm.symm.trans hp)
    rw [← SimpleGraph.mem_edgeSet]
    rw [heq]
    exact b.property
  have hsurj : EdgeSurjective G f := by
    intro x y hxy
    obtain ⟨⟨e, he⟩, hb⟩ := hc.2 ⟨s(x, y), hxy⟩
    induction e using Sym2.inductionOn with
    | _ a d =>
      refine ⟨a, d, he, ?_⟩
      have hp := (edgeBlock_eq_some_iff G χ _ _).mp hb
      have hm := poolPair_map_of_roleMap χ φ f hf s(a, d)
      exact Option.some.inj (hm.symm.trans hp)
  have hfixed : ∀ x ∈ boundarySet left right, f x = x := by
    intro x hx
    have hpool : χ (φ x) = some x := by
      rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [hφ.2.1 i]; exact hboundary.1 i
      · rw [hφ.2.2 j]; exact hboundary.2 j
    exact Option.some.inj ((hf x).symm.trans hpool)
  exact ⟨⟨f, hmap, hsurj, hfixed⟩, hf⟩

theorem partialCoverage_iff_exists_roleMap (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (φ : α → Fin n)
    (row : Fin r → Fin n) (col : Fin s → Fin n)
    (hφ : Compatible left right row col φ) (hboundary : BoundaryInPools left right χ row col) :
    PartialCoverage (edgeBlock G χ) (embeddingEdge G φ hφ.1) ↔
      ∃ f : SurvivingRoleMap G (boundarySet left right), HasRoleMap χ φ f.toFun := by
  constructor
  · exact exists_roleMap_of_partialCoverage G left right hcovered χ φ row col hφ hboundary
  · rintro ⟨f, hf⟩
    exact partialCoverage_of_roleMap G _ χ φ hφ.1 f hf

theorem shapeMonomial_offDiagonal_eq (G : SimpleGraph α)
    (φ : α → Fin n) (hφ : Function.Injective φ)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
      (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ =
      ∏ e : G.edgeSet, Walsh.sign (σ (embeddingEdge G φ hφ e)) := by
  unfold shapeMonomial
  rw [Finset.prod_subtype G.edgeFinset (fun _ => SimpleGraph.mem_edgeFinset)]
  apply Finset.prod_congr rfl
  rintro ⟨e, he⟩ _
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [edgeWeight_mk]
    exact OffDiagonalModel.offDiagonalInput_apply_ne σ (φ x) (φ y)
      (fun h => G.ne_of_adj he (hφ h))

/-- Flip variables include every role edge plus one independent flip for each forbidden edge. -/
abbrev ProjectionIndex (G : SimpleGraph α) (n : ℕ) :=
  G.edgeSet ⊕ OffDiagonalModel.EdgeCoordinate n

def projectionMask (G : SimpleGraph α) (χ : Fin n → Option α)
    (θ : ProjectionIndex G n → Bool) (e : OffDiagonalModel.EdgeCoordinate n) : Bool :=
  !(θ (partialKey (edgeBlock G χ) e))

def projectionWeight (G : SimpleGraph α) (θ : ProjectionIndex G n → Bool) : ℝ :=
  ∏ b : G.edgeSet, Walsh.sign (θ (Sum.inl b))

theorem projectionWeight_eq_demand (G : SimpleGraph α) (θ : ProjectionIndex G n → Bool) :
    projectionWeight G θ = ∏ k : ProjectionIndex G n, Walsh.sign (θ k) ^ partialDemand k := by
  simp [projectionWeight, Fintype.prod_sum_type, partialDemand]

theorem sign_not_xor (a b : Bool) :
    Walsh.sign (Bool.xor (!a) b) = Walsh.sign a * Walsh.sign b := by
  cases a <;> cases b <;> norm_num [Walsh.sign]

theorem shapeMonomial_projection_flip (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ)
    (θ : ProjectionIndex G n → Bool) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    shapeMonomial G
        (OffDiagonalModel.offDiagonalInput (MatrixAverageContraction.xorFlip (projectionMask G χ θ) σ))
        (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ =
      (∏ e : G.edgeSet, Walsh.sign (θ (partialKey (edgeBlock G χ) (embeddingEdge G φ hφ e)))) *
        shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
          (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ := by
  rw [shapeMonomial_offDiagonal_eq G φ hφ, shapeMonomial_offDiagonal_eq G φ hφ]
  change (∏ e : G.edgeSet,
    Walsh.sign (Bool.xor (!(θ (partialKey (edgeBlock G χ) (embeddingEdge G φ hφ e))))
      (σ (embeddingEdge G φ hφ e)))) = _
  simp_rw [sign_not_xor]
  rw [Finset.prod_mul_distrib]

/-- The concrete forbidden-edge/block-sign average acts exactly on each injective monomial. -/
theorem projected_shapeMonomial (G : SimpleGraph α) (χ : Fin n → Option α)
    (φ : α → Fin n) (hφ : Function.Injective φ)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    (independentSignLaw (E := ProjectionIndex G n)).expect (fun θ =>
      projectionWeight G θ * shapeMonomial G
        (OffDiagonalModel.offDiagonalInput (MatrixAverageContraction.xorFlip (projectionMask G χ θ) σ))
        (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ) =
      if PartialCoverage (edgeBlock G χ) (embeddingEdge G φ hφ)
      then shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ else 0 := by
  simp_rw [shapeMonomial_projection_flip G χ φ hφ, projectionWeight_eq_demand]
  have hf : ∀ θ : ProjectionIndex G n → Bool,
      (∏ k : ProjectionIndex G n, Walsh.sign (θ k) ^ partialDemand k) *
        ((∏ e : G.edgeSet, Walsh.sign (θ (partialKey (edgeBlock G χ) (embeddingEdge G φ hφ e)))) *
          shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
            (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ) =
      shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
        (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ *
        ((∏ k : ProjectionIndex G n, Walsh.sign (θ k) ^ partialDemand k) *
          ∏ e : G.edgeSet, Walsh.sign (θ (partialKey (edgeBlock G χ) (embeddingEdge G φ hφ e)))) := by
    intro θ
    ring
  simp_rw [hf]
  rw [FiniteLaw.expect_smul, independentSignLaw_expect_eq_walsh]
  change _ * parityProjectionCoefficient
    (partialKey (edgeBlock G χ) ∘ embeddingEdge G φ hφ) partialDemand = _
  rw [partial_projection_coefficient _ _ rfl]
  split_ifs <;> simp

theorem sum_unique_roleMap (G : SimpleGraph α) (boundary : Set α)
    (χ : Fin n → Option α) (φ : α → Fin n) (z : ℝ) :
    (if ∃ f : SurvivingRoleMap G boundary, HasRoleMap χ φ f.toFun then z else 0) =
      ∑ f : SurvivingRoleMap G boundary, if HasRoleMap χ φ f.toFun then z else 0 := by
  by_cases h : ∃ f : SurvivingRoleMap G boundary, HasRoleMap χ φ f.toFun
  · obtain ⟨f, hf⟩ := h
    have he (g : SurvivingRoleMap G boundary) : HasRoleMap χ φ g.toFun ↔ g = f :=
      ⟨fun hg => hasRoleMap_unique G boundary χ φ g f hg hf, fun he => he ▸ hf⟩
    simp only [he]
    simp
  · have hn (f : SurvivingRoleMap G boundary) : ¬ HasRoleMap χ φ f.toFun :=
      fun hf => h ⟨f, hf⟩
    simp [h, hn]

def boundaryCompressedGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  maskMatrix (OffDiagonalModel.offDiagonalGraphMatrix G left right σ)
    (fun row => ∀ i, χ (row i) = some (left i))
    (fun col => ∀ j, χ (col j) = some (right j))

def projectedGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  RoleColoring.matrixExpect (independentSignLaw (E := ProjectionIndex G n)) (fun θ =>
    projectionWeight G θ • boundaryCompressedGraphMatrix G left right χ
      (MatrixAverageContraction.xorFlip (projectionMask G χ θ) σ))

def poolSignGraphMatrix (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α) (χ : Fin n → Option α)
    (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    Matrix (Fin r → Fin n) (Fin s → Fin n) ℝ :=
  poolGraphMatrix G left right χ (OffDiagonalModel.offDiagonalInput σ)
    (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric

theorem poolGraphMatrix_zero_of_boundary (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n)
    (hb : ¬ BoundaryInPools left right χ row col) :
    poolGraphMatrix G left right χ W hW row col = 0 := by
  unfold poolGraphMatrix
  apply Finset.sum_eq_zero
  intro φ _
  split_ifs with h
  · exfalso
    apply hb
    exact ⟨fun i => by rw [← h.1.2.1 i]; exact h.2 (left i),
      fun j => by rw [← h.1.2.2 j]; exact h.2 (right j)⟩
  · rfl

theorem expect_fintype_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : FiniteLaw Ω) (f : I → Ω → ℝ) :
    μ.expect (fun ω => ∑ i, f i ω) = ∑ i, μ.expect (f i) := by
  simp only [FiniteLaw.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem ite_instance_irrel (p : Prop) (d₁ d₂ : Decidable p) :
    @ite ℝ p d₁ = @ite ℝ p d₂ :=
  congrArg (fun d : Decidable p => @ite ℝ p d) (Subsingleton.elim d₁ d₂)

/-- Report 98, equation (2.4): the concrete signed-flip projection equals the colored matrix
times its exact boundary-fixing automorphism multiplicity. -/
theorem projectedGraphMatrix_eq (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
    projectedGraphMatrix G left right χ σ =
      (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) •
        poolSignGraphMatrix G left right χ σ := by
  ext row col
  rw [projectedGraphMatrix, RoleColoring.matrixExpect_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hb : BoundaryInPools left right χ row col
  · have hentry (τ : OffDiagonalModel.EdgeCoordinate n → Bool) :
        boundaryCompressedGraphMatrix G left right χ τ row col =
          ∑ φ : α → Fin n, if Compatible left right row col φ
            then shapeMonomial G (OffDiagonalModel.offDiagonalInput τ)
              (OffDiagonalModel.offDiagonalInput_isSignMatrix τ).symmetric φ else 0 := by
      unfold boundaryCompressedGraphMatrix maskMatrix
      split_ifs with hkeep
      · simp only [OffDiagonalModel.offDiagonalGraphMatrix, signGraphMatrix, graphMatrix,
          Compatible, shapeMonomial, OffDiagonalModel.offDiagonalInput]
        congr!
        exact ite_instance_irrel _ _ _
      · exact False.elim (hkeep hb)
    simp_rw [hentry, Finset.mul_sum]
    rw [expect_fintype_sum]
    have hterm (φ : α → Fin n) :
        (independentSignLaw (E := ProjectionIndex G n)).expect (fun θ => projectionWeight G θ *
          (if Compatible left right row col φ then shapeMonomial G
            (OffDiagonalModel.offDiagonalInput (MatrixAverageContraction.xorFlip (projectionMask G χ θ) σ))
            (OffDiagonalModel.offDiagonalInput_isSignMatrix _).symmetric φ else 0)) =
        ∑ f : SurvivingRoleMap G (boundarySet left right),
          if Compatible left right row col φ ∧ HasRoleMap χ φ f.toFun
            then shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
              (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ else 0 := by
      by_cases hφ : Compatible left right row col φ
      · simp only [hφ, true_and, ite_true]
        rw [projected_shapeMonomial G χ φ hφ.1,
          partialCoverage_iff_exists_roleMap G left right hcovered χ φ row col hφ hb]
        convert! sum_unique_roleMap G (boundarySet left right) χ φ
          (shapeMonomial G (OffDiagonalModel.offDiagonalInput σ)
            (OffDiagonalModel.offDiagonalInput_isSignMatrix σ).symmetric φ) using 1
        split_ifs <;> rfl
      · simp [hφ]
    simp_rw [hterm]
    rw [Finset.sum_comm, survivor_orbit_sum G left right hcovered]
    rfl
  · have hz (τ : OffDiagonalModel.EdgeCoordinate n → Bool) :
        boundaryCompressedGraphMatrix G left right χ τ row col = 0 := by
      unfold boundaryCompressedGraphMatrix maskMatrix
      split_ifs with hkeep
      · exact False.elim (hb hkeep)
      · rfl
    simp_rw [hz, mul_zero, FiniteLaw.expect_zero]
    rw [poolSignGraphMatrix, poolGraphMatrix_zero_of_boundary G left right χ _ _ row col hb, mul_zero]

theorem abs_projectionWeight (G : SimpleGraph α) (θ : ProjectionIndex G n → Bool) :
    |projectionWeight G θ| = 1 := by
  have hs (b : Bool) : |Walsh.sign b| = 1 := by cases b <;> norm_num [Walsh.sign]
  simp [projectionWeight, Finset.abs_prod, hs]

/-- Full fixed-pool lower comparison for the actual independent off-diagonal sign law.
This has no uninstantiated symmetry, moment, or projection hypothesis. -/
theorem expected_norm_pool_lower_comparison (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) :
    (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) *
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ)) := by
  have hnorm (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      spectralNorm (projectedGraphMatrix G left right χ σ) =
        (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) *
          spectralNorm (poolSignGraphMatrix G left right χ σ) := by
    rw [projectedGraphMatrix_eq G left right hcovered]
    open scoped Matrix.Norms.L2Operator in
      simp [spectralNorm_eq_l2Operator, norm_smul]
  calc
    _ = independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (projectedGraphMatrix G left right χ σ)) := by
      simp_rw [hnorm]
      rw [FiniteLaw.expect_smul]
    _ ≤ independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (boundaryCompressedGraphMatrix G left right χ σ)) :=
      MatrixAverageContraction.signed_signFlip_average_mean_norm_le independentSignLaw
        (projectionMask G χ) (projectionWeight G) (fun θ => (abs_projectionWeight G θ).le)
        (boundaryCompressedGraphMatrix G left right χ)
    _ ≤ _ := by
      apply FiniteLaw.expect_mono
      intro σ
      exact spectralNorm_maskMatrix_le _ _ _

/-- The fixed-pool lower comparison at every real power `p ≥ 1`. -/
theorem expected_norm_rpow_pool_lower_comparison (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (p : ℝ) (hp : 1 ≤ p) :
    (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) ^ p *
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ) ^ p) ≤
      independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ) ^ p) := by
  let a : ℝ := Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x}
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hnorm (σ : OffDiagonalModel.EdgeCoordinate n → Bool) :
      spectralNorm (projectedGraphMatrix G left right χ σ) ^ p =
        a ^ p * spectralNorm (poolSignGraphMatrix G left right χ σ) ^ p := by
    rw [projectedGraphMatrix_eq G left right hcovered]
    have hbase : spectralNorm (a • poolSignGraphMatrix G left right χ σ) =
        a * spectralNorm (poolSignGraphMatrix G left right χ σ) := by
      open scoped Matrix.Norms.L2Operator in
        simp [spectralNorm_eq_l2Operator, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    change spectralNorm (a • poolSignGraphMatrix G left right χ σ) ^ p = _
    rw [hbase, Real.mul_rpow ha (spectralNorm_nonneg _)]
  calc
    _ = independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (projectedGraphMatrix G left right χ σ) ^ p) := by
      simp_rw [hnorm]
      rw [FiniteLaw.expect_smul]
    _ ≤ independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (boundaryCompressedGraphMatrix G left right χ σ) ^ p) :=
      MatrixAverageContraction.signed_signFlip_average_mean_norm_rpow_le independentSignLaw
        (projectionMask G χ) (projectionWeight G) (fun θ => (abs_projectionWeight G θ).le)
        (boundaryCompressedGraphMatrix G left right χ) p hp
    _ ≤ _ := by
      apply FiniteLaw.expect_mono
      intro σ
      exact Real.rpow_le_rpow (spectralNorm_nonneg _)
        (spectralNorm_maskMatrix_le _ _ _) (by linarith)

/-- Report 98, equation (2.1), in its stated `Lᵖ` form. -/
theorem lp_norm_pool_lower_comparison (G : SimpleGraph α)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hcovered : NoIsolatedInterior G (boundarySet left right))
    (χ : Fin n → Option α) (p : ℝ) (hp : 1 ≤ p) :
    (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) *
      (independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ) ^ p)) ^ (1 / p) ≤
      (independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
        spectralNorm (OffDiagonalModel.offDiagonalGraphMatrix G left right σ) ^ p)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have ha : (0 : ℝ) ≤ (Nat.card {f : G ≃g G // ∀ x ∈ boundarySet left right, f x = x} : ℝ) :=
    Nat.cast_nonneg _
  have hm : 0 ≤ independentSignLaw.expect (fun σ : OffDiagonalModel.EdgeCoordinate n → Bool =>
      spectralNorm (poolSignGraphMatrix G left right χ σ) ^ p) :=
    FiniteLaw.expect_nonneg _ (fun σ => Real.rpow_nonneg (spectralNorm_nonneg _) p)
  have h := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ha p) hm)
    (expected_norm_rpow_pool_lower_comparison G left right hcovered χ p hp)
    (le_of_lt (one_div_pos.mpr hp0))
  rw [Real.mul_rpow (Real.rpow_nonneg ha p) hm, ← Real.rpow_mul ha,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at h
  exact h

end

end GraphMatrices.ColorProjectionNorm
