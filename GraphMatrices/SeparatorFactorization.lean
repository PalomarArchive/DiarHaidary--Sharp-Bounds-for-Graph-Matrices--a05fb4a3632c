import GraphMatrices.ColoredSecondMoment

/-! Finite assignment gluing for the ordinary separator factorization. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- The four classes are separator, left interior, right interior, and floating interior. -/
abbrev Part (tag : α → Fin 4) (k : Fin 4) := {x : α // tag x = k}

abbrev Parts (tag : α → Fin 4) (β : Type*) :=
  (Part tag 0 → β) × (Part tag 1 → β) × (Part tag 2 → β) × (Part tag 3 → β)

/-- Gluing is an equivalence, including empty vertex classes and empty label types. -/
def assignmentPartsEquiv (tag : α → Fin 4) : (α → β) ≃ Parts tag β where
  toFun φ := (fun x => φ x, fun x => φ x, fun x => φ x, fun x => φ x)
  invFun a x :=
    if h0 : tag x = 0 then a.1 ⟨x, h0⟩ else
    if h1 : tag x = 1 then a.2.1 ⟨x, h1⟩ else
    if h2 : tag x = 2 then a.2.2.1 ⟨x, h2⟩ else
      a.2.2.2 ⟨x, by omega⟩
  left_inv φ := by
    funext x
    dsimp only
    split_ifs <;> rfl
  right_inv a := by
    rcases a with ⟨a0, a1, a2, a3⟩
    ext x <;> simp [x.property]

theorem sum_factorization [Fintype β] (tag : α → Fin 4)
    (F0 : (Part tag 0 → β) → ℝ)
    (F1 : (Part tag 0 → β) → (Part tag 1 → β) → ℝ)
    (F2 : (Part tag 0 → β) → (Part tag 2 → β) → ℝ)
    (F3 : (Part tag 0 → β) → (Part tag 3 → β) → ℝ) :
    (∑ φ : α → β,
      F0 (fun x => φ x) * F1 (fun x => φ x) (fun x => φ x) *
        F2 (fun x => φ x) (fun x => φ x) * F3 (fun x => φ x) (fun x => φ x)) =
      ∑ a : Part tag 0 → β, F0 a * (∑ b, F1 a b) * (∑ c, F2 a c) * (∑ d, F3 a d) := by
  have he := (assignmentPartsEquiv (β := β) tag).sum_comp
    (fun a => F0 a.1 * F1 a.1 a.2.1 * F2 a.1 a.2.2.1 * F3 a.1 a.2.2.2)
  change (∑ φ : α → β,
      F0 (fun x => φ x) * F1 (fun x => φ x) (fun x => φ x) *
        F2 (fun x => φ x) (fun x => φ x) * F3 (fun x => φ x) (fun x => φ x)) = _ at he
  rw [he]
  simp only [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A graph edge cannot join two different nonseparator vertex classes. -/
def Aligned (G : SimpleGraph α) (tag : α → Fin 4) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → tag x = 0 ∨ tag y = 0 ∨ tag x = tag y

def separatorTag (G : SimpleGraph α) (U V S : Finset α) (x : α) : Fin 4 :=
  if x ∈ S then 0 else if x ∈ sideInterior G U S then 1 else
    if x ∈ sideInterior G V S then 2 else 3

@[simp] theorem separatorTag_zero (G : SimpleGraph α) (U V S : Finset α) (x : α) :
    separatorTag G U V S x = 0 ↔ x ∈ S := by
  unfold separatorTag
  split_ifs <;> simp_all only [Fin.reduceEq]

theorem separatorTag_one {G : SimpleGraph α} {U V S : Finset α} (x : α) :
    separatorTag G U V S x = 1 ↔ x ∈ sideInterior G U S := by
  by_cases hx : x ∈ sideInterior G U S
  · simp [separatorTag, hx, sideInterior_not_mem_separator hx]
  · unfold separatorTag
    split_ifs <;> simp_all only [Fin.reduceEq]

theorem separatorTag_two {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) (x : α) :
    separatorTag G U V S x = 2 ↔ x ∈ sideInterior G V S := by
  have hdis := sideInteriors_disjoint hS
  by_cases hx : x ∈ sideInterior G V S
  · have hn : x ∉ sideInterior G U S := fun h => Finset.disjoint_left.mp hdis h hx
    simp [separatorTag, hx, hn, sideInterior_not_mem_separator hx]
  · unfold separatorTag
    split_ifs <;> simp_all only [Fin.reduceEq]

theorem separatorTag_aligned {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) : Aligned G (separatorTag G U V S) := by
  intro x y hxy
  by_cases hxS : x ∈ S
  · exact Or.inl ((separatorTag_zero G U V S x).2 hxS)
  by_cases hyS : y ∈ S
  · exact Or.inr (Or.inl ((separatorTag_zero G U V S y).2 hyS))
  apply Or.inr ∘ Or.inr
  have hL : x ∈ sideInterior G U S ↔ y ∈ sideInterior G U S :=
    ⟨fun h => sideInterior_adj_closed h hxy hyS,
      fun h => sideInterior_adj_closed h hxy.symm hxS⟩
  have hR : x ∈ sideInterior G V S ↔ y ∈ sideInterior G V S :=
    ⟨fun h => sideInterior_adj_closed h hxy hyS,
      fun h => sideInterior_adj_closed h hxy.symm hxS⟩
  simp only [separatorTag, hxS, hyS, hL, hR]

def edgeClass (tag : α → Fin 4) : Sym2 α → Fin 4 :=
  Sym2.lift ⟨fun x y => max (tag x) (tag y), by intro x y; exact max_comm _ _⟩

@[simp] theorem edgeClass_mk (tag : α → Fin 4) (x y : α) :
    edgeClass tag s(x, y) = max (tag x) (tag y) := rfl

abbrev Scope (tag : α → Fin 4) (k : Fin 4) := {x : α // tag x = 0 ∨ tag x = k}

theorem aligned_endpoint_scope {G : SimpleGraph α} {tag : α → Fin 4}
    (ha : Aligned G tag) {x y : α} (hxy : G.Adj x y) :
    (tag x = 0 ∨ tag x = edgeClass tag s(x, y)) ∧
      (tag y = 0 ∨ tag y = edgeClass tag s(x, y)) := by
  obtain hx | hy | he := ha hxy
  · simp [hx]
  · simp [hy]
  · simp [he]

def partGraph (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4) :
    SimpleGraph (Scope tag k) where
  Adj x y := G.Adj x.val y.val ∧ edgeClass tag s(x.val, y.val) = k
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.val h.1⟩

theorem partGraph_edgeFinset_image (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) (k : Fin 4) :
    (partGraph G tag k).edgeFinset.image (Sym2.map Subtype.val) =
      G.edgeFinset.filter (fun e => edgeClass tag e = k) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro he
      obtain ⟨d, hd, hed⟩ := Finset.mem_image.mp he
      induction d using Sym2.inductionOn with
      | _ a b =>
        have hab := SimpleGraph.mem_edgeFinset.mp hd
        have hbase : s(a.val, b.val) = s(x, y) := hed
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          (hbase ▸ hab.1), hbase ▸ hab.2⟩
    · intro he
      obtain ⟨hxy, hk⟩ := Finset.mem_filter.mp he
      have hxy' : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hxy
      have hscope := aligned_endpoint_scope ha hxy'
      rw [hk] at hscope
      exact Finset.mem_image.mpr ⟨s(⟨x, hscope.1⟩, ⟨y, hscope.2⟩),
        SimpleGraph.mem_edgeFinset.mpr ⟨hxy', hk⟩, rfl⟩

open ColorProjectionNorm

theorem partGraph_monomial (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) (k : Fin 4) {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i) (φ : α → Fin n) :
    shapeMonomial (partGraph G tag k) W hW (fun x => φ x.val) =
      ∏ e ∈ G.edgeFinset.filter (fun e => edgeClass tag e = k), edgeWeight W hW φ e := by
  rw [← partGraph_edgeFinset_image G tag ha k]
  rw [Finset.prod_image (Sym2.map.injective Subtype.val_injective).injOn]
  unfold shapeMonomial
  apply Finset.prod_congr rfl
  intro e _
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- Every original edge occurs once, in the graph on its unique vertex class and separator. -/
theorem shapeMonomial_factorization (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i) (φ : α → Fin n) :
    shapeMonomial G W hW φ =
      ∏ k : Fin 4, shapeMonomial (partGraph G tag k) W hW (fun x => φ x.val) := by
  simp_rw [partGraph_monomial G tag ha]
  exact (Finset.prod_fiberwise G.edgeFinset (edgeClass tag) (edgeWeight W hW φ)).symm

/-- Join an assignment on the separator and one nonseparator class. -/
def joinScope (tag : α → Fin 4) (k : Fin 4)
    (a : Part tag 0 → β) (b : Part tag k → β) : Scope tag k → β :=
  fun x => if h : tag x.val = 0 then a ⟨x.val, h⟩ else b ⟨x.val, x.property.resolve_left h⟩

@[simp] theorem joinScope_restriction (tag : α → Fin 4) (k : Fin 4) (φ : α → β) :
    joinScope tag k (fun x => φ x.val) (fun x => φ x.val) = fun x => φ x.val := by
  funext x
  simp only [joinScope]
  split_ifs <;> rfl

def separatorScope (tag : α → Fin 4) (a : Part tag 0 → β) : Scope tag 0 → β :=
  fun x => a ⟨x.val, x.property.elim id id⟩

theorem shapeMonomial_four_factors (G : SimpleGraph α) (tag : α → Fin 4)
    (ha : Aligned G tag) {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀ i j, W i j = W j i) (φ : α → Fin n) :
    shapeMonomial G W hW φ =
      shapeMonomial (partGraph G tag 0) W hW (separatorScope tag (fun x => φ x.val)) *
      shapeMonomial (partGraph G tag 1) W hW (joinScope tag 1 (fun x => φ x.val) (fun x => φ x.val)) *
      shapeMonomial (partGraph G tag 2) W hW (joinScope tag 2 (fun x => φ x.val) (fun x => φ x.val)) *
      shapeMonomial (partGraph G tag 3) W hW (joinScope tag 3 (fun x => φ x.val) (fun x => φ x.val)) := by
  rw [shapeMonomial_factorization G tag ha]
  have h0 : separatorScope tag (fun x => φ x.val) = fun x : Scope tag 0 => φ x.val := rfl
  rw [h0]
  simp [Fin.prod_univ_succ, mul_assoc]

def ScopeColored {n : ℕ} (χ : Fin n → Option α) {tag : α → Fin 4} {k : Fin 4}
    (ψ : Scope tag k → Fin n) : Prop := ∀ x, χ (ψ x) = some x.val

def scopeBoundary {r : ℕ} (tag : α → Fin 4) (k : Fin 4) (b : Fin r ↪ α)
    (hb : ∀ i, tag (b i) = 0 ∨ tag (b i) = k) : Fin r ↪ Scope tag k where
  toFun i := ⟨b i, hb i⟩
  inj' i j h := b.injective (congrArg Subtype.val h)

theorem poolColored_iff_scopes {n : ℕ} (χ : Fin n → Option α)
    (tag : α → Fin 4) (φ : α → Fin n) :
    PoolColored χ φ ↔
      ScopeColored χ (fun x : Scope tag 0 => φ x.val) ∧
      ScopeColored χ (fun x : Scope tag 1 => φ x.val) ∧
      ScopeColored χ (fun x : Scope tag 2 => φ x.val) ∧
      ScopeColored χ (fun x : Scope tag 3 => φ x.val) := by
  constructor
  · intro h
    exact ⟨fun x => h x, fun x => h x, fun x => h x, fun x => h x⟩
  · rintro ⟨h0, h1, h2, h3⟩ x
    have hx := (tag x).isLt
    by_cases h : tag x = 0
    · exact h0 ⟨x, Or.inl h⟩
    by_cases h' : tag x = 1
    · exact h1 ⟨x, Or.inr h'⟩
    by_cases h'' : tag x = 2
    · exact h2 ⟨x, Or.inr h''⟩
    exact h3 ⟨x, Or.inr (by omega)⟩

def zeroTerm {n : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (a : Part tag 0 → Fin n) : ℝ :=
  if ScopeColored χ (separatorScope tag a)
  then shapeMonomial (partGraph G tag 0) W hW (separatorScope tag a) else 0

def sideTerm {n r : ℕ} (G : SimpleGraph α) (tag : α → Fin 4) (k : Fin 4)
    (boundary : Fin r ↪ α) (hb : ∀ i, tag (boundary i) = 0 ∨ tag (boundary i) = k)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (row : Fin r → Fin n)
    (a : Part tag 0 → Fin n) (b : Part tag k → Fin n) : ℝ :=
  if ScopeColored χ (joinScope tag k a b) ∧
      (∀ i, joinScope tag k a b (scopeBoundary tag k boundary hb i) = row i)
  then shapeMonomial (partGraph G tag k) W hW (joinScope tag k a b) else 0

def floatingTerm {n : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i)
    (a : Part tag 0 → Fin n) (b : Part tag 3 → Fin n) : ℝ :=
  if ScopeColored χ (joinScope tag 3 a b)
  then shapeMonomial (partGraph G tag 3) W hW (joinScope tag 3 a b) else 0

private theorem four_ite_mul (p q r s : Prop) (a b c d : ℝ) :
    (if p ∧ q ∧ r ∧ s then a * b * c * d else 0) =
      (if p then a else 0) * (if q then b else 0) *
      (if r then c else 0) * (if s then d else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs]

theorem colored_integrand_factorization {n r s : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, tag (left i) = 0 ∨ tag (left i) = 1)
    (hr : ∀ i, tag (right i) = 0 ∨ tag (right i) = 2)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (row : Fin r → Fin n) (col : Fin s → Fin n)
    (φ : α → Fin n) :
    (if Compatible left right row col φ ∧ PoolColored χ φ then shapeMonomial G W hW φ else 0) =
      zeroTerm G tag χ W hW (fun x => φ x.val) *
      sideTerm G tag 1 left hl χ W hW row (fun x => φ x.val) (fun x => φ x.val) *
      sideTerm G tag 2 right hr χ W hW col (fun x => φ x.val) (fun x => φ x.val) *
      floatingTerm G tag χ W hW (fun x => φ x.val) (fun x => φ x.val) := by
  have h0 : separatorScope tag (fun x => φ x.val) = fun x : Scope tag 0 => φ x.val := rfl
  unfold zeroTerm sideTerm floatingTerm
  simp only [joinScope_restriction, h0, scopeBoundary]
  have hc : (Compatible left right row col φ ∧ PoolColored χ φ) ↔
      ScopeColored χ (fun x : Scope tag 0 => φ x.val) ∧
      (ScopeColored χ (fun x : Scope tag 1 => φ x.val) ∧ ∀ i, φ (left i) = row i) ∧
      (ScopeColored χ (fun x : Scope tag 2 => φ x.val) ∧ ∀ j, φ (right j) = col j) ∧
      ScopeColored χ (fun x : Scope tag 3 => φ x.val) := by
    constructor
    · rintro ⟨⟨_, hl', hr'⟩, hp⟩
      obtain ⟨h0', h1', h2', h3'⟩ := (poolColored_iff_scopes χ tag φ).1 hp
      exact ⟨h0', ⟨h1', hl'⟩, ⟨h2', hr'⟩, h3'⟩
    · rintro ⟨h0', ⟨h1', hl'⟩, ⟨h2', hr'⟩, h3'⟩
      have hp := (poolColored_iff_scopes χ tag φ).2 ⟨h0', h1', h2', h3'⟩
      exact ⟨⟨ColoredSecondMoment.poolColored_injective χ φ hp, hl', hr'⟩, hp⟩
  rw [shapeMonomial_four_factors G tag ha W hW φ]
  simp only [joinScope_restriction, h0]
  simp only [hc]
  convert! four_ite_mul
    (ScopeColored χ (fun x : Scope tag 0 => φ x.val))
    (ScopeColored χ (fun x : Scope tag 1 => φ x.val) ∧ ∀ i, φ (left i) = row i)
    (ScopeColored χ (fun x : Scope tag 2 => φ x.val) ∧ ∀ j, φ (right j) = col j)
    (ScopeColored χ (fun x : Scope tag 3 => φ x.val))
    (shapeMonomial (partGraph G tag 0) W hW (fun x => φ x.val))
    (shapeMonomial (partGraph G tag 1) W hW (fun x => φ x.val))
    (shapeMonomial (partGraph G tag 2) W hW (fun x => φ x.val))
    (shapeMonomial (partGraph G tag 3) W hW (fun x => φ x.val)) using 1
  all_goals congr!

/-- The ordinary colored matrix factors at the separator register.  Each factor is
an explicit finite sum of monomials on one actual edge partition. -/
theorem poolGraphMatrix_factorization {n r s : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, tag (left i) = 0 ∨ tag (left i) = 1)
    (hr : ∀ i, tag (right i) = 0 ∨ tag (right i) = 2)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (row : Fin r → Fin n) (col : Fin s → Fin n) :
    poolGraphMatrix G left right χ W hW row col =
      ∑ a : Part tag 0 → Fin n,
        zeroTerm G tag χ W hW a *
        (∑ b, sideTerm G tag 1 left hl χ W hW row a b) *
        (∑ c, sideTerm G tag 2 right hr χ W hW col a c) *
        (∑ d, floatingTerm G tag χ W hW a d) := by
  unfold poolGraphMatrix
  simp_rw [colored_integrand_factorization G tag ha left right hl hr χ W hW row col]
  exact sum_factorization tag _ _ _ _

def leftFactor {n r : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (left : Fin r ↪ α) (hl : ∀ i, tag (left i) = 0 ∨ tag (left i) = 1)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    Matrix (Fin r → Fin n) (Part tag 0 → Fin n) ℝ :=
  fun row a => ∑ b, sideTerm G tag 1 left hl χ W hW row a b

def rightFactor {n s : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (right : Fin s ↪ α) (hr : ∀ i, tag (right i) = 0 ∨ tag (right i) = 2)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    Matrix (Part tag 0 → Fin n) (Fin s → Fin n) ℝ :=
  fun a col => ∑ b, sideTerm G tag 2 right hr χ W hW col a b

def diagonalFactor {n : ℕ} (G : SimpleGraph α) (tag : α → Fin 4)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (a : Part tag 0 → Fin n) : ℝ :=
  zeroTerm G tag χ W hW a * ∑ b, floatingTerm G tag χ W hW a b

theorem poolGraphMatrix_eq_LDR {n r s : ℕ}
    (G : SimpleGraph α) (tag : α → Fin 4) (ha : Aligned G tag)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, tag (left i) = 0 ∨ tag (left i) = 1)
    (hr : ∀ i, tag (right i) = 0 ∨ tag (right i) = 2)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    poolGraphMatrix G left right χ W hW =
      leftFactor G tag left hl χ W hW *
        (Matrix.diagonal (diagonalFactor G tag χ W hW) * rightFactor G tag right hr χ W hW) := by
  ext row col
  rw [poolGraphMatrix_factorization G tag ha left right hl hr χ W hW]
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, leftFactor, rightFactor, diagonalFactor]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem separatorTag_left_boundary {G : SimpleGraph α} {U V S : Finset α}
    {r : ℕ} (left : Fin r ↪ α) (hl : ∀ i, left i ∈ U) :
    ∀ i, separatorTag G U V S (left i) = 0 ∨ separatorTag G U V S (left i) = 1 := by
  intro i
  by_cases hs : left i ∈ S
  · exact Or.inl ((separatorTag_zero G U V S _).2 hs)
  · exact Or.inr ((separatorTag_one _).2 (boundary_mem_sideInterior (hl i) hs))

theorem separatorTag_right_boundary {G : SimpleGraph α} {U V S : Finset α}
    (hS : Separates G U V S) {s : ℕ} (right : Fin s ↪ α) (hr : ∀ i, right i ∈ V) :
    ∀ i, separatorTag G U V S (right i) = 0 ∨ separatorTag G U V S (right i) = 2 := by
  intro i
  by_cases hs : right i ∈ S
  · exact Or.inl ((separatorTag_zero G U V S _).2 hs)
  · exact Or.inr ((separatorTag_two hS _).2 (boundary_mem_sideInterior (hr i) hs))

/-- Report 98 (3.1), for the actual separator component partition. -/
theorem separator_poolGraphMatrix_eq_LDR {n r s : ℕ}
    (G : SimpleGraph α) (U V S : Finset α) (hS : Separates G U V S)
    (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀ i, left i ∈ U) (hr : ∀ i, right i ∈ V)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) :
    poolGraphMatrix G left right χ W hW =
      leftFactor G (separatorTag G U V S) left (separatorTag_left_boundary left hl) χ W hW *
        (Matrix.diagonal (diagonalFactor G (separatorTag G U V S) χ W hW) *
          rightFactor G (separatorTag G U V S) right (separatorTag_right_boundary hS right hr) χ W hW) :=
  poolGraphMatrix_eq_LDR G _ (separatorTag_aligned hS) left right _ _ χ W hW

end
end GraphMatrices.SeparatorFactorization
