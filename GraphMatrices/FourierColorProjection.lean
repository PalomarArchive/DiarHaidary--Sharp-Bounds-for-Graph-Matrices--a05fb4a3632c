import GraphMatrices.RoleColoring
import GraphMatrices.Walsh
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! The role-map combinatorics in the fixed-color Fourier projection. -/

namespace GraphMatrices.FourierColorProjection

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every role is fixed by the boundary compression or incident to an edge. -/
def NoIsolatedInterior (G : SimpleGraph α) (boundary : Set α) : Prop :=
  ∀ x, x ∈ boundary ∨ ∃ y, G.Adj x y

/-- Surjectivity onto unordered target edge blocks. -/
def EdgeSurjective (G : SimpleGraph α) (f : α → α) : Prop :=
  ∀ x y, G.Adj x y → ∃ a b, G.Adj a b ∧ s(f a, f b) = s(x, y)

/-- The explicit data obtained from a surviving monomial. -/
structure SurvivingRoleMap (G : SimpleGraph α) (boundary : Set α) where
  toFun : α → α
  map_adj : ∀ {a b}, G.Adj a b → G.Adj (toFun a) (toFun b)
  edge_surjective : EdgeSurjective G toFun
  fixed_boundary : ∀ x ∈ boundary, toFun x = x

omit [Fintype α] [DecidableEq α] in
theorem roleMap_surjective (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary) :
    Function.Surjective f.toFun := by
  intro x
  rcases hcovered x with hx | ⟨y, hxy⟩
  · exact ⟨x, f.fixed_boundary x hx⟩
  · obtain ⟨a, b, _, heq⟩ := f.edge_surjective x y hxy
    rcases Sym2.eq_iff.mp heq with hab | hba
    · exact ⟨a, hab.1⟩
    · exact ⟨b, hba.2⟩

theorem roleMap_bijective (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary) :
    Function.Bijective f.toFun :=
  ⟨Finite.injective_iff_surjective.mpr (roleMap_surjective G boundary hcovered f),
    roleMap_surjective G boundary hcovered f⟩

theorem roleMap_adj_iff (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary)
    (x y : α) : G.Adj (f.toFun x) (f.toFun y) ↔ G.Adj x y := by
  constructor
  · intro hxy
    obtain ⟨a, b, hab, heq⟩ := f.edge_surjective _ _ hxy
    have hinj := (roleMap_bijective G boundary hcovered f).1
    rcases Sym2.eq_iff.mp heq with heq | heq
    · obtain rfl := hinj heq.1
      obtain rfl := hinj heq.2
      exact hab
    · obtain rfl := hinj heq.1
      obtain rfl := hinj heq.2
      exact hab.symm
  · exact f.map_adj

/-- A surviving role map is an actual graph automorphism, not merely a homomorphism. -/
def roleMapAutomorphism (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary) :
    G ≃g G where
  toEquiv := Equiv.ofBijective f.toFun (roleMap_bijective G boundary hcovered f)
  map_rel_iff' := roleMap_adj_iff G boundary hcovered f _ _

@[simp] theorem roleMapAutomorphism_apply (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary)
    (x : α) : roleMapAutomorphism G boundary hcovered f x = f.toFun x := rfl

theorem roleMapAutomorphism_fixed (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) (f : SurvivingRoleMap G boundary)
    (x : α) (hx : x ∈ boundary) :
    roleMapAutomorphism G boundary hcovered f x = x :=
  f.fixed_boundary x hx

/-- Conversely, every boundary-fixing graph automorphism is a surviving role map. -/
def ofAutomorphism (G : SimpleGraph α) (boundary : Set α) (f : G ≃g G)
    (hfixed : ∀ x ∈ boundary, f x = x) : SurvivingRoleMap G boundary where
  toFun := f
  map_adj h := f.map_adj_iff.mpr h
  edge_surjective x y hxy := by
    refine ⟨f.symm x, f.symm y, f.symm.map_adj_iff.mpr hxy, ?_⟩
    simp
  fixed_boundary := hfixed

@[ext] theorem SurvivingRoleMap.ext {G : SimpleGraph α} {boundary : Set α}
    {f g : SurvivingRoleMap G boundary} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance survivingRoleMapFinite (G : SimpleGraph α) (boundary : Set α) :
    Finite (SurvivingRoleMap G boundary) :=
  Finite.of_injective (fun f : SurvivingRoleMap G boundary => f.toFun)
    (fun _ _ h => SurvivingRoleMap.ext h)

noncomputable instance survivingRoleMapFintype (G : SimpleGraph α) (boundary : Set α) :
    Fintype (SurvivingRoleMap G boundary) := Fintype.ofFinite _

/-- The coefficient multiplicity is exactly the boundary-fixing automorphism type. -/
def survivingRoleMapEquiv (G : SimpleGraph α) (boundary : Set α)
    (hcovered : NoIsolatedInterior G boundary) :
    SurvivingRoleMap G boundary ≃ {f : G ≃g G // ∀ x ∈ boundary, f x = x} where
  toFun f := ⟨roleMapAutomorphism G boundary hcovered f,
    roleMapAutomorphism_fixed G boundary hcovered f⟩
  invFun f := ofAutomorphism G boundary f.val f.property
  left_inv f := by
    apply SurvivingRoleMap.ext
    rfl
  right_inv f := by
    apply Subtype.ext
    ext x
    rfl

section BlockParity

open scoped BigOperators

variable {ι B : Type*} [Fintype ι] [Fintype B] [DecidableEq B]

/-- Number of monomial edges falling in one allowed role block. -/
def blockMultiplicity (block : ι → B) (b : B) : ℕ :=
  Fintype.card {i : ι // block i = b}

theorem product_block_sign (block : ι → B) (τ : B → Bool) :
    (∏ i : ι, Walsh.sign (τ (block i))) =
      ∏ b : B, Walsh.sign (τ b) ^ blockMultiplicity block b := by
  symm
  simpa only [blockMultiplicity, Finset.prod_const, Finset.card_univ] using
    Fintype.prod_fiberwise' block (fun b => Walsh.sign (τ b))

theorem sum_sign_pow (k : ℕ) :
    (∑ b : Bool, Walsh.sign b ^ k) = if Even k then (2 : ℝ) else 0 := by
  by_cases hk : Even k <;> simp [Walsh.sign, neg_one_pow_eq_ite, hk]

/-- Fourier coefficient of the product of all block signs in a monomial. -/
def blockProjectionCoefficient (block : ι → B) : ℝ :=
  Walsh.expectation (fun τ : B → Bool =>
    (∏ b : B, Walsh.sign (τ b)) * ∏ i : ι, Walsh.sign (τ (block i)))

/-- The signed block average retains exactly odd multiplicity in every block. -/
theorem blockProjectionCoefficient_eq (block : ι → B) :
    blockProjectionCoefficient block =
      if ∀ b, Odd (blockMultiplicity block b) then 1 else 0 := by
  classical
  have hfactor (τ : B → Bool) :
      (∏ b : B, Walsh.sign (τ b)) * (∏ i : ι, Walsh.sign (τ (block i))) =
        ∏ b : B, Walsh.sign (τ b) ^ (blockMultiplicity block b + 1) := by
    rw [product_block_sign block τ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    rw [pow_succ, mul_comm]
  unfold blockProjectionCoefficient Walsh.expectation
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun b (t : Bool) =>
    Walsh.sign t ^ (blockMultiplicity block b + 1))]
  simp_rw [sum_sign_pow]
  by_cases hodd : ∀ b, Odd (blockMultiplicity block b)
  · rw [if_pos hodd]
    have heven (b : B) : Even (blockMultiplicity block b + 1) :=
      (hodd b).add_odd odd_one
    simp [heven]
  · rw [if_neg hodd]
    push Not at hodd
    obtain ⟨b, hb⟩ := hodd
    have hn : ¬ Even (blockMultiplicity block b + 1) := by
      simp only [Nat.even_iff, Nat.odd_iff] at hb ⊢
      omega
    have hz : (∏ b : B, if Even (blockMultiplicity block b + 1) then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hn)
    rw [hz, zero_div]

/-- A prescribed Walsh parity on the block variables, including blocks required to be even. -/
def parityProjectionCoefficient (block : ι → B) (demand : B → ℕ) : ℝ :=
  Walsh.expectation (fun τ : B → Bool =>
    (∏ b : B, Walsh.sign (τ b) ^ demand b) * ∏ i : ι, Walsh.sign (τ (block i)))

theorem parityProjectionCoefficient_eq (block : ι → B) (demand : B → ℕ) :
    parityProjectionCoefficient block demand =
      if ∀ b, Even (blockMultiplicity block b + demand b) then 1 else 0 := by
  classical
  have hfactor (τ : B → Bool) :
      (∏ b : B, Walsh.sign (τ b) ^ demand b) *
          (∏ i : ι, Walsh.sign (τ (block i))) =
        ∏ b : B, Walsh.sign (τ b) ^ (blockMultiplicity block b + demand b) := by
    rw [product_block_sign block τ, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    rw [pow_add, mul_comm]
  unfold parityProjectionCoefficient Walsh.expectation
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun b (t : Bool) =>
    Walsh.sign t ^ (blockMultiplicity block b + demand b))]
  simp_rw [sum_sign_pow]
  by_cases hpar : ∀ b, Even (blockMultiplicity block b + demand b)
  · rw [if_pos hpar]
    simp [hpar]
  · rw [if_neg hpar]
    push Not at hpar
    obtain ⟨b, hb⟩ := hpar
    have hz : (∏ b : B, if Even (blockMultiplicity block b + demand b) then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
    rw [hz, zero_div]

/-- If all blocks occur oddly, every block is occupied. -/
theorem block_surjective_of_odd (block : ι → B)
    (hodd : ∀ b, Odd (blockMultiplicity block b)) : Function.Surjective block := by
  intro b
  have hc : 0 < Fintype.card {i : ι // block i = b} := by
    have hm := (hodd b).pos
    exact hm
  obtain ⟨i, hi⟩ := Fintype.card_pos_iff.mp hc
  exact ⟨i, hi⟩

/-- At degree equal to the number of blocks, odd block occupancy means exact bijectivity. -/
theorem block_bijective_of_odd_of_card_eq (block : ι → B)
    (hcard : Fintype.card ι = Fintype.card B)
    (hodd : ∀ b, Odd (blockMultiplicity block b)) : Function.Bijective block := by
  have hsurj := block_surjective_of_odd block hodd
  exact ⟨(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mpr hsurj,
    hsurj⟩

end BlockParity

end

end GraphMatrices.FourierColorProjection
