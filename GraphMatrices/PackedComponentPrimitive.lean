import GraphMatrices.RootedComponentPrimitive
import GraphMatrices.EqualRolePools
import GraphMatrices.IndependentSignPullback

/-! A linear-size separator packing embeds shared internal and independent attaching
sign coordinates into the actual off-diagonal sign matrix. -/

namespace GraphMatrices.RootedComponentPrimitive

noncomputable section
open FloatingComponentScalar OccupationCreation.Colored BoundaryCreation SeparatorFactorization
open scoped Classical

set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (C : FloatingComponent G U V S)
variable {m n : ℕ}

theorem fullPrimitive_eq_implies_primitive_eq
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ τ : RootLabels (n := n) S)
    (p q : Primitive (incident G U V S C) m)
    (h : fullPrimitive G U V S C l ρ p = fullPrimitive G U V S C l τ q) : p = q := by
  have hd : p.1 = q.1 := Subtype.ext (congrArg Sigma.fst h)
  obtain ⟨d, f⟩ := p
  obtain ⟨e, g⟩ := q
  dsimp at hd
  subst e
  apply congrArg (Sigma.mk d)
  funext x
  have hp : (role G U V S C x.val, l x.val (f x)) ∈
      graphPrimitive G (fullPrimitive G U V S C l ρ ⟨d, f⟩) := by
    apply (graphPrimitive_member G _ _ _).mpr
    refine ⟨Sym2.mem_toFinset.mpr ((mem_incident G U V S C d x.val).mp x.property), ?_⟩
    exact (fullPrimitive_label G U V S C l ρ ⟨d, f⟩ x).symm
  rw [h] at hp
  obtain ⟨hx, hfg⟩ := (graphPrimitive_member G _ _ _).mp hp
  apply (l x.val).injective
  exact hfg.trans (fullPrimitive_label G U V S C l τ ⟨d, g⟩ x)

theorem fullPrimitive_root_label
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m) (z : {z // z ∈ S}) (hz : z.val ∈ p.1.val.val) :
    (fullPrimitive G U V S C l ρ p).2 ⟨z.val, Sym2.mem_toFinset.mpr hz⟩ = ρ z := by
  have hn : ¬ ∃ x : Interior G U V S C, role G U V S C x = z.val := by
    rintro ⟨x, hx⟩
    apply x.val.property
    change role G U V S C x ∈ S
    rw [hx]
    exact z.property
  simp only [fullPrimitive, dif_neg hn]

theorem fullPrimitive_eq_implies_root_eq
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ τ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m)
    (h : fullPrimitive G U V S C l ρ p = fullPrimitive G U V S C l τ p)
    (z : {z // z ∈ S}) (hz : z.val ∈ p.1.val.val) : ρ z = τ z := by
  have hp : (z.val, ρ z) ∈ graphPrimitive G (fullPrimitive G U V S C l ρ p) := by
    apply (graphPrimitive_member G _ _ _).mpr
    exact ⟨Sym2.mem_toFinset.mpr hz, (fullPrimitive_root_label G U V S C l ρ p z hz).symm⟩
  rw [h] at hp
  obtain ⟨hz', hv⟩ := (graphPrimitive_member G _ _ _).mp hp
  exact hv.trans (fullPrimitive_root_label G U V S C l τ p z hz)

theorem fullPrimitive_root_invariant
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ τ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m) (hp : ¬ AttachedRole G U V S C p.1) :
    fullPrimitive G U V S C l ρ p = fullPrimitive G U V S C l τ p := by
  apply congrArg (Sigma.mk p.1.val)
  funext y
  have hy : ∃ x : Interior G U V S C, role G U V S C x = y.val := by
    rcases edge_endpoint_component_or_separator G U V S C p.1 y.val
      (Sym2.mem_toFinset.mp y.property) with h | h
    · exact h
    · exact False.elim (hp ⟨y.val, h, Sym2.mem_toFinset.mp y.property⟩)
  simp only [fullPrimitive, dif_pos hy]

theorem uniformEmbedding_eq_implies_full_eq (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x))
    (ρ τ : RootLabels (n := n) S) (hρ : ∀ z, χ (ρ z) = some z.val) (hτ : ∀ z, χ (τ z) = some z.val)
    (p q : Primitive (incident G U V S C) m)
    (h : uniformEmbedding G U V S C χ l hl ρ hρ p = uniformEmbedding G U V S C χ l hl τ hτ q) :
    fullPrimitive G U V S C l ρ p = fullPrimitive G U V S C l τ q := by
  exact congrArg Subtype.val ((PoolPrimitive.embedding G χ).injective h)

theorem uniformEmbedding_root_invariant (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x))
    (ρ τ : RootLabels (n := n) S) (hρ : ∀ z, χ (ρ z) = some z.val) (hτ : ∀ z, χ (τ z) = some z.val)
    (p : Primitive (incident G U V S C) m) (hp : ¬ AttachedRole G U V S C p.1) :
    uniformEmbedding G U V S C χ l hl ρ hρ p = uniformEmbedding G U V S C χ l hl τ hτ p := by
  apply congrArg (PoolPrimitive.embedding G χ)
  apply Subtype.ext
  exact fullPrimitive_root_invariant G U V S C l ρ τ p hp

def packedRoot (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (i : Fin m) : RootLabels (n := n) S := fun z => poolLabel χ hm z.val i

theorem packedRoot_valid (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (i : Fin m) : ∀ z, χ (packedRoot S χ hm i z) = some z.val :=
  fun z => poolLabel_color χ hm z.val i

abbrev PackedPrimitive :=
  {p : Primitive (incident G U V S C) m // ¬ AttachedRole G U V S C p.1} ⊕
    (Fin m × {p : Primitive (incident G U V S C) m // AttachedRole G U V S C p.1})

def packedMap (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (hm0 : 0 < m) (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x)) :
    PackedPrimitive G U V S C (m := m) → OffDiagonalModel.EdgeCoordinate n
  | Sum.inl p => uniformEmbedding G U V S C χ l hl (packedRoot S χ hm ⟨0, hm0⟩)
      (packedRoot_valid S χ hm _) p.val
  | Sum.inr (i, p) => uniformEmbedding G U V S C χ l hl (packedRoot S χ hm i)
      (packedRoot_valid S χ hm _) p.val

theorem packedMap_injective (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (hm0 : 0 < m) (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x)) :
    Function.Injective (packedMap G U V S C χ hm hm0 l hl) := by
  intro p q h
  rcases p with p | ⟨i, p⟩ <;> rcases q with q | ⟨j, q⟩
  · exact congrArg Sum.inl (Subtype.ext ((uniformEmbedding G U V S C χ l hl _ _).injective h))
  · have hf := uniformEmbedding_eq_implies_full_eq G U V S C χ l hl _ _ _ _ p.val q.val h
    have he := fullPrimitive_eq_implies_primitive_eq G U V S C l _ _ p.val q.val hf
    exact False.elim (p.property (he ▸ q.property))
  · have hf := uniformEmbedding_eq_implies_full_eq G U V S C χ l hl _ _ _ _ p.val q.val h
    have he := fullPrimitive_eq_implies_primitive_eq G U V S C l _ _ p.val q.val hf
    exact False.elim (q.property (he ▸ p.property))
  · have hf := uniformEmbedding_eq_implies_full_eq G U V S C χ l hl _ _ _ _ p.val q.val h
    have he := fullPrimitive_eq_implies_primitive_eq G U V S C l _ _ p.val q.val hf
    have hpq : p = q := Subtype.ext he
    subst q
    obtain ⟨z, hzS, hzp⟩ := p.property
    have hr := fullPrimitive_eq_implies_root_eq G U V S C l _ _ p.val hf ⟨z, hzS⟩ hzp
    have hij : i = j := poolLabel_injective χ hm z hr
    subst j
    rfl

/-- All internal signs are shared by the samples, while every attached primitive
in every packed tuple is a different actual unordered edge coordinate. -/
def packedEmbedding (χ : Fin n → Option α) (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m)
    (hm0 : 0 < m) (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x)) :
    PackedPrimitive G U V S C (m := m) ↪ OffDiagonalModel.EdgeCoordinate n :=
  ⟨packedMap G U V S C χ hm hm0 l hl, packedMap_injective G U V S C χ hm hm0 l hl⟩

def samplePrimitive (i : Fin m) (p : Primitive (incident G U V S C) m) :
    PackedPrimitive G U V S C (m := m) :=
  if hp : AttachedRole G U V S C p.1 then Sum.inr (i, ⟨p, hp⟩) else Sum.inl ⟨p, hp⟩

theorem packedEmbedding_samplePrimitive (χ : Fin n → Option α)
    (hm : ∀ x, ColoredSecondMoment.poolSize χ x = m) (hm0 : 0 < m)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x i, χ (l x i) = some (role G U V S C x))
    (i : Fin m) (p : Primitive (incident G U V S C) m) :
    packedEmbedding G U V S C χ hm hm0 l hl (samplePrimitive G U V S C i p) =
      uniformEmbedding G U V S C χ l hl (packedRoot S χ hm i) (packedRoot_valid S χ hm i) p := by
  unfold samplePrimitive
  split_ifs with hp
  · rfl
  · exact uniformEmbedding_root_invariant G U V S C χ l hl (packedRoot S χ hm ⟨0, hm0⟩)
      (packedRoot S χ hm i) (packedRoot_valid S χ hm _) (packedRoot_valid S χ hm _) p hp

end
end GraphMatrices.RootedComponentPrimitive
