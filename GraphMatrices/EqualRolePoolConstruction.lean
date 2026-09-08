import GraphMatrices.EqualRolePools

/-! The deterministic equal pools exist inside the original ambient label set. -/

namespace GraphMatrices.SeparatorFactorization

noncomputable section
open ColoredSecondMoment
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {m n : ℕ}

def embeddingPoolColor (e : (α × Fin m) ↪ Fin n) (i : Fin n) : Option α :=
  if h : ∃ p, e p = i then some h.choose.1 else none

theorem embeddingPoolColor_eq_some (e : (α × Fin m) ↪ Fin n) (x : α) (i : Fin n) :
    embeddingPoolColor e i = some x ↔ ∃ j, e (x, j) = i := by
  constructor
  · intro hc
    unfold embeddingPoolColor at hc
    split_ifs at hc with h
    · have hx := Option.some.inj hc
      refine ⟨h.choose.2, ?_⟩
      have hp : (x, h.choose.2) = h.choose := by rw [← hx]
      rw [hp]
      exact h.choose_spec
  · rintro ⟨j, hj⟩
    have h : ∃ p, e p = i := ⟨(x, j), hj⟩
    rw [embeddingPoolColor, dif_pos h]
    apply congrArg some
    exact congrArg Prod.fst (e.injective (h.choose_spec.trans hj.symm))

theorem poolSize_embeddingPoolColor (e : (α × Fin m) ↪ Fin n) (x : α) :
    poolSize (embeddingPoolColor e) x = m := by
  have hset : Finset.univ.filter (fun i => embeddingPoolColor e i = some x) =
      Finset.univ.image (fun j : Fin m => e (x, j)) := by
    ext i
    simp [embeddingPoolColor_eq_some]
  unfold poolSize
  rw [hset, Finset.card_image_of_injective]
  · exact Fintype.card_fin m
  · intro i j h
    exact congrArg Prod.snd (e.injective h)

def equalPoolEmbedding (h : Fintype.card α * m ≤ n) : (α × Fin m) ↪ Fin n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

def equalPoolColor (h : Fintype.card α * m ≤ n) : Fin n → Option α :=
  embeddingPoolColor (equalPoolEmbedding h)

theorem equalPoolColor_size (h : Fintype.card α * m ≤ n) (x : α) :
    poolSize (equalPoolColor h) x = m := poolSize_embeddingPoolColor _ x

theorem exists_equal_role_pools (h : Fintype.card α * m ≤ n) :
    ∃ χ : Fin n → Option α, ∀ x, poolSize χ x = m :=
  ⟨equalPoolColor h, equalPoolColor_size h⟩

theorem floor_pools_fit (n : ℕ) : Fintype.card α * (n / Fintype.card α) ≤ n :=
  Nat.mul_div_le n (Fintype.card α)

end
end GraphMatrices.SeparatorFactorization
