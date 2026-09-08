import GraphMatrices.FourierColorProjection

/-! The exact parity test for allowed role blocks and individually forbidden primitive edges. -/

open scoped Classical

namespace GraphMatrices.FourierColorProjection

noncomputable section

variable {I E B : Type*} [Fintype I] [Fintype E] [Fintype B]
  [DecidableEq E] [DecidableEq B]

/-- Allowed edges share one flip per role block; forbidden edges receive individual flips. -/
def partialKey (allow : E → Option B) (e : E) : B ⊕ E :=
  match allow e with
  | some b => Sum.inl b
  | none => Sum.inr e

def partialDemand : B ⊕ E → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

theorem partialKey_eq_inl_iff (allow : E → Option B) (e : E) (b : B) :
    partialKey allow e = Sum.inl b ↔ allow e = some b := by
  cases h : allow e <;> simp [partialKey, h]

theorem partialKey_eq_inr_iff (allow : E → Option B) (e d : E) :
    partialKey allow e = Sum.inr d ↔ allow e = none ∧ e = d := by
  cases h : allow e <;> simp [partialKey, h]

def PartialCoverage (allow : E → Option B) (a : I ↪ E) : Prop :=
  (∀ i, ∃ b, allow (a i) = some b) ∧ (∀ b, ∃ i, allow (a i) = some b)

theorem partialCoverage_of_parity (allow : E → Option B) (a : I ↪ E)
    (hp : ∀ k, Even (blockMultiplicity (partialKey allow ∘ a) k + partialDemand k)) :
    PartialCoverage allow a := by
  constructor
  · intro i
    cases hi : allow (a i) with
    | some b => exact ⟨b, rfl⟩
    | none =>
      have hcard : blockMultiplicity (partialKey allow ∘ a) (Sum.inr (a i)) = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨i, by simp [Function.comp_apply, partialKey_eq_inr_iff, hi]⟩, ?_⟩
        intro j
        apply Subtype.ext
        exact a.injective ((partialKey_eq_inr_iff allow (a j.val) (a i)).mp j.property).2
      have hbad := hp (Sum.inr (a i))
      rw [hcard] at hbad
      norm_num [partialDemand] at hbad
  · intro b
    have hodd : Odd (blockMultiplicity (partialKey allow ∘ a) (Sum.inl b)) := by
      have h := hp (Sum.inl b)
      simp only [partialDemand, Nat.even_iff, Nat.odd_iff] at h ⊢
      omega
    have hpos := hodd.pos
    obtain ⟨i, hi⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨i, (partialKey_eq_inl_iff allow (a i) b).mp hi⟩

theorem parity_of_partialCoverage (allow : E → Option B) (a : I ↪ E)
    (hcard : Fintype.card I = Fintype.card B) (hc : PartialCoverage allow a) :
    ∀ k, Even (blockMultiplicity (partialKey allow ∘ a) k + partialDemand k) := by
  let f : I → B := fun i => Classical.choose (hc.1 i)
  have hf (i : I) : allow (a i) = some (f i) := Classical.choose_spec (hc.1 i)
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨i, hi⟩ := hc.2 b
    exact ⟨i, Option.some.inj ((hf i).symm.trans hi)⟩
  have hinj : Function.Injective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mpr hsurj
  have hkey (i : I) : (partialKey allow ∘ a) i = Sum.inl (f i) := by
    simp [Function.comp_apply, partialKey, hf i]
  intro k
  cases k with
  | inl b =>
    obtain ⟨i, hi⟩ := hsurj b
    have hmult : blockMultiplicity (partialKey allow ∘ a) (Sum.inl b) = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨i, by rw [hkey i, hi]⟩, ?_⟩
      intro j
      apply Subtype.ext
      apply hinj
      have hj := j.property
      rw [hkey j.val] at hj
      exact (Sum.inl.inj hj).trans hi.symm
    norm_num [hmult, partialDemand]
  | inr e =>
    have hmult : blockMultiplicity (partialKey allow ∘ a) (Sum.inr e) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun i => ?_⟩
      have hi := i.property
      rw [hkey i.val] at hi
      cases hi
    norm_num [hmult, partialDemand]

/-- At graph-monomial degree, the actual signed-flip coefficient is exactly zero or one. -/
theorem partial_projection_coefficient (allow : E → Option B) (a : I ↪ E)
    (hcard : Fintype.card I = Fintype.card B) :
    parityProjectionCoefficient (partialKey allow ∘ a) partialDemand =
      if PartialCoverage allow a then 1 else 0 := by
  rw [parityProjectionCoefficient_eq]
  congr 1
  exact propext ⟨partialCoverage_of_parity allow a, parity_of_partialCoverage allow a hcard⟩

end

end GraphMatrices.FourierColorProjection
