import GraphMatrices.ColoredScalarExpectation

/-! Actual conditional Walsh moments and their two-replica parity expansion. -/
namespace GraphMatrices.ConditionalScalarLaw
noncomputable section
open ColoredScalarExpectation
open scoped BigOperators
open scoped Classical
set_option synthInstance.maxSize 512
variable {E A K : Type*} [Fintype E] [DecidableEq E] [Fintype A]
  [Fintype K] [DecidableEq K]

def EvenFamily (S : K → Finset E) : Prop :=
  ∀ e, Even ((Finset.univ.filter (fun i => e ∈ S i)).card)

def splitScalar (S : A → Finset E) (attached : E → Prop) [DecidablePred attached]
    (η ε : E → Bool) : ℝ :=
  ∑ a, Walsh.character ((S a).filter (fun e => ¬attached e)) η *
    Walsh.character ((S a).filter attached) ε

/-- Integrate the attaching-edge signs while holding all internal signs fixed. -/
def conditionalMoment (S : A → Finset E) (attached : E → Prop) [DecidablePred attached] (k : ℕ)
    (η : E → Bool) : ℝ := Walsh.expectation (fun ε => splitScalar S attached η ε ^ k)

def momentTerm (S : A → Finset E) (attached : E → Prop) [DecidablePred attached] (k : ℕ)
    (φ : Fin k → A) (η : E → Bool) : ℝ :=
  (∏ i, Walsh.character ((S (φ i)).filter (fun e => ¬attached e)) η) *
    if EvenFamily (fun i => (S (φ i)).filter attached) then 1 else 0

theorem splitScalar_pow_expand (S : A → Finset E) (attached : E → Prop) [DecidablePred attached]
    (k : ℕ) (η ε : E → Bool) :
    splitScalar S attached η ε ^ k =
      ∑ φ : Fin k → A,
        (∏ i, Walsh.character ((S (φ i)).filter (fun e => ¬attached e)) η) *
        (∏ i, Walsh.character ((S (φ i)).filter attached) ε) := by
  have h := Fintype.prod_sum (fun (_ : Fin k) a =>
    Walsh.character ((S a).filter (fun e => ¬attached e)) η *
      Walsh.character ((S a).filter attached) ε)
  simpa only [splitScalar,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_mul_distrib] using h

theorem conditionalMoment_expand (S : A → Finset E) (attached : E → Prop) [DecidablePred attached]
    (k : ℕ) (η : E → Bool) :
    conditionalMoment S attached k η = ∑ φ : Fin k → A, momentTerm S attached k φ η := by
  unfold conditionalMoment
  simp_rw [splitScalar_pow_expand]
  rw [expectation_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Walsh.expectation_const_mul,expect_product_characters]
  simp only [momentTerm,EvenFamily]

theorem evenFamily_filter_iff (S : K → Finset E) (p : E → Prop) [DecidablePred p] :
    EvenFamily (fun i => (S i).filter p) ↔ ∀ e, p e → Even ((Finset.univ.filter (fun i => e ∈ S i)).card) := by
  have hc (e : E) : (Finset.univ.filter (fun i => e ∈ (S i).filter p)) =
      if p e then Finset.univ.filter (fun i => e ∈ S i) else ∅ := by
    by_cases he : p e <;> ext i <;> simp [he]
  simp only [EvenFamily,hc]
  constructor
  · intro h e he
    simpa only [if_pos he] using h e
  · intro h e
    by_cases he : p e
    · simpa only [if_pos he] using h e he
    · simp [he]

theorem evenFamily_parts_iff (S : K → Finset E) (p : E → Prop) [DecidablePred p] :
    EvenFamily (fun i => (S i).filter p) ∧
      EvenFamily (fun i => (S i).filter (fun e => ¬p e)) ↔ EvenFamily S := by
  rw [evenFamily_filter_iff S p,evenFamily_filter_iff S (fun e => ¬p e)]
  constructor
  · intro h e
    by_cases he : p e
    · exact h.1 e he
    · exact h.2 e he
  · intro h
    exact ⟨fun e _ => h e,fun e _ => h e⟩

theorem expect_momentTerm (S : A → Finset E) (attached : E → Prop) [DecidablePred attached] (k : ℕ)
    (φ : Fin k → A) :
    Walsh.expectation (momentTerm S attached k φ) =
      if EvenFamily (fun i => S (φ i)) then 1 else 0 := by
  unfold momentTerm
  by_cases ha : EvenFamily (fun i => (S (φ i)).filter attached)
  · simp only [if_pos ha,mul_one]
    rw [expect_product_characters]
    congr 1
    exact propext ((and_iff_right ha).symm.trans (evenFamily_parts_iff _ attached))
  · simp only [if_neg ha,mul_zero,Walsh.expectation,Finset.sum_const_zero,zero_div]
    rw [if_neg (fun h => ha ((evenFamily_parts_iff _ attached).mpr h).1)]

/-- Averaging the conditional moment recovers the original independent-sign moment. -/
theorem expect_conditionalMoment (S : A → Finset E) (attached : E → Prop) [DecidablePred attached] (k : ℕ) :
    Walsh.expectation (conditionalMoment S attached k) =
      Walsh.expectation (fun σ => scalar S σ ^ k) := by
  change Walsh.expectation (fun η => conditionalMoment S attached k η) = _
  simp_rw [conditionalMoment_expand]
  rw [expectation_sum]
  simp_rw [expect_momentTerm]
  rw [scalar_moment_eq_card]
  simp [EvenFamily,Fintype.card_subtype]

abbrev ReplicaSurviving (S : A → Finset E) (attached : E → Prop) [DecidablePred attached] (k : ℕ) :=
  {φ : Bool × Fin k → A //
    (∀ b, EvenFamily (fun i => (S (φ (b,i))).filter attached)) ∧
      EvenFamily (fun i => (S (φ i)).filter (fun e => ¬attached e))}

theorem conditionalMoment_sq_expand (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (k : ℕ) (η : E → Bool) :
    conditionalMoment S attached k η ^ 2 =
      ∑ φ : Bool × Fin k → A, ∏ b : Bool,
        momentTerm S attached k (fun i => φ (b,i)) η := by
  have hp := Fintype.prod_sum (fun (_ : Bool) (φ : Fin k → A) => momentTerm S attached k φ η)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_bool,←conditionalMoment_expand] at hp
  rw [hp]
  exact (Equiv.sum_comp (Equiv.curry Bool (Fin k) A)
    (fun φ => ∏ b : Bool, momentTerm S attached k (φ b) η)).symm

theorem replicaTerm_eq (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (k : ℕ) (φ : Bool × Fin k → A) (η : E → Bool) :
    (∏ b : Bool, momentTerm S attached k (fun i => φ (b,i)) η) =
      if ∀ b, EvenFamily (fun i => (S (φ (b,i))).filter attached)
      then ∏ i : Bool × Fin k, Walsh.character ((S (φ i)).filter (fun e => ¬attached e)) η
      else 0 := by
  by_cases ha : ∀ b, EvenFamily (fun i => (S (φ (b,i))).filter attached)
  · simp only [momentTerm,ha,↓reduceIte,mul_one]
    exact (Fintype.prod_prod_type (fun i : Bool × Fin k =>
      Walsh.character ((S (φ i)).filter (fun e => ¬attached e)) η)).symm
  · rw [if_neg ha]
    push Not at ha
    obtain ⟨b,hb⟩ := ha
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp only [momentTerm,if_neg hb,mul_zero]

theorem expect_replicaTerm (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (k : ℕ) (φ : Bool × Fin k → A) :
    Walsh.expectation (fun η => ∏ b : Bool, momentTerm S attached k (fun i => φ (b,i)) η) =
      if (∀ b, EvenFamily (fun i => (S (φ (b,i))).filter attached)) ∧
        EvenFamily (fun i => (S (φ i)).filter (fun e => ¬attached e)) then 1 else 0 := by
  simp_rw [replicaTerm_eq]
  by_cases ha : ∀ b, EvenFamily (fun i => (S (φ (b,i))).filter attached)
  · simp only [ha,forall_const,true_and,↓reduceIte]
    rw [expect_product_characters]
    simp only [EvenFamily]
  · simp only [if_neg ha,ha,false_and,↓reduceIte,Walsh.expectation,Finset.sum_const_zero,zero_div]

/-- The second moment of the actual conditional moment equals its two-replica count. -/
theorem conditionalMoment_second_eq_card (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (k : ℕ) :
    Walsh.expectation (fun η => conditionalMoment S attached k η ^ 2) =
      (Fintype.card (ReplicaSurviving S attached k) : ℝ) := by
  simp_rw [conditionalMoment_sq_expand]
  rw [expectation_sum]
  simp_rw [expect_replicaTerm]
  simp [ReplicaSurviving,Fintype.card_subtype]

/-- The split expression is literally the original scalar with attached coordinates replaced. -/
theorem splitScalar_eq_mixed (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (η ε : E → Bool) :
    splitScalar S attached η ε = scalar S (fun e => if attached e then ε e else η e) := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [Walsh.character,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hS : e ∈ S a <;> by_cases ha : attached e <;> simp [hS,ha]

end
end GraphMatrices.ConditionalScalarLaw





