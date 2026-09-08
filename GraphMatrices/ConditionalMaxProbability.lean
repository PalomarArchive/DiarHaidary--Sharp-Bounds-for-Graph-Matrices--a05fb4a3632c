import GraphMatrices.ConditionalScalarBounds
import GraphMatrices.FinitePaleyZygmund

/-! Conditional Paley--Zygmund and independent-sample amplification, by finite sums. -/
namespace GraphMatrices.ConditionalMaxProbability
noncomputable section
open scoped BigOperators
open FiniteLaw
attribute [local instance] Classical.propDecidable
variable {Ω Θ I : Type*} [Fintype Ω] [Fintype Θ] [Fintype I] [DecidableEq I]

theorem prob_inter_ge_sub (μ : FiniteLaw Ω) (s t : Set Ω) :
    μ.prob s - μ.prob tᶜ ≤ μ.prob (s ∩ t) := by
  have h : μ.prob s ≤ μ.prob (s ∩ t) + μ.prob tᶜ := by
    rw [prob,prob,prob,←μ.expect_add]
    apply μ.expect_mono
    intro x
    by_cases hs : x∈s <;> by_cases ht : x∈t <;> simp [indicator,hs,ht]
  linarith

theorem independent_prob_exists (ν : FiniteLaw Θ) (s : Set Θ) :
    (independentProduct (fun _ : I => ν)).prob {x | ∃ i, x i ∈ s} =
      1-(1-ν.prob s)^Fintype.card I := by
  let t : Set (I → Θ) := cylinder (fun _ : I => sᶜ)
  have heq : {x : I → Θ | ∃ i, x i∈s} = tᶜ := by
    ext x
    simp [t,cylinder]
  rw [heq,prob_compl,prob_independentProduct_cylinder]
  simp [ν.prob_compl]

theorem independent_prob_exists_ge (ν : FiniteLaw Θ) (s : Set Θ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hp : δ ≤ ν.prob s) :
    1-(1-δ)^Fintype.card I ≤ (independentProduct (fun _ : I => ν)).prob {x | ∃ i, x i∈s} := by
  rw [independent_prob_exists]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr (ν.prob_le_one s)) (by linarith : 1-ν.prob s≤1-δ)
    (Fintype.card I)
  linarith

def conditionalFirst (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ) (η : Ω) : ℝ := ν.expect (f η)
def conditionalSecond (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ) (η : Ω) : ℝ :=
  ν.expect (fun ε => f η ε ^ 2)

def GoodEnvironment (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ) (A T : ℝ) : Set Ω :=
  {η | A/2 ≤ conditionalFirst ν f η ∧ conditionalSecond ν f η < T}

theorem goodEnvironment_prob_ge (μ : FiniteLaw Ω) (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ)
    (hf : ∀ η ε, 0 ≤ f η ε) (A B C T : ℝ) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hfirst : A ≤ μ.expect (conditionalFirst ν f))
    (hsecond : μ.expect (fun η => conditionalFirst ν f η ^ 2) ≤ B)
    (hfourth : μ.expect (conditionalSecond ν f) ≤ C) :
    A^2/(4*B)-C/T ≤ μ.prob (GoodEnvironment ν f A T) := by
  have hZ (η : Ω) : 0 ≤ conditionalFirst ν f η := ν.expect_nonneg (hf η)
  have hW (η : Ω) : 0 ≤ conditionalSecond ν f η := ν.expect_nonneg (fun _ => sq_nonneg _)
  have hp := μ.probability_large_of_moments (conditionalFirst ν f) hZ hA hB hfirst hsecond
  have hm := (μ.markov hW hT).trans (div_le_div_of_nonneg_right hfourth hT.le)
  have hi := prob_inter_ge_sub μ {η | A/2 ≤ conditionalFirst ν f η}
    {η | conditionalSecond ν f η < T}
  have hc : ({η | conditionalSecond ν f η < T} : Set Ω)ᶜ =
      {η | T ≤ conditionalSecond ν f η} := by ext η; simp
  rw [hc] at hi
  change μ.prob {η | A/2 ≤ conditionalFirst ν f η} -
    μ.prob {η | T ≤ conditionalSecond ν f η} ≤ μ.prob (GoodEnvironment ν f A T) at hi
  linarith

theorem goodEnvironment_conditional_tail (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ)
    (hf : ∀ η ε, 0 ≤ f η ε) (A T : ℝ) (hA : 0 < A) (hT : 0 < T)
    (η : Ω) (hη : η ∈ GoodEnvironment ν f A T) :
    A^2/(16*T) ≤ ν.prob {ε | A/4 ≤ f η ε} := by
  have h := ν.probability_large_of_moments (f η) (hf η)
    (show 0 < A/2 by positivity) hT hη.1 hη.2.le
  convert h using 1 <;> ring

/-- A positive mass of good environments gives an amplified actual maximum event. -/
theorem conditional_sample_max_probability (μ : FiniteLaw Ω) (ν : FiniteLaw Θ) (f : Ω → Θ → ℝ)
    (hf : ∀ η ε, 0 ≤ f η ε) (A B C T : ℝ) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hδ : A^2 ≤ 16*T)
    (hfirst : A ≤ μ.expect (conditionalFirst ν f))
    (hsecond : μ.expect (fun η => conditionalFirst ν f η ^ 2) ≤ B)
    (hfourth : μ.expect (conditionalSecond ν f) ≤ C) :
    (A^2/(4*B)-C/T) * (1-(1-A^2/(16*T))^Fintype.card I) ≤
      μ.expect (fun η => (independentProduct (fun _ : I => ν)).prob {x | ∃ i, A/4 ≤ f η (x i)}) := by
  let δ := A^2/(16*T)
  let p := 1-(1-δ)^Fintype.card I
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr hδ
  have hp : 0 ≤ p := by
    dsimp [p]
    have hpow := pow_le_one₀ (n := Fintype.card I) (by linarith : 0 ≤ 1-δ) (by linarith : 1-δ≤1)
    linarith
  have hpoint (η : Ω) : p * indicator (GoodEnvironment ν f A T) η ≤
      (independentProduct (fun _ : I => ν)).prob {x | ∃ i, A/4 ≤ f η (x i)} := by
    by_cases hη : η∈GoodEnvironment ν f A T
    · simp only [indicator,if_pos hη,mul_one]
      exact independent_prob_exists_ge ν {ε | A/4 ≤ f η ε} δ hδ0
        (goodEnvironment_conditional_tail ν f hf A T hA hT η hη)
    · simp only [indicator,if_neg hη,mul_zero]
      exact prob_nonneg _ _
  calc
    _ ≤ μ.prob (GoodEnvironment ν f A T) * p :=
      mul_le_mul_of_nonneg_right (goodEnvironment_prob_ge μ ν f hf A B C T hA hB hT hfirst hsecond hfourth) hp
    _ = μ.expect (fun η => p*indicator (GoodEnvironment ν f A T) η) := by
      rw [μ.expect_smul]
      exact mul_comm _ _
    _ ≤ _ := μ.expect_mono hpoint


theorem expect_centered_sq (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    μ.expect (fun x => (f x-μ.expect f)^2) = μ.expect (fun x => f x^2) - (μ.expect f)^2 := by
  have heq (x : Ω) : (f x-μ.expect f)^2 = f x^2 - 2*μ.expect f*f x + (μ.expect f)^2 := by ring
  rw [μ.expect_congr heq,μ.expect_add,μ.expect_sub,μ.expect_smul,μ.expect_const]
  ring

theorem centered_second_le_gap (μ : FiniteLaw Ω) (f : Ω → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hfirst : A ≤ μ.expect f) (hsecond : μ.expect (fun x => f x^2) ≤ B) :
    μ.expect (fun x => (f x-μ.expect f)^2) ≤ B-A^2 := by
  rw [expect_centered_sq]
  have hsq := pow_le_pow_left₀ hA hfirst 2
  linarith

theorem first_sq_le_bound (μ : FiniteLaw Ω) (f : Ω → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hfirst : A ≤ μ.expect f) (hsecond : μ.expect (fun x => f x^2) ≤ B) :
    A^2 ≤ B := by
  have hcs := μ.expect_mul_sq_le f (fun _ => 1)
  simp only [mul_one,one_pow,μ.expect_const] at hcs
  have hs := pow_le_pow_left₀ hA hfirst 2
  linarith

/-- The conditional sample maximum has an explicit threshold and success probability,
with the auxiliary fourth-moment truncation parameter eliminated. -/
theorem conditional_sample_max_probability_closed (μ : FiniteLaw Ω) (ν : FiniteLaw Θ)
    (f : Ω → Θ → ℝ) (hf : ∀ η ε, 0 ≤ f η ε) (A B C : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hfirst : A ≤ μ.expect (conditionalFirst ν f))
    (hsecond : μ.expect (fun η => conditionalFirst ν f η ^ 2) ≤ B)
    (hfourth : μ.expect (conditionalSecond ν f) ≤ C) :
    A^2/(8*B) * (1-(1-A^4/(128*B*C))^Fintype.card I) ≤
      μ.expect (fun η => (independentProduct (fun _ : I => ν)).prob {x | ∃ i, A/4 ≤ f η (x i)}) := by
  have hAB : A^2 ≤ B := first_sq_le_bound μ (conditionalFirst ν f) A B hA.le hfirst hsecond
  have hJ (η : Ω) : conditionalFirst ν f η ^ 2 ≤ conditionalSecond ν f η := by
    have h := ν.expect_mul_sq_le (f η) (fun _ => 1)
    simpa only [mul_one,one_pow,ν.expect_const,conditionalFirst,conditionalSecond] using h
  have hAC : A^2 ≤ C := first_sq_le_bound μ (conditionalFirst ν f) A C hA.le hfirst
    ((μ.expect_mono hJ).trans hfourth)
  have hABC : A^4 ≤ B*C := by
    have hmul := mul_le_mul hAB hAC (sq_nonneg A) hB.le
    nlinarith
  let T := 8*B*C/A^2
  have hT : 0 < T := by dsimp [T]; positivity
  have hδ : A^2 ≤ 16*T := by
    dsimp [T]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hA)).mpr
    nlinarith
  have h := conditional_sample_max_probability (I := I) μ ν f hf A B C T hA hB hT hδ hfirst hsecond hfourth
  have hρ : A^2/(4*B)-C/T = A^2/(8*B) := by
    dsimp [T]
    field_simp
    ring
  have hprob : A^2/(16*T) = A^4/(128*B*C) := by
    dsimp [T]
    field_simp
    ring
  simpa only [hρ,hprob] using h

end
end GraphMatrices.ConditionalMaxProbability



