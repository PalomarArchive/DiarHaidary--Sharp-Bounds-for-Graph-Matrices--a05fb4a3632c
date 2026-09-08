import GraphMatrices.IndependentBlocks
import GraphMatrices.SeparatorGauge

namespace GraphMatrices.IndependentSandwich

noncomputable section
open scoped BigOperators RealInnerProductSpace
open SeparatorGauge FiniteLocalMoments

variable {E I J K : Type*} [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem normalizedColumn_norm_le (A : Matrix I K ℝ) (a : K) :
    ‖normalizedColumn A a‖ ≤ 1 := by
  rw [normalizedColumn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
  by_cases hz : ‖column A a‖ = 0
  · simp [hz]
  · simp [inv_mul_cancel₀ hz]

theorem columnPairing_sum (A : Matrix I K ℝ) (a b : K) :
    columnPairing A a b = ∑ i, A i b * normalizedColumn A a i := by
  simp [columnPairing, PiLp.inner_apply, column_apply, RCLike.inner_apply, mul_comm]

theorem sandwich_bilinear (L : Matrix I K ℝ) (D : K → ℝ) (R : Matrix K J ℝ) (a : K) :
    inner ℝ (normalizedColumn L a)
      (euclideanOperator (L*(Matrix.diagonal D*R)) (normalizedColumn R.transpose a)) =
      ∑ b, D b * columnPairing L a b * columnPairing R.transpose a b := by
  have hM (i : I) (j : J) : (L*(Matrix.diagonal D*R)) i j =
      ∑ b, L i b * (D b * R b j) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_mul]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, euclideanOperator_apply,
    hM, columnPairing_sum, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def signChoice (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signChoice_abs (x : ℝ) : |signChoice x| = 1 := by
  unfold signChoice
  split_ifs <;> norm_num

theorem signChoice_mul (x : ℝ) : signChoice x * x = |x| := by
  unfold signChoice
  split_ifs with hx
  · simp [abs_of_nonneg hx]
  · simp [abs_of_neg (lt_of_not_ge hx)]

theorem signed_sandwich_test_le (L : Matrix I K ℝ) (D : K → ℝ)
    (R : Matrix K J ℝ) (a : K) :
    signChoice (D a) * (∑ b, D b * columnPairing L a b * columnPairing R.transpose a b) ≤
      spectralNorm (L*(Matrix.diagonal D*R)) := by
  rw [← sandwich_bilinear]
  calc
    _ ≤ |signChoice (D a) * inner ℝ (normalizedColumn L a)
      (euclideanOperator (L*(Matrix.diagonal D*R)) (normalizedColumn R.transpose a))| := le_abs_self _
    _ = |inner ℝ (normalizedColumn L a)
      (euclideanOperator (L*(Matrix.diagonal D*R)) (normalizedColumn R.transpose a))| := by
        rw [abs_mul,signChoice_abs,one_mul]
    _ ≤ ‖normalizedColumn L a‖ * spectralNorm (L*(Matrix.diagonal D*R)) * ‖normalizedColumn R.transpose a‖ :=
      bilinear_le_spectralNorm _ _ _
    _ ≤ 1 * spectralNorm (L*(Matrix.diagonal D*R)) * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (normalizedColumn_norm_le L a) (spectralNorm_nonneg _)
      · exact normalizedColumn_norm_le R.transpose a
      · exact norm_nonneg _
      · exact mul_nonneg zero_le_one (spectralNorm_nonneg _)
    _ = _ := by ring

theorem expect_sum_index {Ω T : Type*} [Fintype Ω] [Fintype T]
    (μ : FiniteLaw Ω) (f : T → Ω → ℝ) :
    μ.expect (fun σ => ∑ t, f t σ) = ∑ t, μ.expect (f t) := by
  simp only [FiniteLaw.expect, Finset.mul_sum]
  rw [Finset.sum_comm]

def DependsOnValue {X : Type*} (S : Finset E) (f : (E → Bool) → X) : Prop :=
  ∀ σ τ, (∀ e ∈ S, σ e = τ e) → f σ = f τ

theorem pairing_depends {S : Finset E} {L : (E → Bool) → Matrix I K ℝ}
    (hL : DependsOnValue S L) (a b : K) :
    DependsOn S (fun σ => columnPairing (L σ) a b) := by
  intro σ τ h
  exact congrArg (fun M => columnPairing M a b) (hL σ τ h)

theorem weighted_test_expectation
    (L : (E → Bool) → Matrix I K ℝ) (D : (E → Bool) → K → ℝ)
    (R : (E → Bool) → Matrix K J ℝ) (SL SD SR : Finset E)
    (hL : DependsOnValue SL L) (hD : DependsOnValue SD D) (hR : DependsOnValue SR R)
    (hDL : Disjoint SD SL) (hDR : Disjoint SD SR) (hLR : Disjoint SL SR)
    (a : K) (w : (E → Bool) → ℝ) (hw : DependsOn SD w)
    (hgL : ∀ b, independentSignLaw.expect (fun σ => columnPairing (L σ) a b) =
      if b=a then independentSignLaw.expect (fun σ => ‖column (L σ) a‖) else 0)
    (hgR : ∀ b, independentSignLaw.expect (fun σ => columnPairing (R σ).transpose a b) =
      if b=a then independentSignLaw.expect (fun σ => ‖column (R σ).transpose a‖) else 0) :
    independentSignLaw.expect (fun σ => w σ*signChoice (D σ a)*
      (∑ b, D σ b*columnPairing (L σ) a b*columnPairing (R σ).transpose a b)) =
      independentSignLaw.expect (fun σ => w σ*|D σ a|) *
        independentSignLaw.expect (fun σ => ‖column (L σ) a‖) *
        independentSignLaw.expect (fun σ => ‖column (R σ).transpose a‖) := by
  have hex (σ : E → Bool) : w σ*signChoice (D σ a)*
      (∑ b, D σ b*columnPairing (L σ) a b*columnPairing (R σ).transpose a b) =
      ∑ b, (w σ*signChoice (D σ a)*D σ b)*
        columnPairing (L σ) a b*columnPairing (R σ).transpose a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [FiniteLaw.expect_congr independentSignLaw hex, expect_sum_index]
  have hb (b : K) : independentSignLaw.expect (fun σ =>
      (w σ*signChoice (D σ a)*D σ b)*
        columnPairing (L σ) a b*columnPairing (R σ).transpose a b) =
      independentSignLaw.expect (fun σ => w σ*signChoice (D σ a)*D σ b) *
        (if b=a then independentSignLaw.expect (fun σ => ‖column (L σ) a‖) else 0) *
        (if b=a then independentSignLaw.expect (fun σ => ‖column (R σ).transpose a‖) else 0) := by
    rw [expect_mul_three_of_disjoint (S := SD) (T := SL) (U := SR)
      (by intro σ τ h; change w σ*signChoice (D σ a)*D σ b = _; rw [hw σ τ h,hD σ τ h])
      (pairing_depends hL a b)
      (pairing_depends (fun σ τ h => congrArg Matrix.transpose (hR σ τ h)) a b)
      hDL hDR hLR, hgL b, hgR b]
  simp_rw [hb]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  congr 2
  apply FiniteLaw.expect_congr
  intro σ
  rw [mul_assoc, signChoice_mul]

theorem selected_sandwich_lower
    (L : (E → Bool) → Matrix I K ℝ) (D : (E → Bool) → K → ℝ)
    (R : (E → Bool) → Matrix K J ℝ) (SL SD SR : Finset E)
    (hL : DependsOnValue SL L) (hD : DependsOnValue SD D) (hR : DependsOnValue SR R)
    (hDL : Disjoint SD SL) (hDR : Disjoint SD SR) (hLR : Disjoint SL SR)
    (sel : (E → Bool) → K) (hsel : DependsOnValue SD sel)
    (hgL : ∀ a b, independentSignLaw.expect (fun σ => columnPairing (L σ) a b) =
      if b=a then independentSignLaw.expect (fun σ => ‖column (L σ) a‖) else 0)
    (hgR : ∀ a b, independentSignLaw.expect (fun σ => columnPairing (R σ).transpose a b) =
      if b=a then independentSignLaw.expect (fun σ => ‖column (R σ).transpose a‖) else 0)
    (αL αR : ℝ) (hαL : 0 ≤ αL) (hαR : 0 ≤ αR)
    (hmeanL : ∀ σ, αL ≤ independentSignLaw.expect (fun τ => ‖column (L τ) (sel σ)‖))
    (hmeanR : ∀ σ, αR ≤ independentSignLaw.expect (fun τ => ‖column (R τ).transpose (sel σ)‖)) :
    αL*αR*independentSignLaw.expect (fun σ => |D σ (sel σ)|) ≤
      independentSignLaw.expect (fun σ => spectralNorm (L σ*(Matrix.diagonal (D σ)*R σ))) := by
  classical
  let μ := independentSignLaw (E := E)
  let w (a : K) (σ : E → Bool) : ℝ := if sel σ=a then 1 else 0
  let mL (a : K) := μ.expect (fun σ => ‖column (L σ) a‖)
  let mR (a : K) := μ.expect (fun σ => ‖column (R σ).transpose a‖)
  let test (a : K) (σ : E → Bool) := signChoice (D σ a)*
    (∑ b, D σ b*columnPairing (L σ) a b*columnPairing (R σ).transpose a b)
  have hselSum (σ : E → Bool) (f : K → ℝ) :
      (∑ a, w a σ*f a) = f (sel σ) := by simp [w]
  have htest (a : K) : μ.expect (fun σ => w a σ*test a σ) =
      μ.expect (fun σ => w a σ*|D σ a|)*mL a*mR a := by
    simpa only [test,mul_assoc,μ,mL,mR] using
      weighted_test_expectation L D R SL SD SR hL hD hR hDL hDR hLR a (w a)
        (by intro σ τ h; dsimp [w]; rw [hsel σ τ h]) (hgL a) (hgR a)
  have hm (a : K) : μ.expect (fun σ => (w a σ*|D σ a|)*mL a*mR a) =
      μ.expect (fun σ => w a σ*|D σ a|)*mL a*mR a := by
    simp only [FiniteLaw.expect, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have heq : μ.expect (fun σ => |D σ (sel σ)| *mL (sel σ)*mR (sel σ)) =
      μ.expect (fun σ => test (sel σ) σ) := by
    calc
      _ = μ.expect (fun σ => ∑ a, (w a σ*|D σ a|)*mL a*mR a) := by
        apply μ.expect_congr
        intro σ
        simpa only [mul_assoc] using (hselSum σ (fun a => |D σ a| *mL a*mR a)).symm
      _ = ∑ a, μ.expect (fun σ => w a σ*test a σ) := by
        rw [expect_sum_index]
        apply Finset.sum_congr rfl
        intro a _
        rw [hm a, htest a]
      _ = _ := by
        rw [← expect_sum_index]
        exact μ.expect_congr (fun σ => hselSum σ (fun a => test a σ))
  calc
    _ = μ.expect (fun σ => |D σ (sel σ)| *αL*αR) := by
      rw [← μ.expect_smul (αL*αR)]
      apply μ.expect_congr
      intro σ
      ring
    _ ≤ μ.expect (fun σ => |D σ (sel σ)| *mL (sel σ)*mR (sel σ)) := by
      apply μ.expect_mono
      intro σ
      have hl := hmeanL σ
      have hr := hmeanR σ
      change |D σ (sel σ)| *αL*αR ≤ |D σ (sel σ)| *mL (sel σ)*mR (sel σ)
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      · exact hr
      · exact hαR
      · exact mul_nonneg (abs_nonneg _) (μ.expect_nonneg (fun _ => norm_nonneg _))
    _ = μ.expect (fun σ => test (sel σ) σ) := heq
    _ ≤ _ := μ.expect_mono (fun σ => signed_sandwich_test_le (L σ) (D σ) (R σ) (sel σ))

end
end GraphMatrices.IndependentSandwich

