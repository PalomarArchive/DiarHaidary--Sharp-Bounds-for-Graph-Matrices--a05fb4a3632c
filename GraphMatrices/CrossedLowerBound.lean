import GraphMatrices.SpectralNorm

/-! The deterministic localized lower bound for the crossed-edges matrix. -/

namespace GraphMatrices.CrossedEdges

noncomputable section

open scoped BigOperators RealInnerProductSpace
open WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact signed bilinear sum over distinct indices. -/
theorem offDiagonal_double_sum (P : ℝ) (z : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, if i = j then 0 else P - z i - z j) =
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) * P - 2 * ∑ i, z i) := by
  have hpoint (i j : ι) :
      (if i = j then 0 else P - z i - z j) =
        (P - z i - z j) - (if i = j then P - z i - z j else 0) := by
    by_cases hij : i = j <;> simp [hij]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq ι] in
/-- A sign vector has squared Euclidean norm equal to the number of coordinates. -/
theorem sign_vector_norm_sq (x : ι → ℝ) (hx : ∀ i, (x i) ^ 2 = 1) :
    ‖(toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [hx]

/-- This is a finite block estimate with explicit entries and sign test vectors.
No operator norm estimate is assumed. -/
theorem signed_block_lower [Nonempty ι] (P : ℝ) (x y : ι → ℝ)
    (hx : ∀ i, (x i) ^ 2 = 1) (hy : ∀ i, (y i) ^ 2 = 1)
    (B : Matrix ι ι ℝ)
    (hB : ∀ i j, B i j = if i = j then 0 else
      P * x i * y j - y i * y j - x i * x j) :
    ((Fintype.card ι : ℝ) - 1) * (|P| - 2) ≤ spectralNorm B := by
  let h : ℝ := Fintype.card ι
  let S : ℝ := ∑ i, x i * y i
  let vx : EuclideanSpace ℝ ι := toLp 2 x
  let vy : EuclideanSpace ℝ ι := toLp 2 y
  have hhpos : 0 < h := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hhge : 1 ≤ h := by
    change 1 ≤ (Fintype.card ι : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
  have hxnorm : ‖vx‖ ^ 2 = h := sign_vector_norm_sq x hx
  have hynorm : ‖vy‖ ^ 2 = h := sign_vector_norm_sq y hy
  have hn : ‖vx‖ * ‖vy‖ = h := by
    have heq : ‖vx‖ = ‖vy‖ := by
      nlinarith [norm_nonneg vx, norm_nonneg vy]
    rw [heq]
    nlinarith
  have habs (i : ι) : |x i * y i| = 1 := by
    have hs : (x i * y i) ^ 2 = 1 := by rw [mul_pow, hx, hy]; norm_num
    nlinarith [sq_abs (x i * y i), abs_nonneg (x i * y i)]
  have hS : |S| ≤ h := by
    calc
      |S| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = h := by simp [habs, h]
  have hentry (i j : ι) :
      x i * B i j * y j = if i = j then 0 else P - x i * y i - x j * y j := by
    rw [hB]
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, if_neg hij]
      calc
        _ = P * (x i)^2 * (y j)^2 - (x i * y i) * (y j)^2 -
            (x i)^2 * (x j * y j) := by ring
        _ = _ := by rw [hx, hy]; ring
  have hinner : ⟪vx, euclideanOperator B vy⟫ = (h - 1) * (h * P - 2 * S) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, euclideanOperator_apply]
    change (∑ i, (∑ j, B i j * y j) * x i) = _
    simp_rw [Finset.sum_mul]
    have hrew : ∀ i j, B i j * y j * x i =
        if i = j then 0 else P - x i * y i - x j * y j := by
      intro i j
      convert hentry i j using 1
      ring
    simp_rw [hrew]
    exact offDiagonal_double_sum P (fun i => x i * y i)
  have hupper := bilinear_le_spectralNorm B vx vy
  rw [hinner] at hupper
  have hupper' : |(h - 1) * (h * P - 2 * S)| ≤ h * spectralNorm B := by
    calc
      _ ≤ ‖vx‖ * spectralNorm B * ‖vy‖ := hupper
      _ = (‖vx‖ * ‖vy‖) * spectralNorm B := by ring
      _ = _ := by rw [hn]
  have htriangle : h * |P| ≤ |h * P - 2 * S| + 2 * |S| := by
    calc
      h * |P| = |h * P| := by rw [abs_mul, abs_of_pos hhpos]
      _ = |(h * P - 2 * S) + 2 * S| := by congr 1; ring
      _ ≤ |h * P - 2 * S| + |2 * S| := abs_add_le _ _
      _ = _ := by rw [abs_mul]; norm_num
  have hk : 0 ≤ h - 1 := sub_nonneg.mpr hhge
  rw [abs_mul, abs_of_nonneg hk] at hupper'
  have ht := mul_le_mul_of_nonneg_left htriangle hk
  have hs := mul_le_mul_of_nonneg_left hS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
  change (h - 1) * (|P| - 2) ≤ spectralNorm B
  apply le_of_mul_le_mul_left (a := h) ?_ hhpos
  nlinarith

/-- The localized block has exactly n-2 coordinate labels. -/
theorem blockIndex_card {n : ℕ} (a d : Fin n) (had : a ≠ d) :
    Fintype.card (BlockIndex a d) = n - 2 := by
  simpa only [not_or, Fintype.card_fin, Fintype.card_subtype_eq_or_eq_of_ne had] using
    Fintype.card_subtype_compl (fun i : Fin n => i = a ∨ i = d)

/-- The corrected deterministic lower bound, pointwise in the two endpoints.
Maximizing over distinct endpoints gives equation (3.1) of report 63. -/
theorem crossed_pointwise_lower {n : ℕ} (hn : 3 ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsSignMatrix W)
    (a d : Fin n) (had : a ≠ d) :
    ((n : ℝ) - 3) * (|(W * W) a d| - 2) ≤ spectralNorm (crossedMatrix W) := by
  have hc : Fintype.card (BlockIndex a d) = n - 2 := blockIndex_card a d had
  have hpos : 0 < Fintype.card (BlockIndex a d) := by rw [hc]; omega
  let : Nonempty (BlockIndex a d) := Fintype.card_pos_iff.mp hpos
  let x : BlockIndex a d → ℝ := fun i => W i.val d
  let y : BlockIndex a d → ℝ := fun i => W a i.val
  have hsign : ∀ i j, i ≠ j → (W i j)^2 = 1 := by
    intro i j hij
    simpa only [pow_two] using hW.sign_sq i j hij
  have hx : ∀ i, (x i)^2 = 1 := fun i => hsign i.val d i.property.2
  have hy : ∀ i, (y i)^2 = 1 := fun i => hsign a i.val (Ne.symm i.property.1)
  have hB (i j : BlockIndex a d) : localizedMatrix W a d i j =
      if i = j then 0 else (W * W) a d * x i * y j - y i * y j - x i * x j := by
    unfold localizedMatrix
    rw [localized_block_entry W hW.diagonal hsign a i.val j.val d had
      i.property.1 i.property.2 j.property.1 j.property.2]
    by_cases hij : i = j
    · subst j
      simp
    · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hij, hval, x, y]
  have hlocal := signed_block_lower ((W * W) a d) x y hx hy (localizedMatrix W a d) hB
  have hcard : (Fintype.card (BlockIndex a d) : ℝ) - 1 = (n : ℝ) - 3 := by
    rw [hc, Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
    ring
  rw [hcard] at hlocal
  exact hlocal.trans (crossed_localized_norm_le W a d)

/-- Largest absolute off-diagonal entry of W². The diagonal is padded by zero,
and the finite maximum is taken in nonnegative reals to cover empty dimensions. -/
def offDiagonalMaximum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ.sup (fun p : Fin n × Fin n => ‖offDiagonalSquare W p.1 p.2‖₊) : NNReal)

/-- Equation (3.1), with the necessary finite-size hypothesis. -/
theorem crossed_maximum_lower {n : ℕ} (hn : 3 ≤ n)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : IsSignMatrix W) :
    ((n : ℝ) - 3) * (offDiagonalMaximum W - 2) ≤ spectralNorm (crossedMatrix W) := by
  have hnpos : 0 < n := by omega
  have hu : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hnpos⟩, ⟨0, hnpos⟩), Finset.mem_univ _⟩
  obtain ⟨⟨a, d⟩, _, heq⟩ := Finset.exists_mem_eq_sup Finset.univ hu
    (fun p : Fin n × Fin n => ‖offDiagonalSquare W p.1 p.2‖₊)
  have hmax : offDiagonalMaximum W = |offDiagonalSquare W a d| := by
    unfold offDiagonalMaximum
    rw [heq]
    simp only [coe_nnnorm, Real.norm_eq_abs]
  by_cases had : a = d
  · have hz : offDiagonalMaximum W = 0 := by rw [hmax]; simp [offDiagonalSquare, had]
    rw [hz]
    have hk : 0 ≤ (n : ℝ) - 3 := by
      have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith [spectralNorm_nonneg (crossedMatrix W)]
  · rw [hmax]
    simpa only [offDiagonalSquare, if_neg had] using crossed_pointwise_lower hn W hW a d had

end

end GraphMatrices.CrossedEdges
