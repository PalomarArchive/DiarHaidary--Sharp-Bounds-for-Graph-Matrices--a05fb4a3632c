import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Algebraic certificates and normal ordering for graph-matrix operators

These statements formalize the exact algebraic certificates and the full sharp
universal operator inequality in report 45, including the continuous functional
calculus, weighted chaining, choice of the optimizing parameter, and scaling.
The earlier normal-ordering bound is retained as an independent algebraic check.
-/

namespace GraphMatrices.OperatorCertificates

section Algebra

variable {A : Type*} [Ring A] [StarRing A]

/-- Adjacent range orthogonality, with no condition on nonadjacent factors. -/
def AdjacentOrthogonal : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => star a * b = 0 ∧ AdjacentOrthogonal (b :: l)

theorem AdjacentOrthogonal.tail {a : A} {l : List A}
    (h : AdjacentOrthogonal (a :: l)) : AdjacentOrthogonal l := by
  cases l with
  | nil => trivial
  | cons b l => exact h.2

/-- The ordered product of the self-adjoint parts. -/
def symmetricProduct (l : List A) : A :=
  (l.map fun a => a + star a).prod

/-- The ordered product of adjoints; this is not the adjoint of the product. -/
def adjointProduct (l : List A) : A := (l.map star).prod

/-- Recursive sum of the `length + 1` surviving normal-ordered words. -/
def normalOrdered : List A → A
  | [] => 1
  | a :: l => a * normalOrdered l + star a * adjointProduct l

theorem star_mul_symmetricProduct {a : A} {l : List A}
    (h : AdjacentOrthogonal (a :: l)) :
    star a * symmetricProduct l = star a * adjointProduct l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hab : star a * b = 0 := h.1
    have hb : AdjacentOrthogonal (b :: l) := h.2
    change star a * ((b + star b) * symmetricProduct l) =
      star a * (star b * adjointProduct l)
    calc
      star a * ((b + star b) * symmetricProduct l) =
          star a * (star b * symmetricProduct l) := by
            rw [← mul_assoc, mul_add, hab, zero_add, mul_assoc]
      _ = star a * (star b * adjointProduct l) := by rw [ih hb]

/-- Exact cancellation of every word having an adjacent adjoint/plain pair. -/
theorem symmetricProduct_eq_normalOrdered {l : List A}
    (h : AdjacentOrthogonal l) : symmetricProduct l = normalOrdered l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a + star a) * symmetricProduct l =
      a * normalOrdered l + star a * adjointProduct l
    rw [add_mul, star_mul_symmetricProduct h, ih h.tail]

/-- Adjacent orthogonality passes to the positive range Gram elements. -/
theorem rangeGram_mul_eq_zero {v w : A} (h : star v * w = 0) :
    (v * star v) * (w * star w) = 0 := by
  calc
    (v * star v) * (w * star w) = v * (star v * w) * star w := by
      simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- The reverse product also vanishes; it is the adjoint of the forward product. -/
theorem rangeGram_mul_eq_zero_reverse {v w : A} (h : star v * w = 0) :
    (w * star w) * (v * star v) = 0 := by
  have hr : star w * v = 0 := by
    have hs := congrArg star h
    simpa only [star_mul, star_star, star_zero] using hs
  exact rangeGram_mul_eq_zero hr

/-- The plus-sign positive-factor certificate, before insertion of a real scalar. -/
theorem plus_certificate (v : A) :
    (1 + v) * star (1 + v) = 1 + v * star v + (v + star v) := by
  simp only [star_add, star_one]
  noncomm_ring

/-- The minus-sign positive-factor certificate. -/
theorem minus_certificate (v : A) :
    (1 - v) * star (1 - v) = 1 + v * star v - (v + star v) := by
  simp only [star_sub, star_one]
  noncomm_ring

end Algebra

section RealAlgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Report 45's certificate, with the scalar written as `r` instead of `sqrt t`. -/
theorem real_plus_certificate (v : A) (r : ℝ) :
    (1 + r • v) * star (1 + r • v) =
      1 + (r * r) • (v * star v) + r • (v + star v) := by
  rw [plus_certificate]
  simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add]

theorem real_minus_certificate (v : A) (r : ℝ) :
    (1 - r • v) * star (1 - r • v) =
      1 + (r * r) • (v * star v) - r • (v + star v) := by
  rw [minus_certificate]
  simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add]

omit [StarModule ℝ A] in
/-- Multiplication of consecutive weights requires no spectral theorem. -/
theorem adjacent_weight_product (v w : A) (t : ℝ) (h : star v * w = 0) :
    (1 + t • (v * star v)) * (1 + t • (w * star w)) =
      1 + t • (v * star v + w * star w) := by
  rw [add_mul, one_mul, mul_add, mul_one]
  simp only [smul_mul_assoc, mul_smul_comm,
    rangeGram_mul_eq_zero h, smul_zero, add_zero, smul_add]
  abel

end RealAlgebra

section OrderedCertificates

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
  [PartialOrder A] [StarOrderedRing A]

theorem real_plus_certificate_nonneg (v : A) (r : ℝ) :
    0 ≤ 1 + (r * r) • (v * star v) + r • (v + star v) := by
  rw [← real_plus_certificate]
  exact mul_star_self_nonneg _

theorem real_minus_certificate_nonneg (v : A) (r : ℝ) :
    0 ≤ 1 + (r * r) • (v * star v) - r • (v + star v) := by
  rw [← real_minus_certificate]
  exact mul_star_self_nonneg _

end OrderedCertificates

section WeightedNormCertificate

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

/-- The usual two-sided order criterion for the norm of a self-adjoint element. -/
theorem norm_le_one_of_order_bounds {a : A} (ha : IsSelfAdjoint a)
    (hl : -(1 : A) ≤ a) (hu : a ≤ 1) : ‖a‖ ≤ 1 := by
  have hu' : a ≤ algebraMap ℝ A 1 := by simpa using hu
  have hl' : algebraMap ℝ A (-1) ≤ a := by simpa using hl
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum ha with h | h
  · exact (le_algebraMap_iff_spectrum_le ha).mp hu' _ h
  · have hh := (algebraMap_le_iff_le_spectrum ha).mp hl' _ h
    linarith

/-- The weighted one-factor norm estimate of report 45, proved from positivity.

The hypotheses on `x` say exactly that it is a self-adjoint inverse square-root
weight.  Its construction is separate from this theorem, and no norm estimate
is assumed as a hypothesis.
-/
theorem norm_weighted_symmetrization_le (v x : A) (r : ℝ) (hr : 0 < r)
    (hx : IsSelfAdjoint x)
    (hweight : x * (1 + (r * r) • (v * star v)) * x = 1) :
    ‖x * (v + star v) * x‖ ≤ r⁻¹ := by
  let k : A := r • (x * (v + star v) * x)
  have hplus : 0 ≤ (1 : A) + k := by
    have hp := hx.conjugate_nonneg (real_plus_certificate_nonneg v r)
    rw [mul_add, add_mul, hweight, mul_smul_comm, smul_mul_assoc] at hp
    exact hp
  have hminus : 0 ≤ (1 : A) - k := by
    have hm := hx.conjugate_nonneg (real_minus_certificate_nonneg v r)
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hweight] using hm
  have hk : IsSelfAdjoint k := by
    dsimp [k]
    rw [isSelfAdjoint_iff]
    simp only [star_smul, star_trivial, star_mul, star_add, star_star, hx.star_eq]
    congr 1
    rw [add_comm (star v) v, mul_assoc]
  have hnorm : ‖k‖ ≤ 1 := norm_le_one_of_order_bounds hk
    (neg_le_iff_add_nonneg.mpr (by simpa only [add_comm] using hplus))
    (sub_nonneg.mp hminus)
  have hscaled : r * ‖x * (v + star v) * x‖ ≤ 1 := by
    simpa only [k, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hnorm
  have hdiv : ‖x * (v + star v) * x‖ ≤ 1 / r := (le_div_iff₀ hr).2
    (by simpa only [mul_comm] using hscaled)
  simpa only [one_div] using hdiv

/-- The strictly positive weight used in the analytic certificate. -/
noncomputable def inverseSqrtWeight (v : A) (r : ℝ) : A :=
  CFC.rpow (1 + (r * r) • (v * star v)) (-(1 / 2) : ℝ)

/-- The actual inverse-square-root weight satisfies the one-factor bound;
existence of the weight is supplied by Mathlib's continuous functional calculus. -/
theorem norm_inverseSqrtWeight_symmetrization_le (v : A) (r : ℝ) (hr : 0 < r) :
    ‖inverseSqrtWeight v r * (v + star v) * inverseSqrtWeight v r‖ ≤ r⁻¹ := by
  have hp : 0 ≤ (r * r) • (v * star v) :=
    smul_nonneg (mul_self_nonneg r) (mul_star_self_nonneg v)
  have hd : IsStrictlyPositive (1 + (r * r) • (v * star v)) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨add_nonneg zero_le_one hp,
      CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hp)⟩
  exact norm_weighted_symmetrization_le v (inverseSqrtWeight v r) r hr
    (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg)
    (CFC.conjugate_rpow_neg_one_half _ hd)

/-- Positive square-root weight paired with `inverseSqrtWeight`. -/
noncomputable def sqrtWeight (v : A) (r : ℝ) : A :=
  CFC.sqrt (1 + (r * r) • (v * star v))

omit [Nontrivial A] in
theorem weight_strictlyPositive (v : A) (r : ℝ) :
    IsStrictlyPositive (1 + (r * r) • (v * star v)) := by
  have hp : 0 ≤ (r * r) • (v * star v) :=
    smul_nonneg (mul_self_nonneg r) (mul_star_self_nonneg v)
  exact IsStrictlyPositive.iff_of_unital.mpr ⟨add_nonneg zero_le_one hp,
    CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right hp)⟩

omit [Nontrivial A] in
theorem sqrtWeight_mul_inverse (v : A) (r : ℝ) :
    sqrtWeight v r * inverseSqrtWeight v r = 1 := by
  unfold sqrtWeight inverseSqrtWeight
  rw [CFC.sqrt_eq_rpow]
  exact CFC.rpow_mul_rpow_neg (1 / 2) (weight_strictlyPositive v r)

omit [Nontrivial A] in
theorem inverse_mul_sqrtWeight (v : A) (r : ℝ) :
    inverseSqrtWeight v r * sqrtWeight v r = 1 := by
  unfold sqrtWeight inverseSqrtWeight
  rw [CFC.sqrt_eq_rpow]
  exact CFC.rpow_neg_mul_rpow (1 / 2) (weight_strictlyPositive v r)

theorem norm_sqrtWeight_le (v : A) (r : ℝ) (hv : ‖v‖ ≤ 1) :
    ‖sqrtWeight v r‖ ≤ Real.sqrt (1 + r * r) := by
  unfold sqrtWeight
  rw [CFC.norm_sqrt _ (weight_strictlyPositive v r).nonneg]
  apply Real.sqrt_le_sqrt
  calc
    ‖1 + (r * r) • (v * star v)‖ ≤ ‖(1 : A)‖ + ‖(r * r) • (v * star v)‖ :=
      norm_add_le _ _
    _ = 1 + (r * r) * (‖v‖ * ‖v‖) := by
      simp only [norm_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg r),
        CStarRing.norm_self_mul_star]
    _ ≤ 1 + r * r := by
      have hvv : ‖v‖ * ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
      nlinarith [mul_self_nonneg r]

omit [Nontrivial A] in
theorem norm_adjacent_gram_sum_le_one (v w : A)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : star v * w = 0) :
    ‖v * star v + w * star w‖ ≤ 1 := by
  rw [(IsSelfAdjoint.of_nonneg (mul_star_self_nonneg v)).norm_add_eq_max
    (IsSelfAdjoint.of_nonneg (mul_star_self_nonneg w)) (rangeGram_mul_eq_zero h)]
  simp only [max_le_iff, CStarRing.norm_self_mul_star]
  constructor <;> nlinarith [norm_nonneg v, norm_nonneg w]

theorem norm_adjacent_weight_product_le (v w : A) (r : ℝ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : star v * w = 0) :
    ‖(1 + (r * r) • (v * star v)) * (1 + (r * r) • (w * star w))‖ ≤
      1 + r * r := by
  rw [adjacent_weight_product v w (r * r) h]
  calc
    ‖1 + (r * r) • (v * star v + w * star w)‖ ≤
        ‖(1 : A)‖ + ‖(r * r) • (v * star v + w * star w)‖ := norm_add_le _ _
    _ = 1 + (r * r) * ‖v * star v + w * star w‖ := by
      simp only [norm_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg r)]
    _ ≤ 1 + r * r := by
      have hg := norm_adjacent_gram_sum_le_one v w hv hw h
      nlinarith [mul_self_nonneg r]

omit [Nontrivial A] in
theorem sqrtWeight_selfAdjoint (v : A) (r : ℝ) : IsSelfAdjoint (sqrtWeight v r) :=
  IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)

omit [Nontrivial A] in
theorem sqrtWeight_mul_self (v : A) (r : ℝ) :
    sqrtWeight v r * sqrtWeight v r = 1 + (r * r) • (v * star v) :=
  CFC.sqrt_mul_sqrt_self _ (weight_strictlyPositive v r).nonneg

omit [Nontrivial A] in
theorem sqrtWeight_commute {v w : A} (r : ℝ) (h : star v * w = 0) :
    Commute (sqrtWeight v r) (sqrtWeight w r) := by
  have hr : star w * v = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star h
  have hd : Commute (1 + (r * r) • (v * star v)) (1 + (r * r) • (w * star w)) := by
    change (1 + (r * r) • (v * star v)) * (1 + (r * r) • (w * star w)) = _
    rw [adjacent_weight_product v w (r * r) h, adjacent_weight_product w v (r * r) hr,
      add_comm (v * star v) (w * star w)]
  simpa only [sqrtWeight, CFC.sqrt_eq_cfc] using
    ((hd.cfc_nnreal NNReal.sqrt).symm.cfc_nnreal NNReal.sqrt).symm

/-- The sharp adjacent weight estimate in report 45. -/
theorem norm_adjacent_sqrtWeight_le (v w : A) (r : ℝ)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : star v * w = 0) :
    ‖sqrtWeight v r * sqrtWeight w r‖ ≤ Real.sqrt (1 + r * r) := by
  have hc := sqrtWeight_commute r h
  have hsa : IsSelfAdjoint (sqrtWeight v r * sqrtWeight w r) :=
    ((sqrtWeight_selfAdjoint v r).commute_iff (sqrtWeight_selfAdjoint w r)).mp hc
  have hid : (sqrtWeight v r * sqrtWeight w r) * (sqrtWeight v r * sqrtWeight w r) =
      (1 + (r * r) • (v * star v)) * (1 + (r * r) • (w * star w)) := by
    calc
      _ = (sqrtWeight v r * sqrtWeight v r) * (sqrtWeight w r * sqrtWeight w r) := by
        simp only [mul_assoc]
        rw [← mul_assoc (sqrtWeight w r) (sqrtWeight v r), hc.eq.symm, mul_assoc]
      _ = _ := by rw [sqrtWeight_mul_self, sqrtWeight_mul_self]
  have hsq : ‖sqrtWeight v r * sqrtWeight w r‖ ^ 2 ≤ 1 + r * r := by
    rw [← hsa.norm_mul_self, hid]
    exact norm_adjacent_weight_product_le v w r hv hw h
  have hh : (Real.sqrt (1 + r * r)) ^ 2 = 1 + r * r :=
    Real.sq_sqrt (by nlinarith [mul_self_nonneg r])
  nlinarith [Real.sqrt_nonneg (1 + r * r), norm_nonneg (sqrtWeight v r * sqrtWeight w r)]

omit [Nontrivial A] in
theorem inverse_weighted_chain_factorization (v w : A) (l : List A) (r : ℝ) :
    inverseSqrtWeight v r * symmetricProduct (v :: w :: l) =
      (inverseSqrtWeight v r * (v + star v) * inverseSqrtWeight v r) *
      (sqrtWeight v r * sqrtWeight w r) *
      (inverseSqrtWeight w r * symmetricProduct (w :: l)) := by
  symm
  calc
    _ = (inverseSqrtWeight v r * (v + star v)) *
        (inverseSqrtWeight v r * sqrtWeight v r) *
        (sqrtWeight w r * inverseSqrtWeight w r) * symmetricProduct (w :: l) := by
      simp only [mul_assoc]
    _ = inverseSqrtWeight v r * symmetricProduct (v :: w :: l) := by
      rw [inverse_mul_sqrtWeight, sqrtWeight_mul_inverse]
      simp only [mul_one, mul_assoc, symmetricProduct, List.map_cons, List.prod_cons]

/-- The strengthened induction estimate that chains the weighted factors. -/
theorem norm_inverse_weighted_chain_le (r : ℝ) (hr : 0 < r) (v : A) (l : List A)
    (h : AdjacentOrthogonal (v :: l)) (hc : ∀ a ∈ v :: l, ‖a‖ ≤ 1) :
    ‖inverseSqrtWeight v r * symmetricProduct (v :: l)‖ ≤
      (Real.sqrt (1 + r * r) / r) ^ (l.length + 1) := by
  induction l generalizing v with
  | nil =>
    have hid : inverseSqrtWeight v r * symmetricProduct [v] =
        (inverseSqrtWeight v r * (v + star v) * inverseSqrtWeight v r) * sqrtWeight v r := by
      rw [mul_assoc (inverseSqrtWeight v r * (v + star v)), inverse_mul_sqrtWeight]
      simp [symmetricProduct]
    rw [hid]
    calc
      _ ≤ ‖inverseSqrtWeight v r * (v + star v) * inverseSqrtWeight v r‖ *
          ‖sqrtWeight v r‖ := norm_mul_le _ _
      _ ≤ r⁻¹ * Real.sqrt (1 + r * r) := mul_le_mul
        (norm_inverseSqrtWeight_symmetrization_le v r hr)
        (norm_sqrtWeight_le v r (hc v (by simp))) (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _ = (Real.sqrt (1 + r * r) / r) ^ (([] : List A).length + 1) := by
        simp [div_eq_mul_inv, mul_comm]
  | cons w l ih =>
    have htail := ih w h.2 (fun a ha => hc a (List.mem_cons_of_mem v ha))
    rw [inverse_weighted_chain_factorization]
    calc
      _ ≤ (‖inverseSqrtWeight v r * (v + star v) * inverseSqrtWeight v r‖ *
          ‖sqrtWeight v r * sqrtWeight w r‖) *
          ‖inverseSqrtWeight w r * symmetricProduct (w :: l)‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (r⁻¹ * Real.sqrt (1 + r * r)) *
          (Real.sqrt (1 + r * r) / r) ^ (l.length + 1) := by
        apply mul_le_mul
        · exact mul_le_mul (norm_inverseSqrtWeight_symmetrization_le v r hr)
            (norm_adjacent_sqrtWeight_le v w r (hc v (by simp)) (hc w (by simp)) h.1)
            (norm_nonneg _) (inv_nonneg.mpr hr.le)
        · exact htail
        · exact norm_nonneg _
        · exact mul_nonneg (inv_nonneg.mpr hr.le) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (1 + r * r) / r) ^ ((w :: l).length + 1) := by
        simp only [List.length_cons, pow_succ, div_eq_mul_inv]
        ring

/-- The full parameterized sharp chaining inequality for contractions. -/
theorem norm_contraction_chain_parameter_bound (r : ℝ) (hr : 0 < r)
    (v : A) (l : List A) (h : AdjacentOrthogonal (v :: l))
    (hc : ∀ a ∈ v :: l, ‖a‖ ≤ 1) :
    ‖symmetricProduct (v :: l)‖ ≤ Real.sqrt (1 + r * r) *
      (Real.sqrt (1 + r * r) / r) ^ (l.length + 1) := by
  have hid : symmetricProduct (v :: l) = sqrtWeight v r *
      (inverseSqrtWeight v r * symmetricProduct (v :: l)) := by
    rw [← mul_assoc, sqrtWeight_mul_inverse, one_mul]
  rw [hid]
  exact (norm_mul_le _ _).trans (mul_le_mul
    (norm_sqrtWeight_le v r (hc v (by simp)))
    (norm_inverse_weighted_chain_le r hr v l h hc)
    (norm_nonneg _) (Real.sqrt_nonneg _))

/-- The sharp constant from report 45.  Only its positive-length uses matter here. -/
noncomputable def sharpConstant (m : ℕ) : ℝ :=
  Real.sqrt (((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m)

theorem parameter_at_sqrt_length (m : ℕ) (hm : 0 < m) :
    (Real.sqrt (1 + (m : ℝ)) *
      (Real.sqrt (1 + (m : ℝ)) / Real.sqrt (m : ℝ)) ^ m) ^ 2 =
      ((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m := by
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1 : 0 ≤ 1 + (m : ℝ) := by positivity
  rw [mul_pow, Real.sq_sqrt hm1, ← pow_mul, Nat.mul_comm m 2, pow_mul,
    div_pow, Real.sq_sqrt hm1, Real.sq_sqrt hm0, div_pow, ← mul_div_assoc]
  congr 1
  rw [add_comm (1 : ℝ) (m : ℝ), pow_succ]
  ring

/-- Report 45's sharp constant, for contractions of any positive chain length. -/
theorem norm_contraction_chain_sharp (v : A) (l : List A)
    (h : AdjacentOrthogonal (v :: l)) (hc : ∀ a ∈ v :: l, ‖a‖ ≤ 1) :
    ‖symmetricProduct (v :: l)‖ ≤ sharpConstant (l.length + 1) := by
  let m : ℕ := l.length + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsqrt : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt hmreal.le
  have hb := norm_contraction_chain_parameter_bound (Real.sqrt (m : ℝ))
    (Real.sqrt_pos.2 hmreal) v l h hc
  rw [hsqrt] at hb
  have hbsq := pow_le_pow_left₀ (norm_nonneg (symmetricProduct (v :: l))) hb 2
  have hsq : ‖symmetricProduct (v :: l)‖ ^ 2 ≤
      ((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m := by
    change ‖symmetricProduct (v :: l)‖ ^ 2 ≤
      (Real.sqrt (1 + (m : ℝ)) * (Real.sqrt (1 + (m : ℝ)) / Real.sqrt (m : ℝ)) ^ m) ^ 2 at hbsq
    rwa [parameter_at_sqrt_length m hm] at hbsq
  have hpos : 0 ≤ ((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m := by positivity
  have hroot := Real.sq_sqrt hpos
  have hrootnonneg := Real.sqrt_nonneg (((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m)
  change ‖symmetricProduct (v :: l)‖ ≤
    Real.sqrt (((m : ℝ) + 1) ^ (m + 1) / (m : ℝ) ^ m)
  nlinarith [norm_nonneg (symmetricProduct (v :: l))]

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem norm_normalize_le_one (v : A) : ‖NormedSpace.normalize v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (NormedSpace.norm_normalize hv).le

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem normalize_preserves_adjacency (l : List A) :
    AdjacentOrthogonal l → AdjacentOrthogonal (l.map NormedSpace.normalize) := by
  induction l with
  | nil => intro _; trivial
  | cons a l ih =>
    intro h
    cases l with
    | nil => trivial
    | cons b l =>
      constructor
      · simp only [NormedSpace.normalize, star_smul, star_trivial, smul_mul_assoc,
          mul_smul_comm, h.1, smul_zero]
      · exact ih h.2

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
theorem symmetricProduct_normalize (l : List A) :
    symmetricProduct l = (l.map norm).prod • symmetricProduct (l.map NormedSpace.normalize) := by
  induction l with
  | nil => simp [symmetricProduct]
  | cons a l ih =>
    have has : ‖a‖ • star (NormedSpace.normalize a) = star a := by
      simpa only [star_smul, star_trivial] using congrArg star (NormedSpace.norm_smul_normalize a)
    have ha : a + star a = ‖a‖ • (NormedSpace.normalize a + star (NormedSpace.normalize a)) := by
      rw [smul_add, NormedSpace.norm_smul_normalize, has]
    change (a + star a) * symmetricProduct l =
      (‖a‖ * (l.map norm).prod) •
        ((NormedSpace.normalize a + star (NormedSpace.normalize a)) *
          symmetricProduct (l.map NormedSpace.normalize))
    rw [ha, ih]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (l.map norm).prod ‖a‖]

/-- The complete report 45 universal sharp operator inequality.

There are no contraction assumptions, no hypotheses on nonadjacent operators,
and no omitted zero-factor case: normalization handles zero factors directly.
-/
theorem norm_operator_chain_sharp (v : A) (l : List A)
    (h : AdjacentOrthogonal (v :: l)) :
    ‖symmetricProduct (v :: l)‖ ≤ sharpConstant (l.length + 1) * ((v :: l).map norm).prod := by
  have hn := normalize_preserves_adjacency (v :: l) h
  have hc : ∀ a ∈ NormedSpace.normalize v :: l.map NormedSpace.normalize, ‖a‖ ≤ 1 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact norm_normalize_le_one v
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact norm_normalize_le_one b
  have hs := norm_contraction_chain_sharp (NormedSpace.normalize v)
    (l.map NormedSpace.normalize) hn hc
  have hp : 0 ≤ ((v :: l).map norm).prod := List.prod_nonneg (by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg b)
  calc
    ‖symmetricProduct (v :: l)‖ = ((v :: l).map norm).prod *
        ‖symmetricProduct ((v :: l).map NormedSpace.normalize)‖ := by
      conv_lhs => rw [symmetricProduct_normalize]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
    _ ≤ ((v :: l).map norm).prod * sharpConstant (l.length + 1) :=
      mul_le_mul_of_nonneg_left (by simpa only [List.length_map, List.map_cons] using hs) hp
    _ = sharpConstant (l.length + 1) * ((v :: l).map norm).prod := mul_comm _ _

end WeightedNormCertificate

section NormBound

variable {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A] [NormOneClass A]

theorem norm_adjointProduct_le (l : List A) :
    ‖adjointProduct l‖ ≤ (l.map norm).prod := by
  simpa [adjointProduct, List.map_map, Function.comp_def] using (l.map star).norm_prod_le

/-- Triangle inequality for the surviving normal-ordered words. -/
theorem norm_normalOrdered_le (l : List A) :
    ‖normalOrdered l‖ ≤ (l.length + 1 : ℝ) * (l.map norm).prod := by
  induction l with
  | nil => simp [normalOrdered]
  | cons a l ih =>
    calc
      ‖normalOrdered (a :: l)‖ ≤
          ‖a * normalOrdered l‖ + ‖star a * adjointProduct l‖ := norm_add_le _ _
      _ ≤ ‖a‖ * ‖normalOrdered l‖ + ‖a‖ * ‖adjointProduct l‖ := by
        simpa only [norm_star] using add_le_add
          (norm_mul_le a (normalOrdered l)) (norm_mul_le (star a) (adjointProduct l))
      _ ≤ ‖a‖ * ((l.length + 1 : ℝ) * (l.map norm).prod) +
          ‖a‖ * (l.map norm).prod :=
        add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg a))
          (mul_le_mul_of_nonneg_left (norm_adjointProduct_le l) (norm_nonneg a))
      _ = ((a :: l).length + 1 : ℝ) * ((a :: l).map norm).prod := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.prod_cons]
        ring

/-- Complete universal operator bound with the older constant `m+1`.

This theorem uses only adjacent orthogonality.  It is deliberately not named or
reported as the sharper `gamma_m` theorem in report 45.
-/
theorem norm_symmetricProduct_le {l : List A} (h : AdjacentOrthogonal l) :
    ‖symmetricProduct l‖ ≤ (l.length + 1 : ℝ) * (l.map norm).prod := by
  rw [symmetricProduct_eq_normalOrdered h]
  exact norm_normalOrdered_le l

end NormBound

section HilbertSpaceSpecialization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

/-- A specialization to the actual Hilbert-space operator norm, not a matrix's
default entry norm.  In this type, `star` is the continuous linear adjoint. -/
theorem norm_hilbertOperator_chain_le {l : List (E →L[ℂ] E)}
    (h : AdjacentOrthogonal l) :
    ‖symmetricProduct l‖ ≤ (l.length + 1 : ℝ) * (l.map norm).prod :=
  norm_symmetricProduct_le h

/-- Report 45's sharp inequality in the actual Hilbert-space operator norm.

The spectral order is an internal proof device.  No order assumptions, bounds
on individual operators, or relations between nonadjacent operators appear in
the theorem statement.
-/
theorem norm_hilbertOperator_chain_sharp (v : E →L[ℂ] E) (l : List (E →L[ℂ] E))
    (h : AdjacentOrthogonal (v :: l)) :
    ‖symmetricProduct (v :: l)‖ ≤ sharpConstant (l.length + 1) * ((v :: l).map norm).prod := by
  let : PartialOrder (E →L[ℂ] E) := CStarAlgebra.spectralOrder (E →L[ℂ] E)
  let : StarOrderedRing (E →L[ℂ] E) := CStarAlgebra.spectralOrderedRing (E →L[ℂ] E)
  exact norm_operator_chain_sharp v l h

end HilbertSpaceSpecialization

end GraphMatrices.OperatorCertificates

#print axioms GraphMatrices.OperatorCertificates.norm_operator_chain_sharp
#print axioms GraphMatrices.OperatorCertificates.norm_hilbertOperator_chain_sharp
