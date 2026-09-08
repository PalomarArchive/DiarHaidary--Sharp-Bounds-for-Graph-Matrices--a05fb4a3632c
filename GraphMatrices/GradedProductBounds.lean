import GraphMatrices.GradedVacuumBound
import GraphMatrices.OrderedOccupationProducts

/-! Exact insertion of occupation cutoffs into ordered products.  Every cutoff
below is justified by the grade propagation of the actual factors. -/

namespace GraphMatrices.GradedProductBounds

noncomputable section
open scoped BigOperators Classical
open GradedVacuumBound CriticalFactorization

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem identity_banded (grade : I → ℕ) :
    Banded (1 : Matrix I I ℝ) grade grade 0 := by
  intro i j h
  have hij : i = j := by
    by_contra hn
    simp [Matrix.one_apply, hn] at h
  subst j
  omega

theorem ordered_product_banded (m : ℕ) (A : Fin m → Matrix I I ℝ)
    (grade : I → ℕ) (d : Fin m → ℕ) (hA : ∀ a, Banded (A a) grade grade (d a)) :
    Banded (List.ofFn A).prod grade grade (∑ a, d a) := by
  induction m with
  | zero => simpa using identity_banded grade
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact banded_mul _ _ grade grade grade _ _ (hA 0)
      (ih (fun a => A a.succ) (fun a => d a.succ) (fun a => hA a.succ))

theorem ordered_product_cutoff_apply (m : ℕ) (A : Fin m → Matrix I I ℝ)
    (grade : I → ℕ) (d : Fin m → ℕ) (K : ℕ)
    (hA : ∀ a, Banded (A a) grade grade (d a)) (i j : I)
    (hj : grade j + ∑ a, d a ≤ K) :
    (List.ofFn A).prod i j =
      (List.ofFn (fun a => cutoff (A a) grade K)).prod i j := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hj
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have htail := ih (fun a => A a.succ) (fun a => d a.succ)
      (fun a => hA a.succ) k j (by omega)
    by_cases ht : (List.ofFn (fun a : Fin m => A a.succ)).prod k j = 0
    · rw [← htail, ht]
      simp
    · have hgk := ordered_product_banded m (fun a => A a.succ) grade
        (fun a => d a.succ) (fun a => hA a.succ) k j ht
      by_cases ha : A 0 i k = 0
      · rw [← htail]
        simp [cutoff, maskMatrix, ha]
      · have hgi := hA 0 i k ha
        have hiK : grade i ≤ K := by omega
        have hkK : grade k ≤ K := by omega
        rw [← htail]
        simp [cutoff, maskMatrix, hiK, hkK]

theorem spectralNorm_identity_le : spectralNorm (1 : Matrix I I ℝ) ≤ 1 := by
  have heq : restrictionMatrix (Function.Embedding.refl I) = (1 : Matrix I I ℝ) := by
    ext i j
    simp [restrictionMatrix, Matrix.one_apply]
  rw [← heq]
  exact restrictionMatrix_spectralNorm_le _

theorem spectralNorm_ordered_product_le (m : ℕ) (A : Fin m → Matrix I I ℝ) :
    spectralNorm (List.ofFn A).prod ≤ ∏ a, spectralNorm (A a) := by
  induction m with
  | zero => simpa using (spectralNorm_identity_le (I := I))
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (spectralNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (ih (fun a => A a.succ)) (spectralNorm_nonneg _))

variable {J : Type*} [Fintype J]

theorem finite_product_banded (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (hA : ∀ a, Banded (A a) grade grade (d a)) :
    Banded (finiteProduct A) grade grade (∑ a, d a) := by
  have h := ordered_product_banded (Fintype.card J)
    (fun a => A ((Fintype.equivFin J).symm a)) grade
    (fun a => d ((Fintype.equivFin J).symm a)) (fun a => hA _)
  simpa only [finiteProduct, Equiv.sum_comp] using h

theorem finite_product_cutoff_apply (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (K : ℕ) (hA : ∀ a, Banded (A a) grade grade (d a))
    (i j : I) (hj : grade j + ∑ a, d a ≤ K) :
    finiteProduct A i j = finiteProduct (fun a => cutoff (A a) grade K) i j := by
  apply ordered_product_cutoff_apply (Fintype.card J)
    (fun a => A ((Fintype.equivFin J).symm a)) grade
    (fun a => d ((Fintype.equivFin J).symm a)) K (fun a => hA _) i j
  simpa only [Equiv.sum_comp] using hj

theorem spectralNorm_finiteProduct_le (A : J → Matrix I I ℝ) :
    spectralNorm (finiteProduct A) ≤ ∏ a, spectralNorm (A a) := by
  have h := spectralNorm_ordered_product_le (Fintype.card J)
    (fun a => A ((Fintype.equivFin J).symm a))
  rw [(Fintype.equivFin J).symm.prod_comp (fun a => spectralNorm (A a))] at h
  exact h

/-- The common factor cutoff can be any level containing the input cutoff
plus the sum of all upward grade increments. -/
theorem mask_finiteProduct_eq (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (Kout Kin L : ℕ)
    (hA : ∀ a, Banded (A a) grade grade (d a)) (hL : Kin + ∑ a, d a ≤ L) :
    maskMatrix (finiteProduct A) (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin) =
      maskMatrix (finiteProduct (fun a => cutoff (A a) grade L))
        (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin) := by
  ext i j
  by_cases hi : grade i ≤ Kout <;> by_cases hj : grade j ≤ Kin
  · simp only [maskMatrix, hi, hj, and_self, ↓reduceIte]
    exact finite_product_cutoff_apply A grade d L hA i j (by omega)
  all_goals simp [maskMatrix, hi, hj]

theorem spectralNorm_mask_finiteProduct_le (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (Kout Kin L : ℕ)
    (hA : ∀ a, Banded (A a) grade grade (d a)) (hL : Kin + ∑ a, d a ≤ L) :
    spectralNorm (maskMatrix (finiteProduct A)
      (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin)) ≤
        ∏ a, spectralNorm (cutoff (A a) grade L) := by
  rw [mask_finiteProduct_eq A grade d Kout Kin L hA hL]
  exact (spectralNorm_maskMatrix_le _ _ _).trans (spectralNorm_finiteProduct_le _)

theorem cutoff_finiteProduct_eq (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (K : ℕ) (hA : ∀ a, Banded (A a) grade grade (d a)) :
    cutoff (finiteProduct A) grade K =
      cutoff (finiteProduct (fun a => cutoff (A a) grade (K + ∑ a, d a))) grade K :=
  mask_finiteProduct_eq A grade d K K _ hA le_rfl

theorem spectralNorm_cutoff_finiteProduct_le (A : J → Matrix I I ℝ) (grade : I → ℕ)
    (d : J → ℕ) (K : ℕ) (hA : ∀ a, Banded (A a) grade grade (d a)) :
    spectralNorm (cutoff (finiteProduct A) grade K) ≤
      ∏ a, spectralNorm (cutoff (A a) grade (K + ∑ a, d a)) :=
  spectralNorm_mask_finiteProduct_le A grade d K K _ hA le_rfl

/-- A distinguished first factor (the separator gate in the application) can
be included without enlarging the common cutoff twice. -/
theorem gate_product_cutoff_apply (G : Matrix I I ℝ) (A : J → Matrix I I ℝ)
    (grade : I → ℕ) (g : ℕ) (d : J → ℕ) (L : ℕ)
    (hG : Banded G grade grade g) (hA : ∀ a, Banded (A a) grade grade (d a))
    (i j : I) (hj : grade j + (g + ∑ a, d a) ≤ L) :
    (G * finiteProduct A) i j =
      (cutoff G grade L * finiteProduct (fun a => cutoff (A a) grade L)) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have he := finite_product_cutoff_apply A grade d L hA k j (by omega)
  rw [← he]
  by_cases ht : finiteProduct A k j = 0
  · simp [ht]
  · have hk := finite_product_banded A grade d hA k j ht
    by_cases hg : G i k = 0
    · simp [cutoff, maskMatrix, hg]
    · have hi := hG i k hg
      have hiL : grade i ≤ L := by omega
      have hkL : grade k ≤ L := by omega
      simp [cutoff, maskMatrix, hiL, hkL]

theorem spectralNorm_mask_gate_product_le (G : Matrix I I ℝ) (A : J → Matrix I I ℝ)
    (grade : I → ℕ) (g : ℕ) (d : J → ℕ) (Kout Kin L : ℕ)
    (hG : Banded G grade grade g) (hA : ∀ a, Banded (A a) grade grade (d a))
    (hL : Kin + (g + ∑ a, d a) ≤ L) :
    spectralNorm (maskMatrix (G * finiteProduct A)
      (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin)) ≤
      spectralNorm (cutoff G grade L) * ∏ a, spectralNorm (cutoff (A a) grade L) := by
  have he : maskMatrix (G * finiteProduct A)
        (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin) =
      maskMatrix (cutoff G grade L * finiteProduct (fun a => cutoff (A a) grade L))
        (fun i => grade i ≤ Kout) (fun j => grade j ≤ Kin) := by
    ext i j
    by_cases hi : grade i ≤ Kout <;> by_cases hj : grade j ≤ Kin
    · simp only [maskMatrix, hi, hj, and_self, ↓reduceIte]
      exact gate_product_cutoff_apply G A grade g d L hG hA i j (by omega)
    all_goals simp [maskMatrix, hi, hj]
  rw [he]
  exact (spectralNorm_maskMatrix_le _ _ _).trans ((spectralNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (spectralNorm_finiteProduct_le _)
      (spectralNorm_nonneg _)))

section Rectangular

variable {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R]
  [DecidableEq P] [DecidableEq Q] [DecidableEq R]

theorem mul_cutoff_apply (A : Matrix I P ℝ) (B : Matrix P Q ℝ)
    (gI : I → ℕ) (gP : P → ℕ) (gQ : Q → ℕ) (a b L : ℕ)
    (hA : Banded A gI gP a) (hB : Banded B gP gQ b)
    (i : I) (j : Q) (hj : gQ j + (a+b) ≤ L) :
    (A*B) i j =
      (maskMatrix A (fun i => gI i ≤ L) (fun k => gP k ≤ L) *
        maskMatrix B (fun k => gP k ≤ L) (fun j => gQ j ≤ L)) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ha : A i k = 0
  · simp [maskMatrix, ha]
  · by_cases hb : B k j = 0
    · simp [maskMatrix, hb]
    · have hi := hA i k ha
      have hk := hB k j hb
      have hiL : gI i ≤ L := by omega
      have hkL : gP k ≤ L := by omega
      have hjL : gQ j ≤ L := by omega
      simp [maskMatrix, hiL, hkL, hjL]

theorem triple_cutoff_apply (A : Matrix I P ℝ) (B : Matrix P Q ℝ) (C : Matrix Q R ℝ)
    (gI : I → ℕ) (gP : P → ℕ) (gQ : Q → ℕ) (gR : R → ℕ) (a b c L : ℕ)
    (hA : Banded A gI gP a) (hB : Banded B gP gQ b) (hC : Banded C gQ gR c)
    (i : I) (j : R) (hj : gR j + (a+b+c) ≤ L) :
    (A*B*C) i j =
      (maskMatrix A (fun i => gI i ≤ L) (fun k => gP k ≤ L) *
        maskMatrix B (fun k => gP k ≤ L) (fun l => gQ l ≤ L) *
        maskMatrix C (fun l => gQ l ≤ L) (fun j => gR j ≤ L)) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : C k j = 0
  · simp [maskMatrix, hc]
  · have hk := hC k j hc
    have hkL : gQ k ≤ L := by omega
    have hjL : gR j ≤ L := by omega
    rw [mul_cutoff_apply A B gI gP gQ a b L hA hB i k (by omega)]
    simp [maskMatrix, hkL, hjL]

theorem mask_triple_eq (A : Matrix I P ℝ) (B : Matrix P Q ℝ) (C : Matrix Q R ℝ)
    (gI : I → ℕ) (gP : P → ℕ) (gQ : Q → ℕ) (gR : R → ℕ)
    (a b c Kout Kin L : ℕ)
    (hA : Banded A gI gP a) (hB : Banded B gP gQ b) (hC : Banded C gQ gR c)
    (hL : Kin + (a+b+c) ≤ L) :
    maskMatrix (A*B*C) (fun i => gI i ≤ Kout) (fun j => gR j ≤ Kin) =
      maskMatrix
        (maskMatrix A (fun i => gI i ≤ L) (fun k => gP k ≤ L) *
          maskMatrix B (fun k => gP k ≤ L) (fun l => gQ l ≤ L) *
          maskMatrix C (fun l => gQ l ≤ L) (fun j => gR j ≤ L))
        (fun i => gI i ≤ Kout) (fun j => gR j ≤ Kin) := by
  ext i j
  by_cases hi : gI i ≤ Kout <;> by_cases hj : gR j ≤ Kin
  · simp only [maskMatrix, hi, hj, and_self, ↓reduceIte]
    exact triple_cutoff_apply A B C gI gP gQ gR a b c L hA hB hC i j (by omega)
  all_goals simp [maskMatrix, hi, hj]

/-- Rectangular side/middle/side sandwich bound. No symmetry or reverse grade
bound is required: forward propagation from the compressed input suffices. -/
theorem spectralNorm_mask_triple_le (A : Matrix I P ℝ) (B : Matrix P Q ℝ)
    (C : Matrix Q R ℝ) (gI : I → ℕ) (gP : P → ℕ) (gQ : Q → ℕ) (gR : R → ℕ)
    (a b c Kout Kin L : ℕ)
    (hA : Banded A gI gP a) (hB : Banded B gP gQ b) (hC : Banded C gQ gR c)
    (hL : Kin + (a+b+c) ≤ L) :
    spectralNorm (maskMatrix (A*B*C) (fun i => gI i ≤ Kout) (fun j => gR j ≤ Kin)) ≤
      spectralNorm (maskMatrix A (fun i => gI i ≤ L) (fun k => gP k ≤ L)) *
        spectralNorm (maskMatrix B (fun k => gP k ≤ L) (fun l => gQ l ≤ L)) *
        spectralNorm (maskMatrix C (fun l => gQ l ≤ L) (fun j => gR j ≤ L)) := by
  rw [mask_triple_eq A B C gI gP gQ gR a b c Kout Kin L hA hB hC hL]
  exact (spectralNorm_maskMatrix_le _ _ _).trans ((spectralNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_mul _ _) (spectralNorm_nonneg _)))

end Rectangular

end
end GraphMatrices.GradedProductBounds
