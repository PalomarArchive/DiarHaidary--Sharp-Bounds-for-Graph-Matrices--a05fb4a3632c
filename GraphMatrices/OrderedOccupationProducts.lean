import GraphMatrices.CriticalFactorization
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-! Ordered finite products for commuting edge families, with no commutative
matrix multiplication assumption. -/

namespace GraphMatrices.CriticalFactorization

noncomputable section
open scoped BigOperators Classical

theorem ordered_product_sum {R : Type*} [Semiring R] (m : ℕ)
    (J : Fin m → Type*) [∀ j, Fintype (J j)] (A : ∀ j, J j → R) :
    (List.ofFn (fun j => ∑ x, A j x)).prod =
      ∑ φ : ∀ j, J j, (List.ofFn (fun j => A j (φ j))).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih]
    have he := (Fin.consEquiv J).sum_comp
      (fun φ => (List.ofFn (fun j => A j (φ j))).prod)
    rw [← he]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, List.ofFn_succ,
      List.prod_cons, Fin.cons_zero, Fin.cons_succ, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

def finiteProduct {J R : Type*} [Fintype J] [Monoid R] (A : J → R) : R :=
  (List.ofFn (fun i => A ((Fintype.equivFin J).symm i))).prod

theorem finiteProduct_sum {I R : Type*} [Fintype I] [Semiring R]
    (J : I → Type*) [∀ i, Fintype (J i)] (A : ∀ i, J i → R) :
    finiteProduct (fun i => ∑ x, A i x) =
      ∑ φ : ∀ i, J i, finiteProduct (fun i => A i (φ i)) := by
  unfold finiteProduct
  rw [ordered_product_sum]
  have he := (Equiv.piCongrLeft J (Fintype.equivFin I).symm).symm.sum_comp
    (fun φ => (List.ofFn (fun i => A ((Fintype.equivFin I).symm i) (φ i))).prod)
  simpa only [Equiv.piCongrLeft_symm_apply] using he.symm

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem biUnion_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (A : J → Finset E) :
    Finset.univ.biUnion (fun i => A (e i)) = Finset.univ.biUnion A := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

theorem biUnion_fin_succ {m : ℕ} (A : Fin (m + 1) → Finset E) :
    Finset.univ.biUnion A = A 0 ∪ Finset.univ.biUnion (fun j : Fin m => A j.succ) := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  exact Fin.exists_fin_succ

/-- A product of disjoint edge-pattern operators is its union pattern exactly. -/
theorem ordered_pattern_product (m : ℕ) (A F : Fin m → Finset E)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hF : ∀ j, F j ⊆ A j) :
    (List.ofFn (fun j => patternAtom (A j) (F j))).prod =
      patternAtom (Finset.univ.biUnion A) (Finset.univ.biUnion F) := by
  induction m with
  | zero => simp [patternAtom]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hd : ∀ i j : Fin m, i ≠ j → Disjoint (A i.succ) (A j.succ) :=
      fun i j hij => hdis i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    rw [ih _ _ hd (fun j => hF j.succ), biUnion_fin_succ A, biUnion_fin_succ F]
    apply (patternAtom_disjoint_factor _ _ _ _ ?_ (hF 0) ?_).symm
    · rw [Finset.disjoint_left]
      intro e he0 heT
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 heT
      exact Finset.disjoint_left.1 (hdis 0 j.succ
        (by intro h; have hv := congrArg Fin.val h; simp at hv)) he0 hj
    · intro e he
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hF j.succ hj⟩

/-- Exact product of the summed component factors, for arbitrary dependent
finite assignment types. This identity retains every multiplicity. -/
theorem ordered_sum_pattern_product (m : ℕ) (J : Fin m → Type*) [∀ j, Fintype (J j)]
    (A F : ∀ j, J j → Finset E)
    (hdis : ∀ i j, i ≠ j → ∀ x y, Disjoint (A i x) (A j y))
    (hF : ∀ j x, F j x ⊆ A j x) :
    (List.ofFn (fun j => ∑ x, patternAtom (A j x) (F j x))).prod =
      ∑ φ : ∀ j, J j,
        patternAtom (Finset.univ.biUnion (fun j => A j (φ j)))
          (Finset.univ.biUnion (fun j => F j (φ j))) := by
  rw [ordered_product_sum]
  apply Finset.sum_congr rfl
  intro φ _
  exact ordered_pattern_product m _ _ (fun i j hij => hdis i j hij _ _) (fun j => hF j _)

theorem finite_pattern_product {I : Type*} [Fintype I] (A F : I → Finset E)
    (hdis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hF : ∀ j, F j ⊆ A j) :
    finiteProduct (fun j => patternAtom (A j) (F j)) =
      patternAtom (Finset.univ.biUnion A) (Finset.univ.biUnion F) := by
  unfold finiteProduct
  rw [ordered_pattern_product _ _ _
    (fun i j hij => hdis _ _ (fun h => hij ((Fintype.equivFin I).symm.injective h)))
    (fun j => hF _), biUnion_equiv, biUnion_equiv]

theorem finite_sum_pattern_product {I : Type*} [Fintype I]
    (J : I → Type*) [∀ i, Fintype (J i)] (A F : ∀ i, J i → Finset E)
    (hdis : ∀ i j, i ≠ j → ∀ x y, Disjoint (A i x) (A j y))
    (hF : ∀ j x, F j x ⊆ A j x) :
    finiteProduct (fun j => ∑ x, patternAtom (A j x) (F j x)) =
      ∑ φ : ∀ j, J j,
        patternAtom (Finset.univ.biUnion (fun j => A j (φ j)))
          (Finset.univ.biUnion (fun j => F j (φ j))) := by
  rw [finiteProduct_sum]
  apply Finset.sum_congr rfl
  intro φ _
  exact finite_pattern_product _ _ (fun i j hij => hdis i j hij _ _) (fun j => hF j _)

end
end GraphMatrices.CriticalFactorization
