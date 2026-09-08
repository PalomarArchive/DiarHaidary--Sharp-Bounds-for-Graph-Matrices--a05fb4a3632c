import GraphMatrices.OccupationCreation

/-! Exact clean-copy pairing in connected colored graph moments. -/

namespace GraphMatrices.ConnectedMomentCounting

noncomputable section
open OccupationCreation.Colored

variable {C D K : Type*} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {n : ℕ}

def labelFiber (φ : K → C → Fin n) (x : C) (a : Fin n) : Finset K :=
  Finset.univ.filter (fun i => φ i x = a)

def edgeFiber (incident : D → Finset C) (φ : K → C → Fin n)
    (e : Primitive incident n) : Finset K := by
  classical
  exact Finset.univ.filter (fun i => e ∈ edges incident (φ i))

def EvenEdges (incident : D → Finset C) (φ : K → C → Fin n) : Prop :=
  ∀ e : Primitive incident n, Even (edgeFiber incident φ e).card

def Clean (φ : K → C → Fin n) (i : K) : Prop :=
  ∀ x : C, (labelFiber φ x (φ i x)).card = 2

@[simp] theorem mem_labelFiber (φ : K → C → Fin n) (x : C) (a : Fin n) (i : K) :
    i ∈ labelFiber φ x a ↔ φ i x = a := by
  simp [labelFiber]

@[simp] theorem mem_edgeFiber (incident : D → Finset C) (φ : K → C → Fin n)
    (e : Primitive incident n) (i : K) :
    i ∈ edgeFiber incident φ e ↔ e ∈ edges incident (φ i) := by
  classical
  simp [edgeFiber]

theorem own_edge_mem_fiber (incident : D → Finset C) (φ : K → C → Fin n)
    (i : K) (d : D) :
    i ∈ edgeFiber incident φ (primitive incident (φ i) d) := by
  rw [mem_edgeFiber, primitive_mem_edges_iff]
  exact fun _ _ => rfl

theorem edgeFiber_card_ge_two (incident : D → Finset C) (φ : K → C → Fin n)
    (hφ : EvenEdges incident φ) (i : K) (d : D) :
    2 ≤ (edgeFiber incident φ (primitive incident (φ i) d)).card := by
  have hp := Finset.card_pos.mpr ⟨i, own_edge_mem_fiber incident φ i d⟩
  obtain ⟨r, hr⟩ := hφ (primitive incident (φ i) d)
  omega

theorem edgeFiber_subset_labelFiber (incident : D → Finset C)
    (φ : K → C → Fin n) (i : K) (d : D) (x : C) (hx : x ∈ incident d) :
    edgeFiber incident φ (primitive incident (φ i) d) ⊆ labelFiber φ x (φ i x) := by
  intro j hj
  rw [mem_labelFiber]
  exact ((primitive_mem_edges_iff incident (φ j) (φ i) d).mp
    ((mem_edgeFiber incident φ _ j).mp hj) x hx).symm

theorem labelFiber_card_ge_two (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (i : K) (x : C) :
    2 ≤ (labelFiber φ x (φ i x)).card := by
  obtain ⟨d, hd⟩ := hincident x
  exact (edgeFiber_card_ge_two incident φ hφ i d).trans
    (Finset.card_le_card (edgeFiber_subset_labelFiber incident φ i d x hd))

theorem clean_edgeFiber_eq_labelFiber (incident : D → Finset C)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (i : K) (hclean : Clean φ i) (d : D) (x : C) (hx : x ∈ incident d) :
    edgeFiber incident φ (primitive incident (φ i) d) = labelFiber φ x (φ i x) := by
  apply Finset.eq_of_subset_of_card_le (edgeFiber_subset_labelFiber incident φ i d x hx)
  rw [hclean x]
  exact edgeFiber_card_ge_two incident φ hφ i d

/-- One shared label with a clean copy propagates across the connected interior. -/
theorem clean_copy_eq_of_shared_label (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (i j : K) (hclean : Clean φ i) (x₀ : C) (hx₀ : φ j x₀ = φ i x₀) :
    φ j = φ i := by
  classical
  let T : Finset C := Finset.univ.filter (fun x => φ j x = φ i x)
  have hne : T.Nonempty := ⟨x₀, by simp [T, hx₀]⟩
  have hfull : T = Finset.univ := by
    by_contra hproper
    obtain ⟨d, x, y, hxT, hyT, hxd, hyd⟩ := hconnected T hne hproper
    have hx : φ j x = φ i x := (Finset.mem_filter.mp hxT).2
    have hj : j ∈ edgeFiber incident φ (primitive incident (φ i) d) := by
      rw [clean_edgeFiber_eq_labelFiber incident φ hφ i hclean d x hxd, mem_labelFiber]
      exact hx
    have hy : φ j y = φ i y :=
      ((primitive_mem_edges_iff incident (φ j) (φ i) d).mp
        ((mem_edgeFiber incident φ _ j).mp hj) y hyd).symm
    exact hyT (by simp [T, hy])
  funext x
  have hx : x ∈ T := by rw [hfull]; exact Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2

/-- Every clean copy has exactly one different copy with the same complete
colored assignment. This is the pairing mechanism behind report 90. -/
theorem clean_copy_unique_partner [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (i : K) (hclean : Clean φ i) :
    ∃! j : K, j ≠ i ∧ φ j = φ i := by
  classical
  let x : C := Classical.arbitrary C
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (s := labelFiber φ x (φ i x))
    (by rw [hclean x]; omega) i
  have hij : φ j = φ i := clean_copy_eq_of_shared_label incident hconnected φ hφ
    i j hclean x ((mem_labelFiber φ x (φ i x) j).mp hj)
  refine ⟨j, ⟨hji, hij⟩, ?_⟩
  intro k hk
  have hp : ({i, j} : Finset K) = labelFiber φ x (φ i x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp
      · exact hj
    · rw [hclean x]
      simp [hji, Ne.symm hji]
  have hkmem : k ∈ ({i, j} : Finset K) := by
    rw [hp, mem_labelFiber, hk.2]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkmem
  exact hkmem.resolve_left hk.1

theorem partner_clean (φ : K → C → Fin n) {i j : K}
    (hi : Clean φ i) (hji : φ j = φ i) : Clean φ j := by
  intro x
  rw [hji]
  exact hi x

/-- Distinct labels used at one fixed interior role. -/
def usedLabels (φ : K → C → Fin n) (x : C) : Finset (Fin n) :=
  Finset.univ.image (fun i => φ i x)

/-- Total number of role/label pairs, which is the free-label exponent. -/
def usedLabelCount (φ : K → C → Fin n) : ℕ := ∑ x, (usedLabels φ x).card

/-- Excess of all used-label multiplicities above two. -/
def labelExcess (φ : K → C → Fin n) : ℕ :=
  ∑ x, ∑ a ∈ usedLabels φ x, ((labelFiber φ x a).card - 2)

/-- Copies touching a label of multiplicity other than two. Under EvenEdges,
this is exactly the set touching a label of multiplicity at least three. -/
def markedCopies (φ : K → C → Fin n) : Finset K := by
  classical
  exact Finset.univ.filter (fun i => ¬Clean φ i)

@[simp] theorem mem_usedLabels (φ : K → C → Fin n) (x : C) (a : Fin n) :
    a ∈ usedLabels φ x ↔ ∃ i, φ i x = a := by simp [usedLabels]

@[simp] theorem mem_markedCopies (φ : K → C → Fin n) (i : K) :
    i ∈ markedCopies φ ↔ ¬Clean φ i := by simp [markedCopies]

theorem sum_labelFiber_card (φ : K → C → Fin n) (x : C) :
    (∑ a ∈ usedLabels φ x, (labelFiber φ x a).card) = Fintype.card K := by
  simpa only [usedLabels, labelFiber, Finset.card_univ] using
    (Finset.card_eq_sum_card_image (fun i => φ i x) (Finset.univ : Finset K)).symm

theorem used_labelFiber_card_ge_two (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (x : C) (a : Fin n) (ha : a ∈ usedLabels φ x) :
    2 ≤ (labelFiber φ x a).card := by
  obtain ⟨i, rfl⟩ := (mem_usedLabels φ x a).1 ha
  exact labelFiber_card_ge_two incident hincident φ hφ i x

/-- Exact accounting identity for all fiber multiplicities. -/
theorem labelExcess_add_twice_used (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) :
    labelExcess φ + 2 * usedLabelCount φ = Fintype.card C * Fintype.card K := by
  classical
  have hrole (x : C) :
      (∑ a ∈ usedLabels φ x, ((labelFiber φ x a).card - 2)) + 2 * (usedLabels φ x).card =
        Fintype.card K := by
    rw [← sum_labelFiber_card φ x]
    have htwo : 2 * (usedLabels φ x).card = ∑ _a ∈ usedLabels φ x, 2 := by
      simp [Nat.mul_comm]
    rw [htwo, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have h := used_labelFiber_card_ge_two incident hincident φ hφ x a ha
    omega
  calc
    _ = ∑ x, ((∑ a ∈ usedLabels φ x, ((labelFiber φ x a).card - 2)) +
        2 * (usedLabels φ x).card) := by
      simp [labelExcess, usedLabelCount, Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ _x : C, Fintype.card K := Finset.sum_congr rfl (fun x _ => hrole x)
    _ = _ := by simp [Nat.mul_comm]

/-- The number of marked copies is at most three times the total excess. -/
theorem card_markedCopies_le_three_excess (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) :
    (markedCopies φ).card ≤ 3 * labelExcess φ := by
  classical
  let bad (x : C) (a : Fin n) : Finset K :=
    if 3 ≤ (labelFiber φ x a).card then labelFiber φ x a else ∅
  have hsubset : markedCopies φ ⊆ Finset.univ.biUnion
      (fun x => (usedLabels φ x).biUnion (bad x)) := by
    intro i hi
    have hnot : ¬∀ x, (labelFiber φ x (φ i x)).card = 2 := (mem_markedCopies φ i).1 hi
    obtain ⟨x, hx⟩ := not_forall.mp hnot
    have htwo := labelFiber_card_ge_two incident hincident φ hφ i x
    have hthree : 3 ≤ (labelFiber φ x (φ i x)).card := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨x, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨φ i x, ?_, ?_⟩⟩
    · exact (mem_usedLabels φ x _).2 ⟨i, rfl⟩
    · simp [bad, hthree]
  have hbad (x : C) (a : Fin n) :
      (bad x a).card ≤ 3 * ((labelFiber φ x a).card - 2) := by
    by_cases hthree : 3 ≤ (labelFiber φ x a).card
    · simp only [bad, hthree, if_true]
      omega
    · simp [bad, hthree]
  calc
    _ ≤ (Finset.univ.biUnion (fun x => (usedLabels φ x).biUnion (bad x))).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ x, ((usedLabels φ x).biUnion (bad x)).card := Finset.card_biUnion_le
    _ ≤ ∑ x, ∑ a ∈ usedLabels φ x, (bad x a).card :=
      Finset.sum_le_sum fun x _ => Finset.card_biUnion_le
    _ ≤ ∑ x, ∑ a ∈ usedLabels φ x, 3 * ((labelFiber φ x a).card - 2) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => hbad x a
    _ = _ := by simp [labelExcess, Finset.mul_sum]

/-- In a 2q-th moment, d = cq minus the number of free labels. -/
def defect (q : ℕ) (φ : K → C → Fin n) : ℕ :=
  Fintype.card C * q - usedLabelCount φ

theorem twice_defect_eq_excess (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (q : ℕ) (hK : Fintype.card K = 2 * q) :
    2 * defect q φ = labelExcess φ := by
  have h := labelExcess_add_twice_used incident hincident φ hφ
  rw [hK] at h
  unfold defect
  have heq : Fintype.card C * (2 * q) = 2 * (Fintype.card C * q) := by ring
  rw [heq] at h
  omega

/-- Quantitative marked-copy bound used by the canonical-pattern encoding. -/
theorem card_markedCopies_le_six_defect (incident : D → Finset C)
    (hincident : ∀ x, ∃ d, x ∈ incident d)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (q : ℕ) (hK : Fintype.card K = 2 * q) :
    (markedCopies φ).card ≤ 6 * defect q φ := by
  have h := card_markedCopies_le_three_excess incident hincident φ hφ
  rw [← twice_defect_eq_excess incident hincident φ hφ q hK] at h
  simpa only [← mul_assoc, Nat.reduceMul] using h

end
end GraphMatrices.ConnectedMomentCounting
