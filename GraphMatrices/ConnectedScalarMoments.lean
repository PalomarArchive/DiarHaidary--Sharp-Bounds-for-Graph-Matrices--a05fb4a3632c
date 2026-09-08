import GraphMatrices.ConnectedMomentCounting
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Choose.Bounds

/-! Quantitative finite pairing codes for connected colored scalar moments. -/

namespace GraphMatrices.ConnectedScalarMoments

noncomputable section

open ConnectedMomentCounting OccupationCreation.Colored
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- A fixed-point-free involution on a finite copy-position type. -/
abbrev Pairing (K : Type*) :=
  {p : K → K // Function.Involutive p ∧ ∀ i, p i ≠ i}

namespace Pairing

variable {K L : Type*}

theorem involutive (p : Pairing K) : Function.Involutive p.val := p.property.1

theorem ne_self (p : Pairing K) (i : K) : p.val i ≠ i := p.property.2 i

/-- Pairing data are transported faithfully along a relabeling of copy positions. -/
def congr (e : K ≃ L) : Pairing K ≃ Pairing L where
  toFun p := ⟨fun i => e (p.val (e.symm i)),
    (by intro i; simp only [e.symm_apply_apply]; rw [p.involutive (e.symm i)]; exact e.apply_symm_apply i),
    (by intro i h; exact p.ne_self (e.symm i) (e.injective (h.trans (e.apply_symm_apply i).symm)))⟩
  invFun p := ⟨fun i => e.symm (p.val (e i)),
    (by intro i; simp only [e.apply_symm_apply]; rw [p.involutive (e i)]; exact e.symm_apply_apply i),
    (by intro i h; exact p.ne_self (e i) (e.symm.injective (h.trans (e.symm_apply_apply i).symm)))⟩
  left_inv p := by apply Subtype.ext; funext i; simp
  right_inv p := by apply Subtype.ext; funext i; simp

/-- Every finite fixed-point-free involution has even cardinality. -/
theorem even_card [Fintype K] (p : Pairing K) : Even (Fintype.card K) := by
  classical
  let G : SimpleGraph K := {
    Adj := fun i j => p.val i = j
    symm := ⟨by
      intro i j h
      rw [← h]
      exact p.involutive i⟩
    loopless := ⟨fun i => p.ne_self i⟩ }
  have hm : (⊤ : G.Subgraph).IsPerfectMatching := by
    apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro i
    refine ⟨p.val i, ?_, ?_⟩
    · simp [G]
    · intro j hj
      change p.val i = j at hj
      exact hj.symm
  exact hm.even_card

/-- Every finite even-cardinality type admits a pairing, including the empty type. -/
theorem nonempty_of_even [Fintype K] (h : Even (Fintype.card K)) : Nonempty (Pairing K) := by
  classical
  obtain ⟨q, hq⟩ := h
  let e : K ≃ Bool × Fin q := Fintype.equivOfCardEq (by simp [hq, two_mul])
  let flip : Pairing (Bool × Fin q) := ⟨fun z => (!z.1, z.2),
    (by intro z; cases z; simp), (by intro z h; have hf := congrArg Prod.fst h; cases z.1 <;> simp_all)⟩
  exact ⟨(congr e).symm flip⟩

end Pairing

/-- The common Gaussian baseline is the literal number of pairings of 2q positions. -/
def pairingNumber (q : ℕ) : ℕ := Fintype.card (Pairing (Fin (2 * q)))

theorem pairingNumber_pos (q : ℕ) : 0 < pairingNumber q := by
  have : Nonempty (Pairing (Fin (2 * q))) := Pairing.nonempty_of_even (by simp [even_two_mul])
  exact Fintype.card_pos

variable {C D K : Type*} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {n : ℕ}

/-- Clean copies, with the inherited partner map, form a genuine pairing. -/
def cleanPairing [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) : Pairing {i // Clean φ i} := by
  classical
  let mate (i : {i // Clean φ i}) : K :=
    (clean_copy_unique_partner incident hconnected φ hφ i.val i.property).choose
  have hm (i : {i // Clean φ i}) : mate i ≠ i.val ∧ φ (mate i) = φ i.val :=
    (clean_copy_unique_partner incident hconnected φ hφ i.val i.property).choose_spec.1
  let f (i : {i // Clean φ i}) : {i // Clean φ i} :=
    ⟨mate i, partner_clean φ i.property (hm i).2⟩
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    have hi : i.val ≠ (f i).val ∧ φ i.val = φ (f i).val := ⟨(hm i).1.symm, (hm i).2.symm⟩
    exact ((clean_copy_unique_partner incident hconnected φ hφ (f i).val (f i).property).choose_spec.2
      i.val hi).symm
  · intro i hi
    exact (hm i).1 (congrArg Subtype.val hi)

theorem cleanPairing_assignment [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (i : {i // Clean φ i}) :
    φ ((cleanPairing incident hconnected φ hφ).val i).val = φ i.val := by
  exact (clean_copy_unique_partner incident hconnected φ hφ i.val i.property).choose_spec.1.2

theorem even_markedCopies [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (hK : Even (Fintype.card K)) :
    Even (Fintype.card {i // ¬Clean φ i}) := by
  classical
  have hc := (cleanPairing incident hconnected φ hφ).even_card
  rw [Fintype.card_subtype_compl]
  obtain ⟨q, hq⟩ := hK
  obtain ⟨r, hr⟩ := hc
  refine ⟨q - r, ?_⟩
  omega

/-- A full pairing extends the forced clean pairs. Marked copies are paired only
to complete a reconstruction code; their assigned partners need not match graph labels. -/
def completedPairing [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (hK : Even (Fintype.card K)) : Pairing K := by
  classical
  let p := cleanPairing incident hconnected φ hφ
  let q : Pairing {i // ¬Clean φ i} := Classical.choice
    (Pairing.nonempty_of_even (even_markedCopies incident hconnected φ hφ hK))
  let f : K → K := fun i => if hi : Clean φ i then (p.val ⟨i, hi⟩).val else (q.val ⟨i, hi⟩).val
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : Clean φ i
    · have hc : Clean φ (p.val ⟨i, hi⟩).val := (p.val ⟨i, hi⟩).property
      simpa only [f, dif_pos hi, dif_pos hc] using congrArg Subtype.val (p.involutive ⟨i, hi⟩)
    · have hc : ¬Clean φ (q.val ⟨i, hi⟩).val := (q.val ⟨i, hi⟩).property
      simpa only [f, dif_neg hi, dif_neg hc] using congrArg Subtype.val (q.involutive ⟨i, hi⟩)
  · intro i h
    by_cases hi : Clean φ i
    · apply p.ne_self ⟨i, hi⟩
      exact Subtype.ext (by simpa only [f, dif_pos hi] using h)
    · apply q.ne_self ⟨i, hi⟩
      exact Subtype.ext (by simpa only [f, dif_neg hi] using h)

theorem completedPairing_clean_assignment [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (hK : Even (Fintype.card K))
    (i : K) (hi : Clean φ i) :
    φ ((completedPairing incident hconnected φ hφ hK).val i) = φ i := by
  simpa only [completedPairing, dif_pos hi] using
    cleanPairing_assignment incident hconnected φ hφ ⟨i, hi⟩

/-- An idempotent representative map records a rolewise equality pattern. -/
abbrev Pattern (C K : Type*) :=
  {r : C → K → K // ∀ x i, r x (r x i) = r x i}

/-- One coordinate for each distinct role/label block of a representative pattern. -/
abbrev FixedCoords (r : Pattern C K) := {z : C × K // r.val z.1 z.2 = z.2}

section OrderedCopies

variable [LinearOrder K]

/-- The least copy using the same label at a fixed interior role. -/
def representative (φ : K → C → Fin n) (x : C) (i : K) : K :=
  (labelFiber φ x (φ i x)).min' ⟨i, by simp⟩

theorem representative_label (φ : K → C → Fin n) (x : C) (i : K) :
    φ (representative φ x i) x = φ i x := by
  exact (mem_labelFiber φ x (φ i x) _).1 (Finset.min'_mem _ _)

theorem representative_eq_of_label_eq (φ : K → C → Fin n) (x : C) {i j : K}
    (h : φ i x = φ j x) : representative φ x i = representative φ x j := by
  simp only [representative, h]

theorem representative_eq_iff (φ : K → C → Fin n) (x : C) (i j : K) :
    representative φ x i = representative φ x j ↔ φ i x = φ j x := by
  constructor
  · intro h
    rw [← representative_label φ x i, ← representative_label φ x j, h]
  · exact representative_eq_of_label_eq φ x

def normalizedPattern (φ : K → C → Fin n) : Pattern C K :=
  ⟨representative φ, fun x i => representative_eq_of_label_eq φ x (representative_label φ x i)⟩

theorem representative_le (φ : K → C → Fin n) (x : C) (i : K) :
    representative φ x i ≤ i := Finset.min'_le _ _ (by simp)

/-- Fixed representative coordinates correspond bijectively to the used role/label pairs. -/
def fixedCoordsEquivUsed (φ : K → C → Fin n) :
    FixedCoords (normalizedPattern φ) ≃ (x : C) × {a // a ∈ usedLabels φ x} :=
  Equiv.ofBijective (fun z => ⟨z.val.1, ⟨φ z.val.2 z.val.1,
    (mem_usedLabels φ _ _).2 ⟨z.val.2, rfl⟩⟩⟩) (by
      constructor
      · intro z w h
        have hrole : z.val.1 = w.val.1 := congrArg Sigma.fst h
        obtain ⟨⟨x, i⟩, hi⟩ := z
        obtain ⟨⟨y, j⟩, hj⟩ := w
        dsimp at hrole
        subst y
        have hl : φ i x = φ j x := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
        have hr := representative_eq_of_label_eq φ x hl
        change representative φ x i = i at hi
        change representative φ x j = j at hj
        rw [hi, hj] at hr
        exact Subtype.ext (Prod.ext rfl hr)
      · rintro ⟨x, a, ha⟩
        obtain ⟨i, hi⟩ := (mem_usedLabels φ x a).1 ha
        refine ⟨⟨(x, representative φ x i), (normalizedPattern φ).property x i⟩, ?_⟩
        apply congrArg (Sigma.mk x)
        apply Subtype.ext
        exact (representative_label φ x i).trans hi)

theorem card_fixedCoords (φ : K → C → Fin n) :
    Fintype.card (FixedCoords (normalizedPattern φ)) = usedLabelCount φ := by
  rw [Fintype.card_congr (fixedCoordsEquivUsed φ)]
  simp only [usedLabelCount, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro x _
  exact Fintype.card_coe (usedLabels φ x)

/-- The assignments realizing one specified canonical pattern. -/
abbrev AssignmentsFor (r : Pattern C K) (n : ℕ) :=
  {φ : K → C → Fin n // normalizedPattern φ = r}

def encodePatternLabels (r : Pattern C K) (p : AssignmentsFor r n) : FixedCoords r → Fin n :=
  fun z => p.val z.val.2 z.val.1

theorem encodePatternLabels_injective (r : Pattern C K) :
    Function.Injective (encodePatternLabels (n := n) r) := by
  intro p q h
  apply Subtype.ext
  funext i x
  have hp := congrArg (fun t : Pattern C K => t.val x i) p.property
  have hq := congrArg (fun t : Pattern C K => t.val x i) q.property
  change representative p.val x i = r.val x i at hp
  change representative q.val x i = r.val x i at hq
  have hz := congrFun h (⟨(x, r.val x i), r.property x i⟩ : FixedCoords r)
  change p.val (r.val x i) x = q.val (r.val x i) x at hz
  calc
    _ = p.val (r.val x i) x := by rw [← hp]; exact (representative_label p.val x i).symm
    _ = q.val (r.val x i) x := hz
    _ = _ := by rw [← hq]; exact representative_label q.val x i

/-- A pattern with V blocks has at most n^V concrete labelings. -/
theorem card_assignmentsFor_le (r : Pattern C K) :
    Fintype.card (AssignmentsFor r n) ≤ n ^ Fintype.card (FixedCoords r) := by
  classical
  simpa using Fintype.card_le_of_injective (encodePatternLabels (n := n) r)
    (encodePatternLabels_injective r)

theorem representative_marked [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ)
    (i : K) (hi : i ∈ markedCopies φ) (x : C) :
    representative φ x i ∈ markedCopies φ := by
  classical
  by_contra hrep
  have hclean : Clean φ (representative φ x i) := by simpa using hrep
  have heq := clean_copy_eq_of_shared_label incident hconnected φ hφ
    (representative φ x i) i hclean x (representative_label φ x i).symm
  exact ((mem_markedCopies φ i).1 hi) (partner_clean φ hclean heq)

/-- The canonical representative in a clean pair is the lesser copy position. -/
theorem representative_clean_min [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident)
    (φ : K → C → Fin n) (hφ : EvenEdges incident φ) (hK : Even (Fintype.card K))
    (i : K) (hi : Clean φ i) (x : C) :
    representative φ x i = min i ((completedPairing incident hconnected φ hφ hK).val i) := by
  classical
  let j := (completedPairing incident hconnected φ hφ hK).val i
  have hji : j ≠ i := (completedPairing incident hconnected φ hφ hK).ne_self i
  have heq : φ j = φ i := completedPairing_clean_assignment incident hconnected φ hφ hK i hi
  have hj : j ∈ labelFiber φ x (φ i x) := by simp [heq]
  have hf : labelFiber φ x (φ i x) = ({i, j} : Finset K) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp
      · exact hj
    · rw [hi x]
      simp [hji, hji.symm]
  apply le_antisymm
  · exact le_min (representative_le φ x i) (Finset.min'_le _ _ hj)
  · have hm := Finset.min'_mem (labelFiber φ x (φ i x)) ⟨i, by simp⟩
    change representative φ x i ∈ labelFiber φ x (φ i x) at hm
    rw [hf] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Equality patterns that actually arise from surviving copy lists at a fixed defect. -/
abbrev DefectPatterns (incident : D → Finset C) (q d n : ℕ) :=
  {r : Pattern C K // ∃ φ : K → C → Fin n,
    EvenEdges incident φ ∧ defect q φ = d ∧ normalizedPattern φ = r}

def patternWitness (incident : D → Finset C) (q d : ℕ)
    (r : DefectPatterns (K := K) incident q d n) : K → C → Fin n := r.property.choose

theorem patternWitness_spec (incident : D → Finset C) (q d : ℕ)
    (r : DefectPatterns (K := K) incident q d n) :
    EvenEdges incident (patternWitness incident q d r) ∧
      defect q (patternWitness incident q d r) = d ∧
        normalizedPattern (patternWitness incident q d r) = r.val := r.property.choose_spec

/-- A pattern code stores marked positions, one full pairing, and only the
representative data on marked copies. Labels themselves are encoded separately. -/
abbrev PatternCode (C K : Type*) [Fintype K] (r : ℕ) :=
  (M : {M : Finset K // M.card ≤ r}) ×
    (Pairing K × (M.val → C → M.val))

def decodePatternCode (r : ℕ) (code : PatternCode C K r) : C → K → K := by
  classical
  exact fun x i => if hi : i ∈ code.1.val then (code.2.2 ⟨i, hi⟩ x).val
    else min i (code.2.1.val i)

def encodeDefectPattern [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hK : Fintype.card K = 2 * q)
    (r : DefectPatterns (K := K) incident q d n) : PatternCode C K (6 * d) := by
  classical
  let φ := patternWitness incident q d r
  have hs := patternWitness_spec incident q d r
  have hdefect : defect q φ = d := hs.2.1
  have hsize : (markedCopies φ).card ≤ 6 * d := by
    simpa only [hdefect] using card_markedCopies_le_six_defect incident hincident φ hs.1 q hK
  have heven : Even (Fintype.card K) := by rw [hK]; exact even_two_mul q
  exact ⟨⟨markedCopies φ, hsize⟩, completedPairing incident hconnected φ hs.1 heven,
    fun i x => ⟨representative φ x i.val,
      representative_marked incident hconnected φ hs.1 i.val i.property x⟩⟩

theorem decode_encodeDefectPattern [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hK : Fintype.card K = 2 * q)
    (r : DefectPatterns (K := K) incident q d n) :
    decodePatternCode (6 * d) (encodeDefectPattern incident hincident hconnected q d hK r) = r.val.val := by
  classical
  let φ := patternWitness incident q d r
  have hs := patternWitness_spec incident q d r
  have heven : Even (Fintype.card K) := by rw [hK]; exact even_two_mul q
  funext x i
  have hp := congrArg (fun t : Pattern C K => t.val x i) hs.2.2
  change representative φ x i = r.val.val x i at hp
  rw [← hp]
  change (if hi : i ∈ markedCopies φ then representative φ x i else
    min i ((completedPairing incident hconnected φ hs.1 heven).val i)) = representative φ x i
  by_cases hi : i ∈ markedCopies φ
  · rw [dif_pos hi]
  · have hclean : Clean φ i := by simpa using hi
    rw [dif_neg hi]
    exact (representative_clean_min incident hconnected φ hs.1 heven i hclean x).symm

/-- The reconstruction code is injective on all surviving equality patterns. -/
theorem encodeDefectPattern_injective [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hK : Fintype.card K = 2 * q) :
    Function.Injective (encodeDefectPattern (n := n) incident hincident hconnected q d hK) := by
  intro r s h
  apply Subtype.ext
  apply Subtype.ext
  simpa only [decode_encodeDefectPattern] using congrArg (decodePatternCode (C := C) (K := K) (6 * d)) h

theorem card_defectPatterns_le_code [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectPatterns (K := K) incident q d n) ≤ Fintype.card (PatternCode C K (6 * d)) := by
  classical
  exact Fintype.card_le_of_injective _
    (encodeDefectPattern_injective incident hincident hconnected q d hK)

private theorem card_bounded_finsets_le (r : ℕ) :
    Fintype.card {M : Finset K // M.card ≤ r} ≤ (Fintype.card K + 1) ^ (r + 1) := by
  classical
  let Sizes := {s : Fin (Fintype.card K + 1) // s.val ≤ r}
  let Bucket := (s : Sizes) × {M : Finset K // M.card = s.val.val}
  let f : {M : Finset K // M.card ≤ r} → Bucket := fun M =>
    ⟨⟨⟨M.val.card, Nat.lt_succ_of_le (Finset.card_le_univ M.val)⟩, M.property⟩, ⟨M.val, rfl⟩⟩
  have hf : Function.Injective f := by
    intro M N h
    exact Subtype.ext (congrArg (fun z : Bucket => z.2.val) h)
  have hsize : Fintype.card Sizes ≤ Fintype.card K + 1 := by
    simpa [Sizes] using Fintype.card_subtype_le (fun s : Fin (Fintype.card K + 1) => s.val ≤ r)
  calc
    _ ≤ Fintype.card Bucket := Fintype.card_le_of_injective f hf
    _ = ∑ s : Sizes, (Fintype.card K).choose s.val.val := by
      simp [Bucket, Fintype.card_sigma, Fintype.card_finset_len]
    _ ≤ ∑ _s : Sizes, (Fintype.card K + 1) ^ r := by
      apply Finset.sum_le_sum
      intro s _
      calc
        _ ≤ (Fintype.card K) ^ s.val.val := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card K + 1) ^ s.val.val := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) s.property
    _ = Fintype.card Sizes * (Fintype.card K + 1) ^ r := by simp [Nat.mul_comm]
    _ ≤ (Fintype.card K + 1) * (Fintype.card K + 1) ^ r := Nat.mul_le_mul_right _ hsize
    _ = _ := by rw [pow_succ]; ring

theorem card_patternCode_le (r : ℕ) :
    Fintype.card (PatternCode C K r) ≤
      Fintype.card (Pairing K) * (Fintype.card K + 1) ^ ((Fintype.card C + 1) * r + 1) := by
  classical
  let b := Fintype.card K + 1
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hp (M : {M : Finset K // M.card ≤ r}) :
      Fintype.card (M.val → C → M.val) ≤ b ^ (Fintype.card C * r) := by
    simp only [Fintype.card_fun, Fintype.card_coe]
    rw [← pow_mul]
    calc
      _ ≤ b ^ (Fintype.card C * M.val.card) :=
        Nat.pow_le_pow_left (Nat.le_succ_of_le (Finset.card_le_univ M.val)) _
      _ ≤ _ := Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ M.property)
  calc
    _ = ∑ M : {M : Finset K // M.card ≤ r},
        Fintype.card (Pairing K) * Fintype.card (M.val → C → M.val) := by
      simp [PatternCode, Fintype.card_sigma, Fintype.card_prod]
    _ ≤ ∑ _M : {M : Finset K // M.card ≤ r},
        Fintype.card (Pairing K) * b ^ (Fintype.card C * r) :=
      Finset.sum_le_sum fun M _ => Nat.mul_le_mul_left _ (hp M)
    _ = Fintype.card {M : Finset K // M.card ≤ r} *
        (Fintype.card (Pairing K) * b ^ (Fintype.card C * r)) := by simp [Nat.mul_comm]
    _ ≤ b ^ (r + 1) * (Fintype.card (Pairing K) * b ^ (Fintype.card C * r)) :=
      Nat.mul_le_mul_right _ (card_bounded_finsets_le (K := K) r)
    _ = _ := by
      change _ = Fintype.card (Pairing K) * b ^ ((Fintype.card C + 1) * r + 1)
      rw [mul_left_comm, ← pow_add]
      congr 2
      ring

theorem card_patternCode_zero :
    Fintype.card (PatternCode C K 0) = Fintype.card (Pairing K) := by
  classical
  letI : Unique {M : Finset K // M.card ≤ 0} := {
    default := ⟨∅, by simp⟩
    uniq M := by
      apply Subtype.ext
      apply Finset.card_eq_zero.mp
      have h := M.property
      omega }
  have hzero : ((default : {M : Finset K // M.card ≤ 0}).val).card = 0 := by
    have h := (default : {M : Finset K // M.card ≤ 0}).property
    omega
  simp [PatternCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, hzero]

theorem card_pairing_eq_pairingNumber (q : ℕ) (hK : Fintype.card K = 2 * q) :
    Fintype.card (Pairing K) = pairingNumber q := by
  let e : K ≃ Fin (2 * q) := Fintype.equivOfCardEq (by simpa using hK)
  exact Fintype.card_congr (Pairing.congr e)

/-- The exact Gaussian baseline has no extra polynomial factor at defect zero. -/
theorem card_defectPatterns_zero_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q : ℕ) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectPatterns (K := K) incident q 0 n) ≤ pairingNumber q := by
  have h := card_defectPatterns_le_code (n := n) incident hincident hconnected q 0 hK
  simpa only [Nat.mul_zero, card_patternCode_zero, card_pairing_eq_pairingNumber q hK] using h

/-- Explicit positive-defect equality-pattern count. -/
theorem card_defectPatterns_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hd : 1 ≤ d) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectPatterns (K := K) incident q d n) ≤
      pairingNumber q * (2 * q + 1) ^ ((6 * Fintype.card C + 8) * d) := by
  have h := (card_defectPatterns_le_code (n := n) incident hincident hconnected q d hK).trans
    (card_patternCode_le (C := C) (K := K) (6 * d))
  rw [card_pairing_eq_pairingNumber q hK, hK] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))
  nlinarith

/-- Actual surviving ordered copy lists with the specified defect. -/
abbrev DefectAssignments (incident : D → Finset C) (q d n : ℕ) :=
  {φ : K → C → Fin n // EvenEdges incident φ ∧ defect q φ = d}

theorem card_fixedCoords_of_defectPattern (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e)
    (q d : ℕ) (hK : Fintype.card K = 2 * q)
    (r : DefectPatterns (K := K) incident q d n) :
    Fintype.card (FixedCoords r.val) = Fintype.card C * q - d := by
  let φ := patternWitness incident q d r
  have hs := patternWitness_spec incident q d r
  have haccount := labelExcess_add_twice_used incident hincident φ hs.1
  rw [hK] at haccount
  have hused : usedLabelCount φ ≤ Fintype.card C * q := by nlinarith
  have hd : Fintype.card C * q - usedLabelCount φ = d := hs.2.1
  rw [← hs.2.2, card_fixedCoords]
  change usedLabelCount φ = _
  omega

/-- The pattern count times n^(cq-d) bounds every concrete surviving list. -/
theorem card_defectAssignments_le_patterns (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e)
    (q d : ℕ) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectAssignments (K := K) incident q d n) ≤
      Fintype.card (DefectPatterns (K := K) incident q d n) * n ^ (Fintype.card C * q - d) := by
  classical
  let Code := (r : DefectPatterns (K := K) incident q d n) × AssignmentsFor r.val n
  let f : DefectAssignments (K := K) incident q d n → Code := fun p =>
    ⟨⟨normalizedPattern p.val, ⟨p.val, p.property.1, p.property.2, rfl⟩⟩, ⟨p.val, rfl⟩⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : Code => z.2.val) h)
  calc
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective f hf
    _ = ∑ r : DefectPatterns (K := K) incident q d n, Fintype.card (AssignmentsFor r.val n) := by
      simp [Code, Fintype.card_sigma]
    _ ≤ ∑ _r : DefectPatterns (K := K) incident q d n, n ^ (Fintype.card C * q - d) := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [card_fixedCoords_of_defectPattern incident hincident q d hK r] using
        card_assignmentsFor_le (n := n) r.val
    _ = _ := by simp [Nat.mul_comm]

theorem card_defectAssignments_zero_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q : ℕ) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectAssignments (K := K) incident q 0 n) ≤ pairingNumber q * n ^ (Fintype.card C * q) := by
  simpa only [Nat.sub_zero] using (card_defectAssignments_le_patterns incident hincident q 0 hK).trans
    (Nat.mul_le_mul_right _ (card_defectPatterns_zero_le incident hincident hconnected q hK))

theorem card_defectAssignments_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (q d : ℕ) (hd : 1 ≤ d) (hK : Fintype.card K = 2 * q) :
    Fintype.card (DefectAssignments (K := K) incident q d n) ≤
      pairingNumber q * (2 * q + 1) ^ ((6 * Fintype.card C + 8) * d) *
        n ^ (Fintype.card C * q - d) :=
  (card_defectAssignments_le_patterns incident hincident q d hK).trans
    (Nat.mul_le_mul_right _ (card_defectPatterns_le incident hincident hconnected q d hd hK))

/-- Any actual pairing of a clean copy gives its canonical least representative. -/
theorem representative_min_of_pairing (φ : K → C → Fin n) (p : Pairing K)
    (i : K) (hi : Clean φ i) (heq : φ (p.val i) = φ i) (x : C) :
    representative φ x i = min i (p.val i) := by
  classical
  have hj : p.val i ∈ labelFiber φ x (φ i x) := by simp [heq]
  have hf : labelFiber φ x (φ i x) = ({i, p.val i} : Finset K) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp
      · exact hj
    · rw [hi x]
      simp [p.ne_self i, (p.ne_self i).symm]
  apply le_antisymm
  · exact le_min (representative_le φ x i) (Finset.min'_le _ _ hj)
  · have hm := Finset.min'_mem (labelFiber φ x (φ i x)) ⟨i, by simp⟩
    change representative φ x i ∈ labelFiber φ x (φ i x) at hm
    rw [hf] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- The same reconstruction data can use a constrained pairing carrier. -/
abbrev PatternCodeWith (P C K : Type*) [Fintype K] (r : ℕ) :=
  (M : {M : Finset K // M.card ≤ r}) × (P × (M.val → C → M.val))

def decodePatternCodeWith {P : Type*} (toPairing : P → Pairing K)
    (r : ℕ) (code : PatternCodeWith P C K r) : C → K → K := by
  classical
  exact fun x i => if hi : i ∈ code.1.val then (code.2.2 ⟨i,hi⟩ x).val
    else min i ((toPairing code.2.1).val i)

theorem card_patternCodeWith_le {P : Type*} [Fintype P] (r : ℕ) :
    Fintype.card (PatternCodeWith P C K r) ≤
      Fintype.card P * (Fintype.card K + 1) ^ ((Fintype.card C + 1) * r + 1) := by
  classical
  let b := Fintype.card K + 1
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hp (M : {M : Finset K // M.card ≤ r}) :
      Fintype.card (M.val → C → M.val) ≤ b ^ (Fintype.card C * r) := by
    simp only [Fintype.card_fun, Fintype.card_coe]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le (Finset.card_le_univ M.val)) _).trans
      (Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ M.property))
  calc
    _ = ∑ M : {M : Finset K // M.card ≤ r},
        Fintype.card P * Fintype.card (M.val → C → M.val) := by
      simp [PatternCodeWith, Fintype.card_sigma, Fintype.card_prod]
    _ ≤ ∑ _M : {M : Finset K // M.card ≤ r},
        Fintype.card P * b ^ (Fintype.card C * r) :=
      Finset.sum_le_sum fun M _ => Nat.mul_le_mul_left _ (hp M)
    _ = Fintype.card {M : Finset K // M.card ≤ r} *
        (Fintype.card P * b ^ (Fintype.card C * r)) := by simp [Nat.mul_comm]
    _ ≤ b ^ (r + 1) * (Fintype.card P * b ^ (Fintype.card C * r)) :=
      Nat.mul_le_mul_right _ (card_bounded_finsets_le (K := K) r)
    _ = _ := by
      change _ = Fintype.card P * b ^ ((Fintype.card C + 1) * r + 1)
      rw [mul_left_comm, ← pow_add]
      congr 2
      ring

theorem card_patternCodeWith_zero {P : Type*} [Fintype P] :
    Fintype.card (PatternCodeWith P C K 0) = Fintype.card P := by
  classical
  letI : Unique {M : Finset K // M.card ≤ 0} := {
    default := ⟨∅, by simp⟩
    uniq M := by
      apply Subtype.ext
      apply Finset.card_eq_zero.mp
      have h := M.property
      omega }
  have hzero : ((default : {M : Finset K // M.card ≤ 0}).val).card = 0 := by
    have h := (default : {M : Finset K // M.card ≤ 0}).property
    omega
  simp [PatternCodeWith, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, hzero]


end OrderedCopies

end
end GraphMatrices.ConnectedScalarMoments

