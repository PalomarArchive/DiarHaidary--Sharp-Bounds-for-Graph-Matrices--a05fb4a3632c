import GraphMatrices.ConnectedScalarMoments

/-! Exact replica-group constraints for connected scalar conditional moments. -/

namespace GraphMatrices.ConditionalScalarMoments

noncomputable section

open ConnectedMomentCounting ConnectedScalarMoments OccupationCreation.Colored
open scoped BigOperators

attribute [local instance] Classical.propDecidable

set_option synthInstance.maxSize 512

variable {C D K : Type*} [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {n : ℕ}

/-- Necessary parity conditions after one attached edge role is cloned between
replica groups. Shared edges retain ordinary even parity; the chosen attached
edge has even parity separately in each group. This is an explicit finite
configuration condition, not a conditional-moment bound. -/
def GroupEvenEdges (incident : D → Finset C) (chosen : D) (group : K → Bool)
    (φ : K → C → Fin n) : Prop :=
  EvenEdges incident φ ∧ ∀ i b,
    Even (((edgeFiber incident φ (primitive incident (φ i) chosen)).filter
      (fun j => group j = b)).card)

/-- A clean matching copy must belong to the same replica group. -/
theorem clean_partner_same_group (incident : D → Finset C) (chosen : D)
    (hchosen : (incident chosen).Nonempty) (group : K → Bool)
    (φ : K → C → Fin n) (hφ : GroupEvenEdges incident chosen group φ)
    (i j : K) (hi : Clean φ i) (hji : φ j = φ i) : group j = group i := by
  classical
  obtain ⟨x, hx⟩ := hchosen
  let T := (edgeFiber incident φ (primitive incident (φ i) chosen)).filter
    (fun k => group k = group i)
  have himem : i ∈ T := Finset.mem_filter.mpr ⟨own_edge_mem_fiber incident φ i chosen, rfl⟩
  have hcard : 2 ≤ T.card := by
    have hp := Finset.card_pos.mpr ⟨i, himem⟩
    obtain ⟨r, hr⟩ := hφ.2 i (group i)
    change T.card = r + r at hr
    omega
  have hsubset : T ⊆ labelFiber φ x (φ i x) :=
    fun k hk => edgeFiber_subset_labelFiber incident φ i chosen x hx (Finset.mem_filter.mp hk).1
  have heq : T = labelFiber φ x (φ i x) :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hi x]; exact hcard)
  have hj : j ∈ T := by rw [heq]; simp [hji]
  exact (Finset.mem_filter.mp hj).2

namespace Pairing

variable {A : Type*}

/-- Restrict a pairing to any invariant subset. -/
def restrict (p : ConnectedScalarMoments.Pairing A) (s : A → Prop)
    (hs : ∀ i, s i → s (p.val i)) : ConnectedScalarMoments.Pairing {i // s i} :=
  ⟨fun i => ⟨p.val i.val, hs i.val i.property⟩,
    (by intro i; apply Subtype.ext; exact p.involutive i.val),
    (by intro i h; exact p.ne_self i.val (congrArg Subtype.val h))⟩

/-- Extend a pairing on a subset by pairing its even-cardinality complement. -/
def extend [Fintype A] (s : A → Prop) [DecidablePred s]
    (p : ConnectedScalarMoments.Pairing {i // s i}) (hA : Even (Fintype.card A)) :
    ConnectedScalarMoments.Pairing A := by
  classical
  have hcompl : Even (Fintype.card {i // ¬s i}) := by
    rw [Fintype.card_subtype_compl]
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := p.even_card
    exact ⟨q-r, by omega⟩
  let q : ConnectedScalarMoments.Pairing {i // ¬s i} :=
    Classical.choice (ConnectedScalarMoments.Pairing.nonempty_of_even hcompl)
  let f : A → A := fun i => if hi : s i then (p.val ⟨i, hi⟩).val else (q.val ⟨i, hi⟩).val
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : s i
    · have hc := (p.val ⟨i, hi⟩).property
      simpa only [f, dif_pos hi, dif_pos hc] using congrArg Subtype.val (p.involutive ⟨i, hi⟩)
    · have hc := (q.val ⟨i, hi⟩).property
      simpa only [f, dif_neg hi, dif_neg hc] using congrArg Subtype.val (q.involutive ⟨i, hi⟩)
  · intro i h
    by_cases hi : s i
    · exact p.ne_self ⟨i, hi⟩ (Subtype.ext (by simpa only [f, dif_pos hi] using h))
    · exact q.ne_self ⟨i, hi⟩ (Subtype.ext (by simpa only [f, dif_neg hi] using h))

theorem extend_apply_of_mem [Fintype A] (s : A → Prop) [DecidablePred s]
    (p : ConnectedScalarMoments.Pairing {i // s i}) (hA : Even (Fintype.card A))
    (i : A) (hi : s i) : (extend s p hA).val i = (p.val ⟨i, hi⟩).val := by
  simp only [extend, dif_pos hi]

end Pairing


/-- Replica pairings retain a separate pairing for each group. -/
abbrev ReplicaPairing (q : ℕ) := Bool → ConnectedScalarMoments.Pairing (Fin (2*q))

def replicaPairingFull (q : ℕ) (p : ReplicaPairing q) :
    ConnectedScalarMoments.Pairing (Bool × Fin (2*q)) :=
  ⟨fun z => (z.1, (p z.1).val z.2),
    (by intro z; exact Prod.ext rfl ((p z.1).involutive z.2)),
    (by intro z h; exact (p z.1).ne_self z.2 (congrArg Prod.snd h))⟩

theorem card_replicaPairing (q : ℕ) :
    Fintype.card (ReplicaPairing q) = pairingNumber q ^ 2 := by
  simp [ReplicaPairing, pairingNumber]

def cleanGroupPairing [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident) (chosen : D)
    (hchosen : (incident chosen).Nonempty) (q : ℕ)
    (φ : (Bool × Fin (2*q)) → C → Fin n)
    (hφ : GroupEvenEdges incident chosen Prod.fst φ) (b : Bool) :
    ConnectedScalarMoments.Pairing {i : Fin (2*q) // Clean φ (b,i)} := by
  classical
  let p := cleanPairing incident hconnected φ hφ.1
  have hg (i : {i // Clean φ i}) : (p.val i).val.1 = i.val.1 :=
    clean_partner_same_group incident chosen hchosen Prod.fst φ hφ i.val
      (p.val i).val i.property (cleanPairing_assignment incident hconnected φ hφ.1 i)
  let f : {i : Fin (2*q) // Clean φ (b,i)} → {i : Fin (2*q) // Clean φ (b,i)} :=
    fun i => ⟨(p.val ⟨(b,i.val),i.property⟩).val.2, by
      have heq : (b,(p.val ⟨(b,i.val),i.property⟩).val.2) =
          (p.val ⟨(b,i.val),i.property⟩).val := Prod.ext (hg ⟨(b,i.val),i.property⟩).symm rfl
      rw [heq]
      exact (p.val ⟨(b,i.val),i.property⟩).property⟩
  have hf (i : {i : Fin (2*q) // Clean φ (b,i)}) :
      (⟨(b,(f i).val),(f i).property⟩ : {i // Clean φ i}) =
        p.val ⟨(b,i.val),i.property⟩ := by
    apply Subtype.ext
    exact Prod.ext (hg ⟨(b,i.val),i.property⟩).symm rfl
  refine ⟨f, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    change (p.val ⟨(b,(f i).val),(f i).property⟩).val.2 = i.val
    rw [hf i, p.involutive ⟨(b,i.val),i.property⟩]
  · intro i hi
    apply p.ne_self ⟨(b,i.val),i.property⟩
    rw [← hf i, hi]

theorem cleanGroupPairing_assignment [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident) (chosen : D)
    (hchosen : (incident chosen).Nonempty) (q : ℕ)
    (φ : (Bool × Fin (2*q)) → C → Fin n)
    (hφ : GroupEvenEdges incident chosen Prod.fst φ) (b : Bool)
    (i : {i : Fin (2*q) // Clean φ (b,i)}) :
    φ (b,((cleanGroupPairing incident hconnected chosen hchosen q φ hφ b).val i).val) =
      φ (b,i.val) := by
  let p := cleanPairing incident hconnected φ hφ.1
  have hg : (p.val ⟨(b,i.val),i.property⟩).val.1 = b :=
    clean_partner_same_group incident chosen hchosen Prod.fst φ hφ (b,i.val)
      (p.val ⟨(b,i.val),i.property⟩).val i.property
      (cleanPairing_assignment incident hconnected φ hφ.1 ⟨(b,i.val),i.property⟩)
  change φ (b,(p.val ⟨(b,i.val),i.property⟩).val.2) = _
  rw [show (b,(p.val ⟨(b,i.val),i.property⟩).val.2) =
      (p.val ⟨(b,i.val),i.property⟩).val from Prod.ext hg.symm rfl]
  exact cleanPairing_assignment incident hconnected φ hφ.1 ⟨(b,i.val),i.property⟩

def completedReplicaPairing [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident) (chosen : D)
    (hchosen : (incident chosen).Nonempty) (q : ℕ)
    (φ : (Bool × Fin (2*q)) → C → Fin n)
    (hφ : GroupEvenEdges incident chosen Prod.fst φ) : ReplicaPairing q :=
  fun b => Pairing.extend (fun i => Clean φ (b,i))
    (cleanGroupPairing incident hconnected chosen hchosen q φ hφ b)
    (by simp [even_two_mul])

theorem completedReplicaPairing_assignment [Nonempty C] (incident : D → Finset C)
    (hconnected : CrossesEveryCut incident) (chosen : D)
    (hchosen : (incident chosen).Nonempty) (q : ℕ)
    (φ : (Bool × Fin (2*q)) → C → Fin n)
    (hφ : GroupEvenEdges incident chosen Prod.fst φ)
    (i : Bool × Fin (2*q)) (hi : Clean φ i) :
    φ ((replicaPairingFull q
      (completedReplicaPairing incident hconnected chosen hchosen q φ hφ)).val i) = φ i := by
  change φ (i.1, (Pairing.extend _ _ _).val i.2) = _
  rw [Pairing.extend_apply_of_mem _ _ _ i.2 hi]
  exact cleanGroupPairing_assignment incident hconnected chosen hchosen q φ hφ i.1 ⟨i.2,hi⟩

local instance replicaOrder (q : ℕ) : LinearOrder (Bool × Fin (2*q)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

abbrev ReplicaDefectPatterns (incident : D → Finset C) (chosen : D) (q d n : ℕ) :=
  {r : Pattern C (Bool × Fin (2*q)) // ∃ φ : (Bool × Fin (2*q)) → C → Fin n,
    GroupEvenEdges incident chosen Prod.fst φ ∧ defect (2*q) φ = d ∧ normalizedPattern φ = r}

def replicaPatternWitness (incident : D → Finset C) (chosen : D) (q d : ℕ)
    (r : ReplicaDefectPatterns incident chosen q d n) : (Bool × Fin (2*q)) → C → Fin n :=
  r.property.choose

theorem replicaPatternWitness_spec (incident : D → Finset C) (chosen : D) (q d : ℕ)
    (r : ReplicaDefectPatterns incident chosen q d n) :
    GroupEvenEdges incident chosen Prod.fst (replicaPatternWitness incident chosen q d r) ∧
      defect (2*q) (replicaPatternWitness incident chosen q d r) = d ∧
        normalizedPattern (replicaPatternWitness incident chosen q d r) = r.val :=
  r.property.choose_spec

def encodeReplicaPattern [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ)
    (r : ReplicaDefectPatterns incident chosen q d n) :
    PatternCodeWith (ReplicaPairing q) C (Bool × Fin (2*q)) (6*d) := by
  classical
  let φ := replicaPatternWitness incident chosen q d r
  have hs := replicaPatternWitness_spec incident chosen q d r
  have hdefect : defect (2*q) φ = d := hs.2.1
  have hsize : (markedCopies φ).card ≤ 6*d := by
    simpa only [hdefect] using card_markedCopies_le_six_defect incident hincident φ hs.1.1
      (2*q) (by simp)
  exact ⟨⟨markedCopies φ,hsize⟩,
    completedReplicaPairing incident hconnected chosen hchosen q φ hs.1,
    fun i x => ⟨representative φ x i.val,
      representative_marked incident hconnected φ hs.1.1 i.val i.property x⟩⟩

theorem decode_encodeReplicaPattern [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ)
    (r : ReplicaDefectPatterns incident chosen q d n) :
    decodePatternCodeWith (replicaPairingFull q) (6*d)
      (encodeReplicaPattern incident hincident hconnected chosen hchosen q d r) = r.val.val := by
  let φ := replicaPatternWitness incident chosen q d r
  have hs := replicaPatternWitness_spec incident chosen q d r
  let p := replicaPairingFull q (completedReplicaPairing incident hconnected chosen hchosen q φ hs.1)
  funext x i
  have hp := congrArg (fun t : Pattern C (Bool × Fin (2*q)) => t.val x i) hs.2.2
  change representative φ x i = r.val.val x i at hp
  rw [← hp]
  dsimp only [decodePatternCodeWith, encodeReplicaPattern]
  by_cases hi : i ∈ markedCopies φ
  · rw [dif_pos hi]
  · have hclean : Clean φ i := by simpa using hi
    rw [dif_neg hi]
    exact (representative_min_of_pairing φ p i hclean
      (completedReplicaPairing_assignment incident hconnected chosen hchosen q φ hs.1 i hclean) x).symm

theorem encodeReplicaPattern_injective [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ) :
    Function.Injective (encodeReplicaPattern (n := n) incident hincident hconnected chosen hchosen q d) := by
  intro r s h
  apply Subtype.ext
  apply Subtype.ext
  simpa only [decode_encodeReplicaPattern] using
    congrArg (decodePatternCodeWith (C := C) (replicaPairingFull q) (6*d)) h

theorem card_replicaDefectPatterns_le_code [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ) :
    Fintype.card (ReplicaDefectPatterns incident chosen q d n) ≤
      Fintype.card (PatternCodeWith (ReplicaPairing q) C (Bool × Fin (2*q)) (6*d)) :=
  Fintype.card_le_of_injective _
    (encodeReplicaPattern_injective incident hincident hconnected chosen hchosen q d)

theorem card_replicaDefectPatterns_zero_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q : ℕ) :
    Fintype.card (ReplicaDefectPatterns incident chosen q 0 n) ≤ pairingNumber q ^ 2 := by
  have h := card_replicaDefectPatterns_le_code (n := n) incident hincident hconnected chosen hchosen q 0
  simpa only [Nat.mul_zero, card_patternCodeWith_zero, card_replicaPairing] using h

theorem card_replicaDefectPatterns_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (ReplicaDefectPatterns incident chosen q d n) ≤
      pairingNumber q ^ 2 * (4*q+1)^((6*Fintype.card C+8)*d) := by
  have h := (card_replicaDefectPatterns_le_code (n := n) incident hincident hconnected chosen hchosen q d).trans
    (card_patternCodeWith_le (P := ReplicaPairing q) (C := C) (K := Bool × Fin (2*q)) (6*d))
  rw [card_replicaPairing] at h
  have hc : Fintype.card (Bool × Fin (2*q)) = 4*q := by simp; omega
  rw [hc] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))
  nlinarith

abbrev ReplicaDefectAssignments (incident : D → Finset C) (chosen : D) (q d n : ℕ) :=
  {φ : (Bool × Fin (2*q)) → C → Fin n //
    GroupEvenEdges incident chosen Prod.fst φ ∧ defect (2*q) φ = d}

theorem card_replicaDefectAssignments_le_patterns (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (chosen : D) (q d : ℕ) :
    Fintype.card (ReplicaDefectAssignments incident chosen q d n) ≤
      Fintype.card (ReplicaDefectPatterns incident chosen q d n) * n^(Fintype.card C*(2*q)-d) := by
  classical
  let Code := (r : ReplicaDefectPatterns incident chosen q d n) × AssignmentsFor r.val n
  let f : ReplicaDefectAssignments incident chosen q d n → Code := fun p =>
    ⟨⟨normalizedPattern p.val, ⟨p.val,p.property.1,p.property.2,rfl⟩⟩,⟨p.val,rfl⟩⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : Code => z.2.val) h)
  have hc (r : ReplicaDefectPatterns incident chosen q d n) :
      Fintype.card (FixedCoords r.val) = Fintype.card C*(2*q)-d := by
    obtain ⟨φ,hφ,hd,hr⟩ := r.property
    exact card_fixedCoords_of_defectPattern incident hincident (2*q) d (by simp)
      ⟨r.val,⟨φ,hφ.1,hd,hr⟩⟩
  calc
    _ ≤ Fintype.card Code := Fintype.card_le_of_injective f hf
    _ = ∑ r : ReplicaDefectPatterns incident chosen q d n, Fintype.card (AssignmentsFor r.val n) := by
      simp [Code,Fintype.card_sigma]
    _ ≤ ∑ _r : ReplicaDefectPatterns incident chosen q d n, n^(Fintype.card C*(2*q)-d) := by
      apply Finset.sum_le_sum
      intro r _
      simpa only [hc r] using card_assignmentsFor_le (n := n) r.val
    _ = _ := by simp [Nat.mul_comm]

theorem card_replicaDefectAssignments_zero_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q : ℕ) :
    Fintype.card (ReplicaDefectAssignments incident chosen q 0 n) ≤
      pairingNumber q ^ 2 * n^(Fintype.card C*(2*q)) := by
  simpa only [Nat.sub_zero] using
    (card_replicaDefectAssignments_le_patterns incident hincident chosen q 0).trans
      (Nat.mul_le_mul_right _ (card_replicaDefectPatterns_zero_le incident hincident hconnected chosen hchosen q))

theorem card_replicaDefectAssignments_le [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (ReplicaDefectAssignments incident chosen q d n) ≤
      pairingNumber q ^ 2 * (4*q+1)^((6*Fintype.card C+8)*d) * n^(Fintype.card C*(2*q)-d) :=
  (card_replicaDefectAssignments_le_patterns incident hincident chosen q d).trans
    (Nat.mul_le_mul_right _ (card_replicaDefectPatterns_le incident hincident hconnected chosen hchosen q d hd))

end
end GraphMatrices.ConditionalScalarMoments





