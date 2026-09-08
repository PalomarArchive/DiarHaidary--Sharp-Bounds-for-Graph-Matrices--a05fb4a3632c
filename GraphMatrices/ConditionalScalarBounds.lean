import GraphMatrices.ConditionalScalarLaw
import GraphMatrices.ScalarMomentBounds

/-! Quantitative bounds for the actual conditional scalar moment. -/
namespace GraphMatrices.ConditionalScalarBounds
noncomputable section
open ConditionalScalarLaw ConditionalScalarMoments ScalarMomentBounds
open ConnectedMomentCounting ConnectedScalarMoments OccupationCreation.Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]

theorem card_groupFiber (S : Bool × K → Finset E) (e : E) (b : Bool) :
    (Finset.univ.filter (fun i : K => e ∈ S (b,i))).card =
      ((Finset.univ.filter (fun i : Bool × K => e ∈ S i)).filter (fun i => i.1=b)).card := by
  apply Finset.card_bij (fun i _ => (b,i))
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact congrArg Prod.snd h
  · intro i hi
    have hb : i.1=b := (Finset.mem_filter.mp hi).2
    refine ⟨i.2, ?_, Prod.ext hb.symm rfl⟩
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [show (b,i.2)=i from Prod.ext hb.symm rfl]
    exact he

theorem evenFamily_of_groups (S : Bool × K → Finset E)
    (h : ∀ b, EvenFamily (fun i => S (b,i))) : EvenFamily S := by
  intro e
  let T := Finset.univ.filter (fun i : Bool × K => e ∈ S i)
  have ht := h true e
  have hf := h false e
  rw [card_groupFiber S e true] at ht
  rw [card_groupFiber S e false] at hf
  have heq : T.filter (fun i => ¬i.1=true) = T.filter (fun i => i.1=false) := by
    ext i
    cases i.1 <;> simp
  have hc := Finset.card_filter_add_card_filter_not (s := T) (fun i => i.1=true)
  rw [heq] at hc
  have hp := ht.add hf
  change Even ((T.filter (fun i => i.1=true)).card+(T.filter (fun i => i.1=false)).card) at hp
  rw [hc] at hp
  exact hp

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {n : ℕ}

def chosenRole (incident : D → Finset C) (chosen : D) (e : Primitive incident n) : Prop :=
  e.1=chosen

instance chosenRoleDecidable (incident : D → Finset C) (chosen : D) :
    DecidablePred (chosenRole (n := n) incident chosen) := fun e => inferInstanceAs (Decidable (e.1=chosen))

/-- The exact replica parity condition implies the concrete connected-copy constraints. -/
theorem replica_surviving_groupEven (incident : D → Finset C) (chosen : D) (q : ℕ)
    (φ : Bool × Fin (2*q) → C → Fin n)
    (hφ : ((∀ b, EvenFamily (fun i => (edges incident (φ (b,i))).filter (chosenRole incident chosen))) ∧
      EvenFamily (fun i => (edges incident (φ i)).filter (fun e => ¬chosenRole incident chosen e)))) :
    GroupEvenEdges incident chosen Prod.fst φ := by
  have ha (b : Bool) := (evenFamily_filter_iff (fun i => edges incident (φ (b,i)))
    (chosenRole incident chosen)).mp (hφ.1 b)
  have hs := (evenFamily_filter_iff (fun i => edges incident (φ i))
    (fun e => ¬chosenRole incident chosen e)).mp hφ.2
  constructor
  · intro e
    by_cases he : chosenRole incident chosen e
    · have hg : ∀ b, Even ((Finset.univ.filter (fun i : Fin (2*q) => e ∈ edges incident (φ (b,i)))).card) :=
        fun b => ha b e he
      let T := Finset.univ.filter (fun i : Bool × Fin (2*q) => e ∈ edges incident (φ i))
      have ht := hg true
      have hf := hg false
      rw [card_groupFiber (fun i => edges incident (φ i)) e true] at ht
      rw [card_groupFiber (fun i => edges incident (φ i)) e false] at hf
      have heq : T.filter (fun i => ¬i.1=true) = T.filter (fun i => i.1=false) := by
        ext i
        cases i.1 <;> simp
      have hc := Finset.card_filter_add_card_filter_not (s := T) (fun i => i.1=true)
      rw [heq] at hc
      have hp := ht.add hf
      change Even ((T.filter (fun i => i.1=true)).card+(T.filter (fun i => i.1=false)).card) at hp
      rw [hc] at hp
      exact hp
    · exact hs e he
  · intro i b
    have hp := ha b (primitive incident (φ i) chosen) rfl
    rw [card_groupFiber (fun j => edges incident (φ j)) (primitive incident (φ i) chosen) b] at hp
    exact hp

/-- The exact replica parity condition implies the concrete connected-copy constraints. -/
theorem replica_surviving_groupEven_selected (incident : D → Finset C) (chosen : D)
    (attached : Primitive incident n → Prop) [DecidablePred attached]
    (hattached : ∀ a : C → Fin n, attached (primitive incident a chosen)) (q : ℕ)
    (φ : Bool × Fin (2*q) → C → Fin n)
    (hφ : ((∀ b, EvenFamily (fun i => (edges incident (φ (b,i))).filter attached)) ∧
      EvenFamily (fun i => (edges incident (φ i)).filter (fun e => ¬attached e)))) :
    GroupEvenEdges incident chosen Prod.fst φ := by
  have ha (b : Bool) := (evenFamily_filter_iff (fun i => edges incident (φ (b,i)))
    attached).mp (hφ.1 b)
  have hs := (evenFamily_filter_iff (fun i => edges incident (φ i))
    (fun e => ¬attached e)).mp hφ.2
  constructor
  · intro e
    by_cases he : attached e
    · have hg : ∀ b, Even ((Finset.univ.filter (fun i : Fin (2*q) => e ∈ edges incident (φ (b,i)))).card) :=
        fun b => ha b e he
      let T := Finset.univ.filter (fun i : Bool × Fin (2*q) => e ∈ edges incident (φ i))
      have ht := hg true
      have hf := hg false
      rw [card_groupFiber (fun i => edges incident (φ i)) e true] at ht
      rw [card_groupFiber (fun i => edges incident (φ i)) e false] at hf
      have heq : T.filter (fun i => ¬i.1=true) = T.filter (fun i => i.1=false) := by
        ext i
        cases i.1 <;> simp
      have hc := Finset.card_filter_add_card_filter_not (s := T) (fun i => i.1=true)
      rw [heq] at hc
      have hp := ht.add hf
      change Even ((T.filter (fun i => i.1=true)).card+(T.filter (fun i => i.1=false)).card) at hp
      rw [hc] at hp
      exact hp
    · exact hs e he
  · intro i b
    have hp := ha b (primitive incident (φ i) chosen) (hattached (φ i))
    rw [card_groupFiber (fun j => edges incident (φ j)) (primitive incident (φ i) chosen) b] at hp
    exact hp

abbrev GroupSurviving (incident : D → Finset C) (chosen : D) (q n : ℕ) :=
  {φ : Bool × Fin (2*q) → C → Fin n // GroupEvenEdges incident chosen Prod.fst φ}

def groupSurvivingDefectEquiv (incident : D → Finset C) (chosen : D) (q : ℕ) :
    GroupSurviving incident chosen q n ≃
      ((d : Fin (Fintype.card C*(2*q)+1)) × ReplicaDefectAssignments incident chosen q d.val n) where
  toFun a := ⟨⟨defect (2*q) a.val,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,⟨a.val,a.property,rfl⟩⟩
  invFun a := ⟨a.2.val,a.2.property.1⟩
  left_inv a := rfl
  right_inv a := by
    obtain ⟨⟨d,hd⟩,φ,hφ,heq⟩ := a
    dsimp
    change defect (2*q) φ=d at heq
    subst d
    rfl

theorem card_groupSurviving_le_series [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q : ℕ) :
    Fintype.card (GroupSurviving incident chosen q n) ≤
      pairingNumber q ^ 2 * defectSeries ((4*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*(2*q)) := by
  rw [Fintype.card_congr (groupSurvivingDefectEquiv incident chosen q),Fintype.card_sigma]
  have hcount (d : ℕ) : Fintype.card (ReplicaDefectAssignments incident chosen q d n) ≤
      pairingNumber q ^ 2 * ((4*q+1)^(6*Fintype.card C+8))^d * n^(Fintype.card C*(2*q)-d) := by
    by_cases hd : d=0
    · subst d
      simpa using card_replicaDefectAssignments_zero_le incident hincident hconnected chosen hchosen q
    · simpa only [←pow_mul] using card_replicaDefectAssignments_le incident hincident hconnected chosen hchosen q d (by omega)
  calc
    _ ≤ ∑ d : Fin (Fintype.card C*(2*q)+1),
        pairingNumber q ^ 2 * ((4*q+1)^(6*Fintype.card C+8))^d.val * n^(Fintype.card C*(2*q)-d.val) :=
      Finset.sum_le_sum (fun d _ => hcount d.val)
    _ = _ := by
      simp only [defectSeries,Finset.mul_sum,mul_assoc]
      exact Fin.sum_univ_eq_sum_range (fun d : ℕ => pairingNumber q ^ 2 *
        (((4*q+1)^(6*Fintype.card C+8))^d * n^(Fintype.card C*(2*q)-d))) _

def connectedConditionalMoment (incident : D → Finset C) (chosen : D) (q : ℕ) :
    (Primitive incident n → Bool) → ℝ :=
  conditionalMoment (edges incident) (chosenRole incident chosen) (2*q)

/-- The actual conditional second moment is bounded by the explicit two-replica defect sum. -/
theorem connectedConditionalMoment_second_le_series [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty) (q : ℕ) :
    Walsh.expectation (fun η => connectedConditionalMoment (n := n) incident chosen q η ^ 2) ≤
      (pairingNumber q ^ 2 * defectSeries ((4*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*(2*q)) : ℕ) := by
  unfold connectedConditionalMoment
  rw [conditionalMoment_second_eq_card]
  apply Nat.cast_le.mpr
  let f : ReplicaSurviving (edges (n := n) incident) (chosenRole incident chosen) (2*q) →
      GroupSurviving incident chosen q n := fun a =>
    ⟨a.val,replica_surviving_groupEven incident chosen q a.val a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : GroupSurviving incident chosen q n => z.val) h)
  exact (Fintype.card_le_of_injective f hf).trans
    (card_groupSurviving_le_series incident hincident hconnected chosen hchosen q)


/-- Arbitrary attached coordinates may be integrated, provided one whole attaching role is included. -/
theorem conditionalMoment_second_le_series_selected [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty)
    (attached : Primitive incident n → Prop) [DecidablePred attached]
    (hattached : ∀ a : C → Fin n, attached (primitive incident a chosen)) (q : ℕ) :
    Walsh.expectation (fun η => conditionalMoment (edges incident) attached (2*q) η ^ 2) ≤
      (pairingNumber q ^ 2 * defectSeries ((4*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*(2*q)) : ℕ) := by
  rw [conditionalMoment_second_eq_card]
  apply Nat.cast_le.mpr
  let f : ReplicaSurviving (edges (n := n) incident) attached (2*q) →
      GroupSurviving incident chosen q n := fun a =>
    ⟨a.val,replica_surviving_groupEven_selected incident chosen attached hattached q a.val a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : GroupSurviving incident chosen q n => z.val) h)
  exact (Fintype.card_le_of_injective f hf).trans
    (card_groupSurviving_le_series incident hincident hconnected chosen hchosen q)

theorem conditionalMoment_mean_ge_baseline [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e)
    (attached : Primitive incident n → Prop) [DecidablePred attached] (q : ℕ) :
    (pairingNumber q*(n.descFactorial q)^Fintype.card C : ℕ) ≤
      Walsh.expectation (conditionalMoment (edges incident) attached (2*q)) := by
  rw [expect_conditionalMoment]
  exact connectedScalar_moment_ge_baseline incident hincident q

theorem conditionalMoment_mean_le_series [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (attached : Primitive incident n → Prop) [DecidablePred attached] (q : ℕ) :
    Walsh.expectation (conditionalMoment (edges incident) attached (2*q)) ≤
      (pairingNumber q * defectSeries ((2*q+1)^(6*Fintype.card C+8)) n (Fintype.card C*q) : ℕ) := by
  rw [expect_conditionalMoment]
  exact connectedScalar_moment_le_series incident hincident hconnected q

/-- Every actual even conditional moment is nonnegative pointwise. -/
theorem conditionalMoment_even_nonneg {A : Type*} [Fintype A] (S : A → Finset E) (attached : E → Prop)
    [DecidablePred attached] (q : ℕ) (η : E → Bool) :
    0 ≤ conditionalMoment S attached (2*q) η := by
  unfold conditionalMoment Walsh.expectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun ε _ => Even.pow_nonneg (even_two_mul q) _)
  · positivity

end
end GraphMatrices.ConditionalScalarBounds



