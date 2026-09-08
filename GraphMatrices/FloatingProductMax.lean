import GraphMatrices.ConditionalProductMoments
import GraphMatrices.FloatingComponentScalar

/-! A simultaneous scalar-product excursion for all actual attached floating components. -/

namespace GraphMatrices.FloatingProductMax

noncomputable section
open SeparatorFactorization FloatingComponentScalar OccupationCreation.Colored
open ConnectedScalarMax ConditionalScalarLaw ConditionalScalarBounds ConditionalMaxProbability
open ConditionalProductMoments ScalarMomentBounds
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (m q : ℕ)

abbrev ComponentPrimitive (C : FloatingComponent G U V S) := Primitive (incident G U V S C) m
abbrev GlobalPrimitive := Σ C : FloatingComponent G U V S, ComponentPrimitive G U V S m C

def attached (C : FloatingComponent G U V S) (p : ComponentPrimitive G U V S m C) : Prop :=
  AttachedRole G U V S C p.1

def componentPower (C : FloatingComponent G U V S) :=
  scalarPower (incident G U V S C) (attached G U V S m C) q

def jointPower := productField (ComponentPrimitive G U V S m) (componentPower G U V S m q)

def baselineProduct : ℝ := ∏ C : FloatingComponent G U V S, baseline (Fintype.card (Interior G U V S C)) m q
def replicaProduct : ℝ := ∏ C : FloatingComponent G U V S, replicaBound (Fintype.card (Interior G U V S C)) m q
def fourthProduct : ℝ := ∏ C : FloatingComponent G U V S, fourthBound (Fintype.card (Interior G U V S C)) m q

theorem component_mean_ge (hcore : BoundaryCore G U V) (C : FloatingComponent G U V S) :
    baseline (Fintype.card (Interior G U V S C)) m q ≤
      independentSignLaw.expect (conditionalFirst independentSignLaw (componentPower G U V S m q C)) := by
  have ha := floating_attached_of_boundaryCore hcore C.property
  rw [componentPower, conditionalFirst_scalarPower, independentSignLaw_expect_eq_walsh]
  simpa only [baseline, Nat.cast_mul, Nat.cast_pow] using
    conditionalMoment_mean_ge_baseline (incident G U V S C)
      (incident_covered_of_attached G U V S C ha) (attached G U V S m C) q

theorem component_conditional_sq_le (hcore : BoundaryCore G U V) (C : FloatingComponent G U V S) :
    independentSignLaw.expect (fun η =>
      conditionalFirst independentSignLaw (componentPower G U V S m q C) η ^ 2) ≤
      replicaBound (Fintype.card (Interior G U V S C)) m q := by
  have ha := floating_attached_of_boundaryCore hcore C.property
  obtain ⟨chosen, hchosen⟩ := exists_attaching_role G U V S C ha
  simp_rw [componentPower, conditionalFirst_scalarPower]
  rw [independentSignLaw_expect_eq_walsh]
  simpa only [replicaBound, replicaSeries, Nat.cast_mul, Nat.cast_pow] using
    conditionalMoment_second_le_series_selected (incident G U V S C)
      (incident_covered_of_attached G U V S C ha) (incident_connected G U V S C)
      chosen (incident_nonempty G U V S C chosen) (attached G U V S m C)
      (fun _ => hchosen) q

theorem component_fourth_le (hcore : BoundaryCore G U V) (C : FloatingComponent G U V S) :
    independentSignLaw.expect (conditionalSecond independentSignLaw (componentPower G U V S m q C)) ≤
      fourthBound (Fintype.card (Interior G U V S C)) m q := by
  have ha := floating_attached_of_boundaryCore hcore C.property
  rw [componentPower, conditionalSecond_scalarPower, independentSignLaw_expect_eq_walsh]
  have h := conditionalMoment_mean_le_series (incident G U V S C)
    (incident_covered_of_attached G U V S C ha) (incident_connected G U V S C)
    (attached G U V S m C) (2*q)
  have heq : 2*(2*q)+1 = 4*q+1 := by omega
  simpa only [fourthBound, replicaSeries, Nat.cast_mul, heq] using h

theorem joint_mean_ge (hcore : BoundaryCore G U V) (hmq : q ≤ m) :
    baselineProduct G U V S m q ≤
      independentSignLaw.expect (conditionalFirst independentSignLaw (jointPower G U V S m q)) := by
  rw [jointPower, expect_conditionalFirst_product]
  exact Finset.prod_le_prod (fun C _ => (baseline_pos _ _ _ hmq).le)
    (fun C _ => component_mean_ge G U V S m q hcore C)

theorem joint_conditional_sq_le (hcore : BoundaryCore G U V) :
    independentSignLaw.expect (fun η =>
      conditionalFirst independentSignLaw (jointPower G U V S m q) η ^ 2) ≤
      replicaProduct G U V S m q := by
  rw [jointPower, expect_conditionalFirst_product_sq]
  exact Finset.prod_le_prod
    (fun C _ => FiniteLaw.expect_nonneg independentSignLaw (fun η => sq_nonneg _))
    (fun C _ => component_conditional_sq_le G U V S m q hcore C)

theorem joint_fourth_le (hcore : BoundaryCore G U V) :
    independentSignLaw.expect (conditionalSecond independentSignLaw (jointPower G U V S m q)) ≤
      fourthProduct G U V S m q := by
  rw [jointPower, expect_conditionalSecond_product]
  exact Finset.prod_le_prod
    (fun C _ => FiniteLaw.expect_nonneg independentSignLaw
      (fun η => FiniteLaw.expect_nonneg independentSignLaw (fun ε => sq_nonneg _)))
    (fun C _ => component_fourth_le G U V S m q hcore C)

theorem jointPower_nonneg (η ε : GlobalPrimitive G U V S m → Bool) :
    0 ≤ jointPower G U V S m q η ε :=
  Finset.prod_nonneg (fun C _ => scalarPower_nonneg _ _ _ _ _)

/-- One sample index simultaneously makes the product of all floating fields large.
The graph, conditional-moment, and block-independence hypotheses are all discharged. -/
theorem floating_product_sample_max_probability {I : Type*} [Fintype I] [DecidableEq I]
    (hcore : BoundaryCore G U V) (hm : 0 < m) (hmq : q ≤ m) :
    (baselineProduct G U V S m q)^2 / (8 * replicaProduct G U V S m q) *
      (1 - (1 - (baselineProduct G U V S m q)^4 /
        (128 * replicaProduct G U V S m q * fourthProduct G U V S m q)) ^ Fintype.card I) ≤
      independentSignLaw.expect (fun η : GlobalPrimitive G U V S m → Bool =>
        (FiniteLaw.independentProduct (fun _ : I =>
          (independentSignLaw : FiniteLaw (GlobalPrimitive G U V S m → Bool)))).prob
          {ε | ∃ i, baselineProduct G U V S m q / 4 ≤ jointPower G U V S m q η (ε i)}) := by
  apply conditional_sample_max_probability_closed independentSignLaw independentSignLaw
    (jointPower G U V S m q) (jointPower_nonneg G U V S m q)
    (baselineProduct G U V S m q) (replicaProduct G U V S m q) (fourthProduct G U V S m q)
  · exact Finset.prod_pos (fun C _ => baseline_pos _ _ _ hmq)
  · exact Finset.prod_pos (fun C _ => replicaBound_pos _ _ _ hm)
  · exact Finset.prod_pos (fun C _ => fourthBound_pos _ _ _ hm)
  · exact joint_mean_ge G U V S m q hcore hmq
  · exact joint_conditional_sq_le G U V S m q hcore
  · exact joint_fourth_le G U V S m q hcore

end
end GraphMatrices.FloatingProductMax
