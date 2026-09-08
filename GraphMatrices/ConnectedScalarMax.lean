import GraphMatrices.ConditionalMaxProbability

/-! An unconditional finite lower bound for maxima of connected scalar samples. -/
namespace GraphMatrices.ConnectedScalarMax
noncomputable section
open ConditionalScalarLaw ConditionalScalarBounds ConditionalMaxProbability
open ConnectedScalarMoments ScalarMomentBounds OccupationCreation.Colored
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {C D I : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] {n : ℕ}

/-- Exact lower Gaussian-baseline count. -/
def baseline (c n q : ℕ) : ℝ := (pairingNumber q : ℝ)*(n.descFactorial q : ℝ)^c
/-- Shared defect polynomial for the two-replica and fourth moment bounds. -/
def replicaSeries (c n q : ℕ) : ℝ := defectSeries ((4*q+1)^(6*c+8)) n (c*(2*q))
def replicaBound (c n q : ℕ) : ℝ := (pairingNumber q : ℝ)^2 * replicaSeries c n q
def fourthBound (c n q : ℕ) : ℝ := (pairingNumber (2*q) : ℝ) * replicaSeries c n q

theorem defectSeries_pos (B n t : ℕ) (hn : 0 < n) : 0 < defectSeries B n t := by
  have h := Finset.single_le_sum (fun i (_ : i∈Finset.range (t+1)) =>
    Nat.zero_le (B^i*n^(t-i))) (Finset.mem_range.mpr (Nat.zero_lt_succ t))
  have hn' : 0<n^t := pow_pos hn t
  simp only [pow_zero,one_mul,Nat.sub_zero] at h
  exact hn'.trans_le h

theorem baseline_pos (c n q : ℕ) (hqn : q≤n) : 0 < baseline c n q := by
  have hd : 0<n.descFactorial q := Nat.descFactorial_pos.mpr hqn
  have hp : 0<(pairingNumber q : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos q)
  dsimp [baseline]
  positivity

theorem replicaSeries_pos (c n q : ℕ) (hn : 0<n) : 0<replicaSeries c n q :=
  Nat.cast_pos.mpr (defectSeries_pos _ _ _ hn)

theorem replicaBound_pos (c n q : ℕ) (hn : 0<n) : 0<replicaBound c n q := by
  have hp : 0<(pairingNumber q : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos q)
  have hs := replicaSeries_pos c n q hn
  dsimp [replicaBound]
  positivity

theorem fourthBound_pos (c n q : ℕ) (hn : 0<n) : 0<fourthBound c n q := by
  have hp : 0<(pairingNumber (2*q) : ℝ) := Nat.cast_pos.mpr (pairingNumber_pos (2*q))
  have hs := replicaSeries_pos c n q hn
  dsimp [fourthBound]
  positivity

def scalarPower (incident : D → Finset C) (attached : Primitive incident n → Prop)
    [DecidablePred attached] (q : ℕ) (η ε : Primitive incident n → Bool) : ℝ :=
  splitScalar (edges incident) attached η ε ^ (2*q)

theorem scalarPower_nonneg (incident : D → Finset C) (attached : Primitive incident n → Prop)
    [DecidablePred attached] (q : ℕ) (η ε : Primitive incident n → Bool) :
    0 ≤ scalarPower incident attached q η ε := Even.pow_nonneg (even_two_mul q) _

theorem conditionalFirst_scalarPower (incident : D → Finset C) (attached : Primitive incident n → Prop)
    [DecidablePred attached] (q : ℕ) :
    conditionalFirst independentSignLaw (scalarPower incident attached q) =
      conditionalMoment (edges incident) attached (2*q) := by
  funext η
  exact independentSignLaw_expect_eq_walsh _

theorem conditionalSecond_scalarPower (incident : D → Finset C) (attached : Primitive incident n → Prop)
    [DecidablePred attached] (q : ℕ) :
    conditionalSecond independentSignLaw (scalarPower incident attached q) =
      conditionalMoment (edges incident) attached (2*(2*q)) := by
  funext η
  unfold conditionalSecond scalarPower conditionalMoment
  rw [independentSignLaw_expect_eq_walsh]
  congr 1
  funext ε
  rw [←pow_mul]
  congr 1
  omega

/-- The maximum event uses actual independently sampled attaching signs and shared
internal signs; every moment hypothesis has been discharged by finite graph counting. -/
theorem connected_sample_max_probability [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty)
    (attached : Primitive incident n → Prop) [DecidablePred attached]
    (hattached : ∀ a : C → Fin n, attached (primitive incident a chosen))
    (q : ℕ) (hn : 0<n) (hqn : q≤n) :
    (baseline (Fintype.card C) n q)^2/(8*replicaBound (Fintype.card C) n q) *
      (1-(1-(baseline (Fintype.card C) n q)^4 /
        (128*replicaBound (Fintype.card C) n q*fourthBound (Fintype.card C) n q))^Fintype.card I) ≤
      independentSignLaw.expect (fun η =>
        (FiniteLaw.independentProduct (fun _ : I => (independentSignLaw : FiniteLaw (Primitive incident n → Bool)))).prob
          {ε | ∃ i, baseline (Fintype.card C) n q/4 ≤ scalarPower incident attached q η (ε i)}) := by
  apply conditional_sample_max_probability_closed independentSignLaw independentSignLaw
    (scalarPower incident attached q) (scalarPower_nonneg incident attached q)
    (baseline (Fintype.card C) n q) (replicaBound (Fintype.card C) n q)
    (fourthBound (Fintype.card C) n q) (baseline_pos _ _ _ hqn)
    (replicaBound_pos _ _ _ hn) (fourthBound_pos _ _ _ hn)
  · rw [conditionalFirst_scalarPower,independentSignLaw_expect_eq_walsh]
    simpa only [baseline,Nat.cast_mul,Nat.cast_pow] using
      conditionalMoment_mean_ge_baseline incident hincident attached q
  · simp_rw [conditionalFirst_scalarPower]
    rw [independentSignLaw_expect_eq_walsh]
    simpa only [replicaBound,replicaSeries,Nat.cast_mul,Nat.cast_pow] using
      conditionalMoment_second_le_series_selected incident hincident hconnected chosen hchosen attached hattached q
  · rw [conditionalSecond_scalarPower,independentSignLaw_expect_eq_walsh]
    have h := conditionalMoment_mean_le_series incident hincident hconnected attached (2*q)
    have heq : 2*(2*q)+1=4*q+1 := by omega
    simpa only [fourthBound,replicaSeries,Nat.cast_mul,heq] using h

end
end GraphMatrices.ConnectedScalarMax
