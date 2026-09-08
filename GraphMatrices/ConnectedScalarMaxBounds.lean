import GraphMatrices.ConnectedScalarMax
import GraphMatrices.ScalarAnalyticHelpers
import GraphMatrices.SampleAmplification

namespace GraphMatrices.ConnectedScalarMax

noncomputable section
open ConditionalScalarLaw ConditionalScalarBounds ConditionalMaxProbability
open ConnectedScalarMoments ScalarMomentBounds OccupationCreation.Colored SampleAmplification
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512

variable {C D I : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] {n : ℕ}

theorem connected_sample_max_normalized (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty)
    (attached : Primitive incident n → Prop) [DecidablePred attached]
    (hattached : ∀ a : C → Fin n, attached (primitive incident a chosen))
    (q : ℕ) (hn : 0<n)
    (hsmall : 2*Fintype.card C*q*q ≤ n)
    (hseries : 2*((4*q+1)^(6*Fintype.card C+8)) ≤ n) :
    (1/64 : ℝ)*(1-(1-scalarSuccessRate q)^Fintype.card I) ≤
      independentSignLaw.expect (fun η =>
        (FiniteLaw.independentProduct (fun _ : I => (independentSignLaw : FiniteLaw (Primitive incident n → Bool)))).prob
          {ε | ∃ i, (pairingNumber q : ℝ)*(n : ℝ)^(Fintype.card C*q)/8 ≤
            scalarPower incident attached q η (ε i)}) := by
  let c := Fintype.card C
  let P : ℝ := pairingNumber q
  let Q : ℝ := pairingNumber (2*q)
  let N : ℝ := (n : ℝ)^(c*q)
  let A := P*N/2
  let B := 2*P^2*N^2
  let V := 2*Q*N^2
  have hP : 0<P := Nat.cast_pos.mpr (pairingNumber_pos q)
  have hQ : 0<Q := Nat.cast_pos.mpr (pairingNumber_pos (2*q))
  have hN : 0<N := pow_pos (Nat.cast_pos.mpr hn) _
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hbase : A ≤ baseline c n q := by
    have h := descFactorial_pow_ge_half n q c hn hsmall
    dsimp [A,baseline]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h hP.le
  have hH : replicaSeries c n q ≤ 2*N^2 := by
    have h := defectSeries_le_twice ((4*q+1)^(6*c+8)) n (c*(2*q)) hseries
    have hr : (defectSeries ((4*q+1)^(6*c+8)) n (c*(2*q)) : ℝ) ≤
        2*(n : ℝ)^(c*(2*q)) := by exact_mod_cast h
    have he : c*(2*q) = (c*q)*2 := by ring
    simpa only [replicaSeries,N,←pow_mul,he] using hr
  have hRB : replicaBound c n q ≤ B := by
    have h := mul_le_mul_of_nonneg_left hH (sq_nonneg P)
    simpa only [replicaBound,B,P,mul_assoc,mul_left_comm,mul_comm] using h
  have hVB : fourthBound c n q ≤ V := by
    have h := mul_le_mul_of_nonneg_left hH hQ.le
    simpa only [fourthBound,V,Q,mul_assoc,mul_left_comm,mul_comm] using h
  have h := conditional_sample_max_probability_closed (I := I)
    independentSignLaw independentSignLaw (scalarPower incident attached q)
    (scalarPower_nonneg incident attached q) A B V hA hB hV
    (by
      rw [conditionalFirst_scalarPower,independentSignLaw_expect_eq_walsh]
      apply hbase.trans
      simpa only [baseline,Nat.cast_mul,Nat.cast_pow,c] using
        conditionalMoment_mean_ge_baseline incident hincident attached q)
    (by
      simp_rw [conditionalFirst_scalarPower]
      rw [independentSignLaw_expect_eq_walsh]
      apply le_trans _ hRB
      simpa only [replicaBound,replicaSeries,Nat.cast_mul,Nat.cast_pow,c] using
        conditionalMoment_second_le_series_selected incident hincident hconnected chosen hchosen attached hattached q)
    (by
      rw [conditionalSecond_scalarPower,independentSignLaw_expect_eq_walsh]
      apply le_trans _ hVB
      have hcount := conditionalMoment_mean_le_series incident hincident hconnected attached (2*q)
      have heq : 2*(2*q)+1=4*q+1 := by omega
      simpa only [fourthBound,replicaSeries,Nat.cast_mul,heq,c] using hcount)
  have hpre : A^2/(8*B) = (1/64 : ℝ) := by
    dsimp [A,B]
    field_simp
    <;> ring
  have hrate : A^4/(128*B*V) = scalarSuccessRate q := by
    dsimp [A,B,V,scalarSuccessRate]
    change (P*N/2)^4/(128*(2*P^2*N^2)*(2*Q*N^2)) = P^2/(8192*Q)
    field_simp
    <;> ring
  have hthreshold : A/4 = (pairingNumber q : ℝ)*(n : ℝ)^(Fintype.card C*q)/8 := by
    dsimp [A,P,N,c]
    ring
  simpa only [hpre,hrate,hthreshold] using h

theorem connected_sample_max_constant_probability (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (hconnected : CrossesEveryCut incident)
    (chosen : D) (hchosen : (incident chosen).Nonempty)
    (attached : Primitive incident n → Prop) [DecidablePred attached]
    (hattached : ∀ a : C → Fin n, attached (primitive incident a chosen))
    (q : ℕ) (hn : 0<n)
    (hsmall : 2*Fintype.card C*q*q ≤ n)
    (hseries : 2*((4*q+1)^(6*Fintype.card C+8)) ≤ n)
    (hsamples : 8192*((16*Real.exp 1)^2)^q ≤ (Fintype.card I : ℝ)) :
    (1/128 : ℝ) ≤ independentSignLaw.expect (fun η =>
        (FiniteLaw.independentProduct (fun _ : I => (independentSignLaw : FiniteLaw (Primitive incident n → Bool)))).prob
          {ε | ∃ i, (pairingNumber q : ℝ)*(n : ℝ)^(Fintype.card C*q)/8 ≤
            scalarPower incident attached q η (ε i)}) := by
  have hr := scalarSuccessRate_lower q
  have hm : 1 ≤ (Fintype.card I : ℝ)*scalarSuccessRate q := by
    have hp : (0 : ℝ)<8192*((16*Real.exp 1)^2)^q := by positivity
    have h1 : 1 ≤ (Fintype.card I : ℝ)/(8192*((16*Real.exp 1)^2)^q) := (le_div_iff₀ hp).mpr (by simpa using hsamples)
    have h2 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ)≤Fintype.card I by positivity)
    simp only [div_eq_mul_inv,one_mul] at h1 h2
    exact h1.trans h2
  have hamp := success_ge_half (scalarSuccessRate q) (scalarSuccessRate_pos q).le
    (scalarSuccessRate_le_one q) (Fintype.card I) hm
  have h := connected_sample_max_normalized (I := I) incident hincident hconnected chosen hchosen
    attached hattached q hn hsmall hseries
  linarith

end
end GraphMatrices.ConnectedScalarMax
