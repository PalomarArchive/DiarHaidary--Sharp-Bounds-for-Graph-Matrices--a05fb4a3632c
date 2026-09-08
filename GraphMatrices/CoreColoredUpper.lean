import GraphMatrices.CriticalPatternUpper
import GraphMatrices.CoreUpperRates
import GraphMatrices.ColoredVacuumUpper
import GraphMatrices.GlobalUpperAssembly

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open Filter LogarithmicOrders SeparatorFactorization ColorProjectionNorm OffDiagonalModel
open scoped Classical BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] {n r s : ℕ}

theorem connectedCreatorBudget_eq_floatingBudget (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) (n T : ℕ) :
    connectedCreatorBudget G U V S C n T =
      floatingBudget n (Fintype.card (FloatingComponentScalar.Interior G U V S C)) T := by
  simp only [connectedCreatorBudget,floatingBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one]

theorem core_pattern_cutoff_log_rate (G : SimpleGraph α) (U V : Finset α)
    (hcore : BoundaryCore G U V) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (χ : Fin n → Option α) (F : Finset (Sym2 α)) (Kout Kin T : ℕ) (D : ℝ)
    (hn : 0<n) (hT : Kin+(2*Fintype.card α+3)*shapeEdgeCount G=T)
    (hKout : Kout≤T) (hD : 1≤D) (hlog : 1≤logSize n)
    (hsmall : 2*(Fintype.card α : ℝ)*(1+2*(T : ℝ))^(Fintype.card α+1)≤n)
    (herror : (1+2*(T : ℝ))^Fintype.card α≤Real.sqrt (n : ℝ))
    (hgrade : (T : ℝ)+1≤D*logSize n) :
    spectralNorm (maskMatrix (poolPatternOperator G left right χ F)
      (fun x => x.2.card≤Kout) (fun x => x.2.card≤Kin)) ≤
      ((2 : ℝ)^(maximumAttachedFloatingCount G U V+2)*D^(logarithmicExponent G U V))*
        ((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by
  have hNI := boundaryCore_noIsolatedInterior hcore
  have hg := logarithmicExponent_nonneg G U V
  by_cases hS : IsMinimumSeparator G U V (signatureS G U V F)
  · have hb := critical_pattern_cutoff_bound_uniform G U V F hNI hS left right hl hr hUl hVr χ Kout Kin
    rw [hT] at hb
    unfold criticalCreatorBudget floatingCreatorBudget at hb
    simp_rw [connectedCreatorBudget_eq_floatingBudget] at hb
    have hLT : Kin+(Fintype.card α+2)*shapeEdgeCount G≤T := by
      rw [←hT]
      have hh : Fintype.card α+2≤2*Fintype.card α+3 := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _
    have hb' := critical_budget_product_rate G U V (signatureS G U V F) hcore hS n
      (Kin+(Fintype.card α+2)*shapeEdgeCount G) T hn hLT hsmall
    exact (hb.trans hb').trans (grade_rate_le_log_rate n T (maximumAttachedFloatingCount G U V)
      (polynomialExponent G U V) (logarithmicExponent G U V) D (logSize n)
      (by linarith) (by linarith) hg hgrade)
  · have hb := masked_noncritical_pattern_norm G U V hNI left right hUl hVr χ F hS hn
      Kout Kin T hKout (by omega)
    have hnrate := hb.trans (noncritical_saved_half_absorbed G U V hcore F hS n T hn herror)
    have hLg : 1≤(logSize n)^(logarithmicExponent G U V) := Real.one_le_rpow hlog hg
    have hDg : 1≤D^(logarithmicExponent G U V) := Real.one_le_rpow hD hg
    have hc : 1≤(2 : ℝ)^(maximumAttachedFloatingCount G U V+2)*D^(logarithmicExponent G U V) := by
      have hpow : 1≤(2 : ℝ)^(maximumAttachedFloatingCount G U V+2) := one_le_pow₀ (by norm_num)
      nlinarith
    calc
      _ ≤ (n : ℝ)^(polynomialExponent G U V) := hnrate
      _ ≤ (n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V) :=
        le_mul_of_one_le_right (by positivity) hLg
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hc

theorem core_colored_moment_upper (G : SimpleGraph α) (U V : Finset α)
    (hcore : BoundaryCore G U V) (left : Fin r ↪ α) (right : Fin s ↪ α)
    (hl : ∀i,left i∈U) (hr : ∀j,right j∈V)
    (hUl : ∀x∈U,∃i,left i=x) (hVr : ∀x∈V,∃j,right j=x)
    (p : ℝ) (hp : 0<p) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,∀χ : Fin n → Option α,
      independentSignLaw.lpSize (fun σ : EdgeCoordinate n → Bool =>
        spectralNorm (poolSignGraphMatrix G left right χ σ)) p ≤
      C*((n : ℝ)^(polynomialExponent G U V)*(logSize n)^(logarithmicExponent G U V)) := by
  let A := 4*shapeEdgeCount G
  let B := (2*Fintype.card α+4)*shapeEdgeCount G
  let D : ℝ := (2*A+B+1 : ℕ)
  let C : ℝ := (2 : ℝ)^(maximumAttachedFloatingCount G U V+2)*D^(logarithmicExponent G U V)
  have hD : 1≤D := by dsimp [D]; exact_mod_cast (show 1≤2*A+B+1 by omega)
  have hC : 0<C := by dsimp [C]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨Real.exp s*(2 : ℝ)^shapeEdgeCount G*C,by positivity,?_⟩
  filter_upwards [eventually_upper_grade_conditions A B (Fintype.card α) p] with n hn
  rcases hn with ⟨hn,hq,hlog,hlogn,hpq,hsmall,herror,hgrade⟩
  intro χ
  let q := upperOrder 1 n
  let K := 4*shapeEdgeCount G*q
  let T := upperGrade A B n
  have hT : (K+shapeEdgeCount G)+(2*Fintype.card α+3)*shapeEdgeCount G=T := by
    dsimp [K,T,upperGrade,A,B,q]
    ring
  have hKT : K≤T := by omega
  have hpat (F : Finset G.edgeSet) := core_pattern_cutoff_log_rate G U V hcore left right
    hl hr hUl hVr χ (patternCode G F) K (K+shapeEdgeCount G) T D hn hT hKT hD hlog hsmall herror hgrade
  have hsum := (colored_lift_cutoff_norm_le_sum_patterns G left right χ K (K+shapeEdgeCount G)).trans
    (Finset.sum_le_sum (fun F _ => hpat F))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pattern_index_card,Nat.cast_pow,Nat.cast_ofNat] at hsum
  have hK : (2*q)*(2*shapeEdgeCount G)≤K := by dsimp [K]; nlinarith
  have hmain := colored_lpSize_upper_from_cutoff G left right χ K q hq hn hK hlogn
    ((2 : ℝ)^shapeEdgeCount G*(C*((n : ℝ)^(polynomialExponent G U V)*
      (logSize n)^(logarithmicExponent G U V)))) p (by positivity) hp hpq hsum
  convert hmain using 1 <;> ring

end
end GraphMatrices.GraphCriticalPatterns

namespace GraphMatrices.GlobalUpperAssembly
theorem core_colored_upper_unconditional : CoreColoredUpperStatement := by
  intro α _ _ G U V r s left right hcore hl hUl hr hVr p hp
  exact GraphCriticalPatterns.core_colored_moment_upper G U V hcore left right hl hr hUl hVr p hp
end GraphMatrices.GlobalUpperAssembly
