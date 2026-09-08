import GraphMatrices.CriticalRoleCounts
import GraphMatrices.CriticalProductArithmetic
import GraphMatrices.GraphOccupationSchur
import GraphMatrices.UpperLogOrder

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open SeparatorFactorization FloatingComponentScalar
open scoped Classical BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem core_polynomialExponent_nat (G : SimpleGraph α) (U V : Finset α)
    (hcore : BoundaryCore G U V) :
    polynomialExponent G U V = ((Fintype.card α-minimumSeparatorSize G U V : ℕ) : ℝ)/2 := by
  rw [polynomialExponent,isolatedInteriorCount_eq_zero_of_boundaryCore hcore,
    Nat.cast_sub (minimumSeparatorSize_le_card G U V)]
  ring

theorem sideCreatorBound_le_rate (G : SimpleGraph α) (U S : Finset α) (n L T : ℕ)
    (hLT : L≤T)
    (hsmall : 2*(Fintype.card α : ℝ)*(1+2*(T : ℝ))^(Fintype.card α+1)≤n) :
    sideCreatorBound G U S n L ≤ 2*(n : ℝ)^(((sideInterior G U S).card : ℝ)/2) := by
  have hmono : (1+2*(L : ℝ))^(Fintype.card α+1)≤(1+2*(T : ℝ))^(Fintype.card α+1) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 1+2*L≤1+2*T by omega)) _
  have hs := sqrt_occupation_budget_uniform n (sideInterior G U S).card
    (sideVertices G U S).card (Fintype.card α) L (Finset.card_le_univ _) (Finset.card_le_univ _)
    1 (by norm_num) (by norm_num)
    ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans hsmall)
  have htwo : Real.sqrt 2≤(2 : ℝ) := by norm_num
  unfold sideCreatorBound
  push_cast
  simp only [one_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right htwo (by positivity))

def floatingBudget (n c T : ℕ) : ℝ :=
  Real.sqrt (((T : ℝ)+1)*((n : ℝ)^c+2*c*(n : ℝ)^(c-1)*(1+2*(T : ℝ))^(c+1)))

theorem floatingBudget_nonneg (n c T : ℕ) : 0≤floatingBudget n c T := Real.sqrt_nonneg _

theorem floatingBudget_le_rate (n c h T : ℕ) (hc : c≤h)
    (hsmall : 2*(h : ℝ)*(1+2*(T : ℝ))^(h+1)≤n) :
    floatingBudget n c T≤2*Real.sqrt ((T : ℝ)+1)*(n : ℝ)^((c : ℝ)/2) := by
  exact (sqrt_floating_budget_uniform n c h T hc hsmall).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show Real.sqrt 2≤(2 : ℝ) by norm_num) (by positivity))
      (by positivity))

theorem floating_interior_card_le_roles (G : SimpleGraph α) (U V S : Finset α)
    (C : FloatingComponent G U V S) :
    Fintype.card (Interior G U V S C)≤Fintype.card α :=
  Fintype.card_le_of_injective _ (role G U V S C).injective

theorem critical_budget_product_rate (G : SimpleGraph α) (U V S : Finset α)
    (hcore : BoundaryCore G U V) (hS : IsMinimumSeparator G U V S)
    (n L T : ℕ) (hn : 0<n) (hLT : L≤T)
    (hsmall : 2*(Fintype.card α : ℝ)*(1+2*(T : ℝ))^(Fintype.card α+1)≤n) :
    sideCreatorBound G V S n L *
      (∏ C : FloatingComponent G U V S, floatingBudget n (Fintype.card (Interior G U V S C)) T) *
      sideCreatorBound G U S n L ≤
      (2 : ℝ)^(maximumAttachedFloatingCount G U V+2)*
        (n : ℝ)^(polynomialExponent G U V)*((T : ℝ)+1)^(logarithmicExponent G U V) := by
  have hr := sideCreatorBound_le_rate G V S n L T hLT hsmall
  have hl := sideCreatorBound_le_rate G U S n L T hLT hsmall
  have hp := Finset.prod_le_prod
    (fun C (_ : C∈(Finset.univ : Finset (FloatingComponent G U V S))) =>
      floatingBudget_nonneg n (Fintype.card (Interior G U V S C)) T)
    (fun C _ => floatingBudget_le_rate n (Fintype.card (Interior G U V S C))
      (Fintype.card α) T (floating_interior_card_le_roles G U V S C) hsmall)
  have hb := mul_le_mul (mul_le_mul hr hp
    (Finset.prod_nonneg (fun C _ => floatingBudget_nonneg n _ T)) (by positivity)) hl
    (sideCreatorBound_nonneg _ _ _ _ _) (by positivity)
  have he := critical_product_rate_envelope (J := FloatingComponent G U V S)
    (n : ℝ) ((T : ℝ)+1) (Nat.cast_pos.mpr hn)
    (by have ht := Nat.cast_nonneg (α := ℝ) T; linarith)
    (sideInterior G V S).card (sideInterior G U S).card
    (maximumAttachedFloatingCount G U V)
    (fun C => Fintype.card (Interior G U V S C))
    (core_floating_count_le_maximum G U V S hcore hS)
  have hcount := critical_role_count G U V S hS.1
  rw [Nat.add_comm (sideInterior G V S).card (sideInterior G U S).card,hcount,
    ←core_polynomialExponent_eq hcore hS] at he
  exact hb.trans he

theorem noncritical_saved_half_absorbed (G : SimpleGraph α) (U V : Finset α)
    (hcore : BoundaryCore G U V) (F : Finset (Sym2 α))
    (hnon : ¬IsMinimumSeparator G U V (signatureS G U V F))
    (n T : ℕ) (hn : 0<n)
    (herror : (1+2*(T : ℝ))^Fintype.card α≤Real.sqrt (n : ℝ)) :
    (n : ℝ)^(((Fintype.card α-minimumSeparatorSize G U V-1 : ℕ) : ℝ)/2)*
      (1+2*(T : ℝ))^Fintype.card α ≤ (n : ℝ)^(polynomialExponent G U V) := by
  have hNI := boundaryCore_noIsolatedInterior hcore
  have hcard := signature_card_bound hNI F
  have hne : (signatureR G V F).card+(signatureZ G U F).card ≠
      Fintype.card α-minimumSeparatorSize G U V :=
    fun he => hnon ((signature_critical_iff hNI F).mp he)
  have hd : 0<Fintype.card α-minimumSeparatorSize G U V := by omega
  have hm := mul_le_mul_of_nonneg_left herror
    (show 0≤(n : ℝ)^(((Fintype.card α-minimumSeparatorSize G U V-1 : ℕ) : ℝ)/2) by positivity)
  rw [Real.sqrt_eq_rpow,←Real.rpow_add (Nat.cast_pos.mpr hn)] at hm
  have he : ((Fintype.card α-minimumSeparatorSize G U V-1 : ℕ) : ℝ)/2+1/2 =
      ((Fintype.card α-minimumSeparatorSize G U V : ℕ) : ℝ)/2 := by
    rw [Nat.cast_sub (by omega : 1≤Fintype.card α-minimumSeparatorSize G U V)]
    norm_num
    ring
  rw [he,←core_polynomialExponent_nat G U V hcore] at hm
  exact hm

theorem grade_rate_le_log_rate (n T b : ℕ) (f g D L : ℝ)
    (hD : 0≤D) (hL : 0≤L) (hg : 0≤g) (hgrade : (T : ℝ)+1≤D*L) :
    (2 : ℝ)^(b+2)*(n : ℝ)^f*((T : ℝ)+1)^g ≤
      ((2 : ℝ)^(b+2)*D^g)*((n : ℝ)^f*L^g) := by
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ)≤T+1) hgrade hg
  rw [Real.mul_rpow hD hL] at h
  calc
    _ ≤ (2 : ℝ)^(b+2)*(n : ℝ)^f*(D^g*L^g) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end
end GraphMatrices.GraphCriticalPatterns
