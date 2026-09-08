import GraphMatrices.UnrootedScalarMoments
import GraphMatrices.SecondFourthLp
import GraphMatrices.MomentRootBounds

namespace GraphMatrices.UnrootedScalarMoments

noncomputable section
open OccupationCreation.Colored ConnectedScalarMoments ColoredScalarExpectation
variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def fixedMomentConstant (c q : ℕ) : ℝ := (c*q+1)*(2*q)^(2*q*c)

theorem fixedMomentConstant_pos (c q : ℕ) (hq : 0<q) :
    0<fixedMomentConstant c q := by unfold fixedMomentConstant; positivity

theorem scalar_abs_second_exact (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d) (n : ℕ) :
    independentSignLaw.expect (fun σ => |connectedScalar n incident σ|^2) =
      (n : ℝ)^Fintype.card C := by
  simp_rw [sq_abs]
  rw [independentSignLaw_expect_eq_walsh]
  exact scalar_second_exact incident hcover

theorem scalar_abs_moment_bound (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d)
    (n q : ℕ) (hn : 0<n) :
    independentSignLaw.expect (fun σ => |connectedScalar n incident σ|^(2*q)) ≤
      fixedMomentConstant (Fintype.card C) q*
        ((n : ℝ)^((Fintype.card C : ℝ)/2))^(2*q) := by
  have he (σ : Primitive incident n → Bool) :
      |connectedScalar n incident σ|^(2*q) = connectedScalar n incident σ^(2*q) := by
    rw [pow_mul,pow_mul,sq_abs]
  simp_rw [he]
  rw [independentSignLaw_expect_eq_walsh,half_power_even_power _ (by positivity)]
  simpa only [fixedMomentConstant,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat] using scalar_moment_coarse incident hcover hn q

theorem scalar_lp_upper (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d)
    (n q : ℕ) (hn : 0<n) (hq : 0<q) (p : ℝ) (hp : 0<p) (hqp : p≤2*q) :
    independentSignLaw.lpSize (fun σ => |connectedScalar n incident σ|) p ≤
      (fixedMomentConstant (Fintype.card C) q)^(1/((2*q : ℕ) : ℝ))*
        (n : ℝ)^((Fintype.card C : ℝ)/2) := by
  exact FiniteLaw.lpSize_upper_of_nat_moment_of_le independentSignLaw _
    (fun _ => abs_nonneg _) (2*q) (by omega) (fixedMomentConstant (Fintype.card C) q)
    ((n : ℝ)^((Fintype.card C : ℝ)/2)) p
    (fixedMomentConstant_pos _ _ hq).le (by positivity) hp (by exact_mod_cast hqp)
    (scalar_abs_moment_bound incident hcover n q hn)

theorem scalar_lp_lower (incident : D → Finset C) (hcover : ∀x,∃d,x∈incident d)
    (n : ℕ) (hn : 0<n) (p : ℝ) (hp : 0<p) :
    (Real.sqrt (1/2 : ℝ)*(1/(4*fixedMomentConstant (Fintype.card C) 2))^(1/p))*
      (n : ℝ)^((Fintype.card C : ℝ)/2) ≤
        independentSignLaw.lpSize (fun σ => |connectedScalar n incident σ|) p := by
  have hT : 0<(n : ℝ)^((Fintype.card C : ℝ)/2) := by positivity
  have hs := scalar_abs_second_exact incident hcover n
  have hm := scalar_abs_moment_bound incident hcover n 2 hn
  have hsq : ((n : ℝ)^((Fintype.card C : ℝ)/2))^2=(n : ℝ)^Fintype.card C := by
    simpa using half_power_even_power (n : ℝ) (by positivity) (Fintype.card C) 1
  have h := FiniteLaw.lpSize_lower_of_second_fourth independentSignLaw _
    (fun _ => abs_nonneg _) hp (α := 1) (β := fixedMomentConstant (Fintype.card C) 2)
    (by norm_num) (fixedMomentConstant_pos _ 2 (by norm_num)) hT
    (by rw [one_mul,hsq,hs]) hm
  simpa only [one_pow] using h

end
end GraphMatrices.UnrootedScalarMoments
