import GraphMatrices.GraphVacuumBounds
import GraphMatrices.LogMomentExtraction

namespace GraphMatrices.Walsh

noncomputable section
open scoped BigOperators
variable {E I J L : Type*} [Fintype E] [DecidableEq E]
  [Fintype I] [Fintype J] [Fintype L] [DecidableEq I] [DecidableEq J]

theorem norm_moment_le_cutoff_lift (c : L → Matrix I J ℝ)
    (edges : L → Finset E) (d K q : ℕ) (hq : 0<q)
    (hd : ∀ l, (edges l).card≤d) (hK : (2*q)*(2*d)≤K) :
    independentSignLaw.expect (fun σ =>
      (spectralNorm (∑ l, character (edges l) σ • c l))^(4*q)) ≤
      (Fintype.card I : ℝ)*(spectralNorm (maskMatrix
        ((weightedONBasis (E := E)).rectangularMulOp
          (fun σ => ∑ l, character (edges l) σ • c l))
        (fun i => i.2.card≤K) (fun j => j.2.card≤K+d)))^(4*q) := by
  have htrace := independentSignLaw.expect_mono (fun σ =>
    spectralNorm_four_mul_pow_le_gramTrace (∑ l, character (edges l) σ • c l) q hq)
  have hlift := expected_gram_trace_le_cutoff_lift c edges d K (2*q) hd hK
  have he : 2*(2*q)=4*q := by omega
  rw [he] at hlift
  exact htrace.trans hlift

theorem lpSize_upper_from_cutoff_lift (c : L → Matrix I J ℝ)
    (edges : L → Finset E) (d K q n r : ℕ) (hq : 0<q) (hn : 0<n)
    (hd : ∀ l, (edges l).card≤d) (hK : (2*q)*(2*d)≤K)
    (hdim : Fintype.card I≤n^r) (hlog : Real.log (n : ℝ)≤4*q)
    (B p : ℝ) (hB : 0≤B) (hp : 0<p) (hpk : p≤4*q)
    (hbound : spectralNorm (maskMatrix
      ((weightedONBasis (E := E)).rectangularMulOp
        (fun σ => ∑ l, character (edges l) σ • c l))
      (fun i => i.2.card≤K) (fun j => j.2.card≤K+d)) ≤ B) :
    independentSignLaw.lpSize (fun σ =>
      spectralNorm (∑ l, character (edges l) σ • c l)) p ≤ Real.exp r*B := by
  apply FiniteLaw.lpSize_upper_of_log_moment independentSignLaw _
    (fun _ => spectralNorm_nonneg _) n r (4*q) hn (by omega)
    (by exact_mod_cast hlog) B p hB hp (by exact_mod_cast hpk)
  have h := norm_moment_le_cutoff_lift c edges d K q hq hd hK
  have hdimR : (Fintype.card I : ℝ)≤(n : ℝ)^r := by exact_mod_cast hdim
  exact h.trans (mul_le_mul hdimR
    (pow_le_pow_left₀ (spectralNorm_nonneg _) hbound _)
    (pow_nonneg (spectralNorm_nonneg _) _) (by positivity))

end
end GraphMatrices.Walsh
