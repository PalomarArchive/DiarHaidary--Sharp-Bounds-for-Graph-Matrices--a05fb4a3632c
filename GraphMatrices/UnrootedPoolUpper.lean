import GraphMatrices.UnrootedPoolScalar
import GraphMatrices.UnrootedScalarLp

/-! Rootless scalar upper moments for arbitrary disjoint role pools. -/
namespace GraphMatrices.UnrootedPoolScalar
noncomputable section
open OccupationCreation.Colored BoundaryCreation GhostEmbedding ConnectedMomentCounting
open ColoredScalarExpectation ColorProjectionNorm OffDiagonalModel
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {P E I : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I]

theorem mem_realEdges_iff (good : P → Prop) (f : {p // good p} ↪ E)
    (A : Finset P) (p : P) (hp : good p) :
    f ⟨p,hp⟩∈realEdges good f A ↔ p∈A := by
  constructor
  · intro h
    obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp h
    have hq' := f.injective hqe
    have hval : q.val=p := congrArg Subtype.val hq'
    rw [←hval]
    exact Finset.mem_subtype.mp hq
  · intro h
    exact Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_subtype.mpr h,rfl⟩

theorem even_primitives_of_real (good : P → Prop) (f : {p // good p} ↪ E)
    (A : I → Finset P) (hgood : ∀i,∀p∈A i,good p)
    (heven : ∀e,Even (Finset.univ.filter (fun i => e∈realEdges good f (A i))).card) :
    ∀p,Even (Finset.univ.filter (fun i => p∈A i)).card := by
  intro p
  by_cases hp : good p
  · have h := heven (f ⟨p,hp⟩)
    simpa only [mem_realEdges_iff good f _ p hp] using h
  · have hnone : ∀i,p∉A i := fun i hi => hp (hgood i p hi)
    simp [hnone]

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ} (G : SimpleGraph C)

def realSignatures (χ : Fin n → Option C) (φ : {φ : C → Fin n // PoolColored χ φ}) : Finset (EdgeCoordinate n) :=
  realEdges (PoolPrimitive.Good G χ) (PoolPrimitive.embedding G χ) (edges (graphIncident G) φ.val)

theorem poolScalar_eq_realScalar (χ : Fin n → Option C) (σ : EdgeCoordinate n → Bool) :
    poolScalar G χ σ=scalar (realSignatures G χ) σ := by
  unfold poolScalar
  rw [sum_valid_eq]
  unfold scalar
  apply Finset.sum_congr rfl
  intro φ _
  rw [GraphWalshTransitions.shapeMonomial_eq_character G φ.val
    (ColoredSecondMoment.poolColored_injective χ φ.val φ.property)]
  unfold realSignatures
  rw [PoolPrimitive.realEdges_eq_assignmentEdges G χ φ.val φ.property]

theorem poolScalar_moment_le_canonical (χ : Fin n → Option C) (q : ℕ) :
    Walsh.expectation (fun σ => poolScalar G χ σ^(2*q)) ≤
      Walsh.expectation (fun τ => connectedScalar n (graphIncident G) τ^(2*q)) := by
  simp_rw [poolScalar_eq_realScalar G χ]
  rw [scalar_moment_eq_card,connectedScalar_moment_eq_card]
  apply Nat.cast_le.mpr
  let Actual := {φ : Fin (2*q) → {φ : C → Fin n // PoolColored χ φ} //
    ∀e,Even (Finset.univ.filter (fun i => e∈realSignatures G χ (φ i))).card}
  let Canonical := {φ : Fin (2*q) → C → Fin n // EvenEdges (graphIncident G) φ}
  let f : Actual → Canonical := fun a => ⟨fun i => (a.val i).val,
    even_primitives_of_real (PoolPrimitive.Good G χ) (PoolPrimitive.embedding G χ)
      (fun i => edges (graphIncident G) (a.val i).val)
      (fun i => PoolPrimitive.poolAllowed_edges_good G χ (a.val i).val (a.val i).property) a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  convert! Fintype.card_le_of_injective f hf using 1

theorem poolScalar_abs_moment_bound (hcover : ∀x,∃d,x∈graphIncident G d)
    (χ : Fin n → Option C) (hn : 0<n) (q : ℕ) :
    independentSignLaw.expect (fun σ => |poolScalar G χ σ|^(2*q)) ≤
      UnrootedScalarMoments.fixedMomentConstant (Fintype.card C) q*
        ((n : ℝ)^((Fintype.card C : ℝ)/2))^(2*q) := by
  have he (x : ℝ) : |x|^(2*q)=x^(2*q) := by rw [pow_mul,pow_mul,sq_abs]
  have h := poolScalar_moment_le_canonical G χ q
  have hm := UnrootedScalarMoments.scalar_abs_moment_bound (graphIncident G) hcover n q hn
  rw [independentSignLaw_expect_eq_walsh] at hm ⊢
  simp only [he] at hm ⊢
  exact h.trans hm

theorem poolScalar_lp_upper (hcover : ∀x,∃d,x∈graphIncident G d)
    (χ : Fin n → Option C) (hn : 0<n) (q : ℕ) (hq : 0<q) (p : ℝ) (hp : 0<p) (hqp : p≤2*q) :
    independentSignLaw.lpSize (fun σ => |poolScalar G χ σ|) p ≤
      UnrootedScalarMoments.fixedMomentConstant (Fintype.card C) q ^ (1/((2*q : ℕ) : ℝ))*
        (n : ℝ)^((Fintype.card C : ℝ)/2) := by
  exact FiniteLaw.lpSize_upper_of_nat_moment_of_le independentSignLaw _
    (fun _ => abs_nonneg _) (2*q) (by omega) (UnrootedScalarMoments.fixedMomentConstant (Fintype.card C) q)
    ((n : ℝ)^((Fintype.card C : ℝ)/2)) p
    (UnrootedScalarMoments.fixedMomentConstant_pos _ _ hq).le (by positivity) hp (by exact_mod_cast hqp)
    (poolScalar_abs_moment_bound G hcover χ hn q)

end
end GraphMatrices.UnrootedPoolScalar
