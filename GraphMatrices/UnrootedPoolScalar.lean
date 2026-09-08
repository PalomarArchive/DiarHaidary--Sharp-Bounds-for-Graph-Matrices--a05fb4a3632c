import GraphMatrices.UnrootedScalarMoments
import GraphMatrices.EqualRolePools
import GraphMatrices.PoolPrimitive
import GraphMatrices.IndependentSignPullback

/-! Actual rootless colored fields and canonical primitive coordinates. -/
namespace GraphMatrices.UnrootedPoolScalar
noncomputable section
open OccupationCreation.Colored BoundaryCreation SeparatorFactorization
open ColoredScalarExpectation ColorProjectionNorm OffDiagonalModel
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512
variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {m n : ℕ}

def relabelPrimitive (incident : D → Finset C) (l : C → (Fin m ↪ Fin n)) :
    Primitive incident m ↪ Primitive incident n where
  toFun p := ⟨p.1,fun x => l x.val (p.2 x)⟩
  inj' := by
    rintro ⟨d,a⟩ ⟨e,b⟩ h
    have hde : d=e := congrArg Sigma.fst h
    subst e
    have hab := eq_of_heq (Sigma.mk.inj h).2
    congr 1
    funext x
    exact (l x.val).injective (congrFun hab x)

@[simp] theorem relabelPrimitive_primitive (incident : D → Finset C) (l : C → (Fin m ↪ Fin n))
    (ψ : C → Fin m) (d : D) :
    relabelPrimitive incident l (primitive incident ψ d)=primitive incident (fun x => l x (ψ x)) d := rfl

variable (G : SimpleGraph C)

def poolLabelMaps (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m) : C → (Fin m ↪ Fin n) :=
  fun x => ⟨poolLabel χ hm x,poolLabel_injective χ hm x⟩

def poolEmbedding (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m) :
    Primitive (graphIncident G) m ↪ EdgeCoordinate n :=
  (⟨fun p => ⟨relabelPrimitive (graphIncident G) (poolLabelMaps χ hm) p,
      fun x => poolLabel_color χ hm x.val (p.2 x)⟩,
    fun _ _ h => (relabelPrimitive (graphIncident G) (poolLabelMaps χ hm)).injective
      (congrArg Subtype.val h)⟩ : Primitive (graphIncident G) m ↪ {p // PoolPrimitive.Good G χ p}).trans
        (PoolPrimitive.embedding G χ)

theorem poolEmbedding_primitive_val (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m)
    (ψ : C → Fin m) (d : G.edgeSet) :
    (poolEmbedding G χ hm (primitive (graphIncident G) ψ d)).val =
      d.val.map (fun x => poolLabel χ hm x (ψ x)) :=
  PoolPrimitive.embedding_primitive G χ (fun x => poolLabel χ hm x (ψ x))
    (fun x => poolLabel_color χ hm x (ψ x)) d

def poolScalar (χ : Fin n → Option C) (σ : EdgeCoordinate n → Bool) : ℝ :=
  ∑φ : C → Fin n, if PoolColored χ φ then
    shapeMonomial G (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric φ else 0

theorem sum_valid_eq {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] (f : A → ℝ) :
    (∑a,if p a then f a else 0)=∑a : {a // p a},f a.val := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem pool_monomial_eq_character (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m)
    (ψ : C → Fin m) (σ : EdgeCoordinate n → Bool) :
    shapeMonomial G (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric
        (fun x => poolLabel χ hm x (ψ x)) =
      Walsh.character (edges (graphIncident G) ψ) (fun p => σ (poolEmbedding G χ hm p)) := by
  have hc : PoolColored χ (fun x => poolLabel χ hm x (ψ x)) := fun x => poolLabel_color χ hm x (ψ x)
  rw [shapeMonomial_offDiagonal_eq _ _ (ColoredSecondMoment.poolColored_injective χ _ hc)]
  rw [Walsh.character_eq_prod,edges,Finset.prod_image (primitive_injective (graphIncident G) ψ).injOn]
  apply Finset.prod_congr rfl
  intro d _
  congr 2
  apply Subtype.ext
  exact (poolEmbedding_primitive_val G χ hm ψ d).symm

set_option maxHeartbeats 400000 in
theorem poolScalar_eq_scalar (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m)
    (σ : EdgeCoordinate n → Bool) :
    poolScalar G χ σ = connectedScalar m (graphIncident G) (fun p => σ (poolEmbedding G χ hm p)) := by
  unfold poolScalar
  rw [sum_valid_eq]
  unfold connectedScalar scalar
  apply Finset.sum_bij (fun φ _ => (roleAssignmentEquiv id χ hm).symm φ)
  · intro _ _; simp only [Finset.mem_univ]
  · intro _ _ _ _ h; exact (roleAssignmentEquiv id χ hm).symm.injective h
  · intro ψ _
    refine ⟨roleAssignmentEquiv id χ hm ψ,?_,?_⟩
    · exact @Finset.mem_univ {φ : C → Fin n // PoolColored χ φ}
        (@Subtype.fintype _ (PoolColored χ) (fun φ => Classical.propDecidable _) _) _
    · exact Equiv.symm_apply_apply _ _
  · intro φ _
    let ψ := (roleAssignmentEquiv id χ hm).symm φ
    have hφ : φ=roleAssignmentEquiv id χ hm ψ := (Equiv.apply_symm_apply _ φ).symm
    rw [hφ]
    simp only [Equiv.symm_apply_apply]
    exact pool_monomial_eq_character G χ hm ψ σ

/-- The full actual rootless field has exactly the canonical scalar distribution. -/
theorem poolScalar_expect (χ : Fin n → Option C) (hm : ∀x,ColoredSecondMoment.poolSize χ x=m)
    (f : ℝ → ℝ) :
    independentSignLaw.expect (fun σ => f (poolScalar G χ σ)) =
      independentSignLaw.expect (fun τ => f (connectedScalar m (graphIncident G) τ)) := by
  simp_rw [poolScalar_eq_scalar G χ hm]
  convert! independentSignLaw_expect_pullback (poolEmbedding G χ hm)
    (fun τ => f (connectedScalar m (graphIncident G) τ)) using 1 <;> congr!

end
end GraphMatrices.UnrootedPoolScalar


