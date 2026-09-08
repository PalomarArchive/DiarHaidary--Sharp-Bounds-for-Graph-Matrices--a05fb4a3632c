import GraphMatrices.RootedComponentPrimitive
import GraphMatrices.OccupationCommutator

/-! Actual rooted scalar pure-creation bounds through exact ghost-coordinate compression. -/
namespace GraphMatrices.RootedScalarCreation
noncomputable section
open OccupationCreation OccupationCreation.Colored GhostEmbedding
open FloatingComponentScalar RootedComponentPrimitive
open scoped Classical BigOperators
set_option synthInstance.maxSize 512
variable {C D E : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] {n : ℕ}

def scalarRealCreator (incident : D → Finset C) (good : Primitive incident n → Prop)
    (f : {p // good p} ↪ E) (allowed : (C → Fin n) → Prop) : Matrix (State E) (State E) ℝ :=
  creation (fun ψ : {ψ : C → Fin n // allowed ψ} => realEdges good f (edges incident ψ.val))

def boundedStateEmbedding {P : Type*} [Fintype P] [DecidableEq P] (K : ℕ) :
    {Ω : State E // Ω.card≤K} ↪ {Ω : State (E⊕P) // Ω.card≤K} :=
  ⟨fun Ω => ⟨stateEmbedding Ω.val,by simpa only [stateEmbedding_card] using Ω.property⟩,
    fun _ _ h => Subtype.ext (stateEmbedding.injective (congrArg Subtype.val h))⟩

theorem scalarRealCreator_slice_eq (incident : D → Finset C) (good : Primitive incident n → Prop)
    (f : {p // good p} ↪ E) (allowed : (C → Fin n) → Prop)
    (hgood : ∀ ψ, allowed ψ → ∀ p∈edges incident ψ, good p) (K : ℕ) :
    slice K (scalarRealCreator incident good f allowed) =
      (slice K (creation (fun ψ : {ψ : C → Fin n // allowed ψ} =>
        (edges incident ψ.val).image (extendEmbedding good f)))).submatrix
          stateEmbedding (boundedStateEmbedding K) := by
  ext target source
  simp only [scalarRealCreator,slice,creation,Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [extendEmbedding_image good f _ (hgood ψ.val ψ.property)]
  exact (creationAtom_real _ target source.val).symm

theorem scalarRealCreator_norm_le [Nonempty C] (incident : D → Finset C)
    (hne : ∀ d, (incident d).Nonempty) (hincident : ∀ x, ∃ d, x∈incident d)
    (hdegree : ∀ d, (incident d).card≤2) (hconnected : CrossesEveryCut incident)
    (good : Primitive incident n → Prop) (f : {p // good p} ↪ E)
    (allowed : (C → Fin n) → Prop) (hgood : ∀ ψ, allowed ψ → ∀ p∈edges incident ψ, good p) (K : ℕ) :
    spectralNorm (slice K (scalarRealCreator incident good f allowed)) ≤
      Real.sqrt (((K+1)*(n^Fintype.card C+(2*Fintype.card C)*n^(Fintype.card C-1)*
        (1+2*K)^(Fintype.card C+1)) : ℕ) : ℝ) := by
  rw [scalarRealCreator_slice_eq incident good f allowed hgood]
  exact (spectralNorm_submatrix_le _ stateEmbedding (boundedStateEmbedding K)).trans
    (connected_creation_norm_le_ambient incident hne hincident hdegree hconnected
      ⟨Subtype.val,Subtype.val_injective⟩ (extendEmbedding good f) K)

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (F : SeparatorFactorization.FloatingComponent G U V S)

abbrev PoolAllowed (χ : Fin n → Option α) (ψ : Interior G U V S F → Fin n) :=
  ∀ x, χ (ψ x)=some (role G U V S F x)

def rootedCreator (χ : Fin n → Option α) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val) : Matrix (State (OffDiagonalModel.EdgeCoordinate n))
      (State (OffDiagonalModel.EdgeCoordinate n)) ℝ :=
  scalarRealCreator (incident G U V S F) (Good G U V S F χ (fun _ => Function.Embedding.refl _))
    (embedding G U V S F χ (fun _ => Function.Embedding.refl _) ρ hρ)
    (PoolAllowed G U V S F χ)

/-- The fully concrete scalar creator estimate for an actual floating graph component,
fixed valid root labels and arbitrary disjoint role pools in Fin n. -/
theorem rootedCreator_norm_le (hno : NoIsolatedInterior G U V)
    (χ : Fin n → Option α) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val) (K : ℕ) :
    spectralNorm (slice K (rootedCreator G U V S F χ ρ hρ)) ≤
      Real.sqrt (((K+1)*(n^Fintype.card (Interior G U V S F)+
        (2*Fintype.card (Interior G U V S F))*n^(Fintype.card (Interior G U V S F)-1)*
          (1+2*K)^(Fintype.card (Interior G U V S F)+1)) : ℕ) : ℝ) := by
  apply scalarRealCreator_norm_le (incident G U V S F)
    (incident_nonempty G U V S F) (incident_covered_of_noIsolated G U V S F hno)
    (incident_degree G U V S F) (incident_connected G U V S F)
  intro ψ hψ p hp
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hp
  exact primitive_good_of_pool_labels G U V S F χ (fun _ => Function.Embedding.refl _) ψ hψ d

end
end GraphMatrices.RootedScalarCreation
