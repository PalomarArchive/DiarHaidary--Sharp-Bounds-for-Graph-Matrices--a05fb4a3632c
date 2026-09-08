import GraphMatrices.GraphOccupationFactorization

/-! Actual assignment counting from occupied-edge endpoints and a fixed boundary tuple. -/

namespace GraphMatrices.GraphPatternAssignmentCount
noncomputable section
open SeparatorFactorization GraphCriticalPatterns ColorProjectionNorm OffDiagonalModel OccupationCreation
open scoped Classical BigOperators
set_option synthInstance.maxSize 512

variable {α : Type*} [Fintype α] [DecidableEq α] {n r : ℕ}

def endpointSupport (Ω : State (EdgeCoordinate n)) : Finset (Fin n) :=
  Ω.biUnion (fun e => e.val.toFinset)

theorem endpointSupport_card (Ω : State (EdgeCoordinate n)) :
    (endpointSupport Ω).card≤2*Ω.card := by
  calc
    _ ≤ ∑e∈Ω,e.val.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑_e∈Ω,2 := Finset.sum_le_sum (fun e _ =>
      le_of_eq (Sym2.card_toFinset_of_not_isDiag e.val e.property))
    _ = _ := by simp; omega

def boundaryChoice (left : Fin r ↪ α) (row : Fin r → Fin n) (x : α) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃j,left j=x ∧ row j=i)

theorem boundaryChoice_card (left : Fin r ↪ α) (row : Fin r → Fin n) (x : α) :
    (boundaryChoice left row x).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,ha,hai⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨b,hb,hbj⟩ := (Finset.mem_filter.mp hj).2
  have hab : a=b := left.injective (ha.trans hb.symm)
  exact hai.symm.trans (hab ▸ hbj)

def admissibleAssignments (G : SimpleGraph α) (left : Fin r ↪ α)
    (χ : Fin n → Option α) (F : Finset (Sym2 α)) (row : Fin r → Fin n) (Ω : State (EdgeCoordinate n)) :
    Finset (PoolAssignment χ) :=
  Finset.univ.filter (fun φ => (∀i,φ.val (left i)=row i) ∧
    actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) ⊆ Ω)

def labelChoices (G : SimpleGraph α) (U : Finset α) (left : Fin r ↪ α)
    (F : Finset (Sym2 α)) (row : Fin r → Fin n) (Ω : State (EdgeCoordinate n)) (x : α) : Finset (Fin n) :=
  if x∈signatureZ G U F then Finset.univ else boundaryChoice left row x ∪ endpointSupport Ω

theorem occupied_endpoint_mem (G : SimpleGraph α) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (φ : PoolAssignment χ) (Ω : State (EdgeCoordinate n))
    (ho : actualEdges G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) (abstractPattern G F) ⊆ Ω)
    (x y : α) (hxy : G.Adj x y) (hF : s(x,y)∈F) : φ.val x∈endpointSupport Ω := by
  let d : G.edgeSet := ⟨s(x,y),hxy⟩
  let e := embeddingEdge G φ.val (PoolPrimitive.poolAllowed_injective χ φ.val φ.property) d
  have hd : d∈abstractPattern G F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩
  have he : e∈Ω := ho (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
  apply Finset.mem_biUnion.mpr
  refine ⟨e,he,?_⟩
  change φ.val x∈(s(φ.val x,φ.val y)).toFinset
  simp

theorem admissible_mem_choices (G : SimpleGraph α) (U : Finset α) (left : Fin r ↪ α)
    (hcover : ∀x∈U,∃i,left i=x) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (row : Fin r → Fin n) (Ω : State (EdgeCoordinate n))
    (φ : PoolAssignment χ) (hφ : φ∈admissibleAssignments G left χ F row Ω) (x : α) :
    φ.val x∈labelChoices G U left F row Ω x := by
  have ha := (Finset.mem_filter.mp hφ).2
  unfold labelChoices
  split_ifs with hxZ
  · exact Finset.mem_univ _
  · by_cases hxU : x∈U
    · obtain ⟨i,hi⟩ := hcover x hxU
      apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,by simpa [hi] using (ha.1 i).symm⟩
    · have he : ∃y,G.Adj x y ∧ s(x,y)∈F := by
        by_contra! h
        exact hxZ ((mem_signatureZ G U F x).mpr ⟨hxU,h⟩)
      obtain ⟨y,hxy,hF⟩ := he
      exact Finset.mem_union_right _ (occupied_endpoint_mem G χ F φ Ω ha.2 x y hxy hF)

theorem labelChoices_card_le (G : SimpleGraph α) (U : Finset α) (left : Fin r ↪ α)
    (F : Finset (Sym2 α)) (row : Fin r → Fin n) (Ω : State (EdgeCoordinate n)) (x : α) :
    (labelChoices G U left F row Ω x).card ≤ if x∈signatureZ G U F then n else 1+2*Ω.card := by
  unfold labelChoices
  split_ifs
  · simp
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (boundaryChoice_card left row x) (endpointSupport_card Ω))

/-- Every nonfree role is either prescribed by the boundary tuple or labels an
endpoint of an actually occupied primitive edge. -/
theorem admissibleAssignments_card_le (G : SimpleGraph α) (U : Finset α) (left : Fin r ↪ α)
    (hcover : ∀x∈U,∃i,left i=x) (χ : Fin n → Option α) (F : Finset (Sym2 α))
    (row : Fin r → Fin n) (Ω : State (EdgeCoordinate n)) :
    (admissibleAssignments G left χ F row Ω).card ≤
      n^(signatureZ G U F).card*(1+2*Ω.card)^Fintype.card α := by
  have hinj : Function.Injective (fun φ : PoolAssignment χ => φ.val) := Subtype.val_injective
  have hsub : (admissibleAssignments G left χ F row Ω).image (fun φ => φ.val) ⊆
      Fintype.piFinset (labelChoices G U left F row Ω) := by
    intro φ hφ
    obtain ⟨ψ,hψ,rfl⟩ := Finset.mem_image.mp hφ
    exact Fintype.mem_piFinset.mpr (admissible_mem_choices G U left hcover χ F row Ω ψ hψ)
  calc
    _ = ((admissibleAssignments G left χ F row Ω).image (fun φ => φ.val)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Fintype.piFinset (labelChoices G U left F row Ω)).card := Finset.card_le_card hsub
    _ = ∏x,(labelChoices G U left F row Ω x).card := Fintype.card_piFinset _
    _ ≤ ∏x : α,if x∈signatureZ G U F then n else 1+2*Ω.card :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => labelChoices_card_le G U left F row Ω x)
    _ = n^(signatureZ G U F).card*(1+2*Ω.card)^((Finset.univ.filter (fun x => x∉signatureZ G U F)).card) := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Finset.card_le_univ _))

end
end GraphMatrices.GraphPatternAssignmentCount
