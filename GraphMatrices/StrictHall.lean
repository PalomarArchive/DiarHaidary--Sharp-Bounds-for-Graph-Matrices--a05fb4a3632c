import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
The minimum-cover combinatorics used in report 26.
This module does not prove the graph-matrix spectral asymptotics.
-/
namespace GraphMatrices
namespace Bipartite

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

noncomputable def neighbors (E : α → β → Prop) (S : Finset α) : Finset β := by
  classical
  exact Finset.univ.filter (fun v => ∃ u ∈ S, E u v)

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_neighbors (E : α → β → Prop) (S : Finset α) (v : β) :
    v ∈ neighbors E S ↔ ∃ u ∈ S, E u v := by
  classical
  simp [neighbors]

def StrictHall (E : α → β → Prop) : Prop :=
  ∀ S : Finset α, S.Nonempty → S ≠ Finset.univ → S.card < (neighbors E S).card

def IsVertexCover (E : α → β → Prop) (L : Finset α) (R : Finset β) : Prop :=
  ∀ u v, E u v → u ∈ L ∨ v ∈ R

theorem uncovered_neighbors_subset {E : α → β → Prop}
    {L : Finset α} {R : Finset β} (hcover : IsVertexCover E L R) :
    neighbors E (Finset.univ \ L) ⊆ R := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := (mem_neighbors E _ v).mp hv
  exact (hcover u v huv).resolve_left (Finset.mem_sdiff.mp hu).2

/-- Every cover selecting some but not all left vertices is strictly larger than a boundary. -/
theorem mixed_cover_card_gt {E : α → β → Prop}
    (hHall : StrictHall E) {L : Finset α} {R : Finset β}
    (hcover : IsVertexCover E L R) (hL : L.Nonempty) (hLproper : L ≠ Finset.univ) :
    Fintype.card α < L.card + R.card := by
  classical
  have hcomp : (Finset.univ \ L).Nonempty := by
    by_contra h
    apply hLproper
    apply Finset.eq_univ_of_forall
    intro u
    by_contra hu
    exact h ⟨u, by simp [hu]⟩
  have hcompproper : Finset.univ \ L ≠ (Finset.univ : Finset α) := by
    obtain ⟨u, hu⟩ := hL
    intro heq
    have := (Finset.mem_sdiff.mp (heq.symm ▸ Finset.mem_univ u)).2
    exact this hu
  have hstrict := hHall _ hcomp hcompproper
  have hle := Finset.card_le_card (uncovered_neighbors_subset hcover)
  have hsum := Finset.card_sdiff_add_card_eq_card
    (show L ⊆ Finset.univ from Finset.subset_univ L)
  simp only [Finset.card_univ] at hsum
  omega

/-- A balanced strict-Hall graph with at least two left vertices has no isolated right vertex. -/
theorem neighbors_univ_eq_univ {E : α → β → Prop}
    (hHall : StrictHall E) (hcard : Fintype.card α = Fintype.card β)
    (hsize : 2 ≤ Fintype.card α) :
    neighbors E Finset.univ = Finset.univ := by
  classical
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let S := (Finset.univ : Finset α).erase a
  have hScard : S.card = Fintype.card α - 1 := by
    simp [S]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSproper : S ≠ Finset.univ := by
    intro h
    have : a ∈ S := h.symm ▸ Finset.mem_univ a
    simp [S] at this
  have hlarge := hHall S hSne hSproper
  have hsubset : neighbors E S ⊆ neighbors E Finset.univ := by
    intro v hv
    obtain ⟨u, _, huv⟩ := (mem_neighbors E S v).mp hv
    exact (mem_neighbors E _ v).mpr ⟨u, Finset.mem_univ u, huv⟩
  have hle := Finset.card_le_card hsubset
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp only [Finset.card_univ]
  omega

/-- The only vertex covers of size at most r are the two complete boundaries. -/
theorem small_cover_eq_boundary {E : α → β → Prop}
    (hHall : StrictHall E) (hcard : Fintype.card α = Fintype.card β)
    (hsize : 2 ≤ Fintype.card α)
    {L : Finset α} {R : Finset β} (hcover : IsVertexCover E L R)
    (hsmall : L.card + R.card ≤ Fintype.card α) :
    (L = Finset.univ ∧ R = ∅) ∨ (L = ∅ ∧ R = Finset.univ) := by
  classical
  by_cases hLfull : L = Finset.univ
  · left
    refine ⟨hLfull, Finset.card_eq_zero.mp ?_⟩
    simp only [hLfull, Finset.card_univ] at hsmall
    omega
  · have hLempty : L = ∅ := by
      by_contra h
      have hgt := mixed_cover_card_gt hHall hcover
        (Finset.nonempty_iff_ne_empty.mpr h) hLfull
      omega
    right
    refine ⟨hLempty, ?_⟩
    apply Finset.eq_univ_of_forall
    intro v
    have hv : v ∈ neighbors E Finset.univ := by
      rw [neighbors_univ_eq_univ hHall hcard hsize]
      exact Finset.mem_univ v
    obtain ⟨u, _, huv⟩ := (mem_neighbors E _ v).mp hv
    exact (hcover u v huv).resolve_left (by simp [hLempty])

end Bipartite
end GraphMatrices
