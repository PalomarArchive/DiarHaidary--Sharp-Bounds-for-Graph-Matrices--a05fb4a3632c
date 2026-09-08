import GraphMatrices.CriticalCutoffNorm
import GraphMatrices.SeparatorRateIdentities

/-! Matching the literal creator dimensions to the separator classification exponents. -/

namespace GraphMatrices.GraphCriticalPatterns
noncomputable section
open scoped Classical BigOperators
open SeparatorFactorization FloatingComponentScalar FloatingProductMax
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_left_sideInterior (G : SimpleGraph α) (U V S : Finset α) :
    (sideInterior G U S).card = Fintype.card (Part (separatorTag G U V S) 1) := by
  let e : Part (separatorTag G U V S) 1 ≃ ↥(sideInterior G U S) :=
    Equiv.subtypeEquivRight (fun x => separatorTag_one x)
  exact (Fintype.card_of_finset' (sideInterior G U S) (fun _ => Iff.rfl)).symm.trans
    (Fintype.card_congr e).symm

theorem card_right_sideInterior (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) :
    (sideInterior G V S).card = Fintype.card (Part (separatorTag G U V S) 2) := by
  let e : Part (separatorTag G U V S) 2 ≃ ↥(sideInterior G V S) :=
    Equiv.subtypeEquivRight (fun x => separatorTag_two hS x)
  exact (Fintype.card_of_finset' (sideInterior G V S) (fun _ => Iff.rfl)).symm.trans
    (Fintype.card_congr e).symm

theorem critical_role_count (G : SimpleGraph α) (U V S : Finset α)
    (hS : Separates G U V S) :
    (sideInterior G U S).card + (sideInterior G V S).card +
      (∑ C : FloatingComponent G U V S, Fintype.card (Interior G U V S C)) =
        Fintype.card α - S.card := by
  rw [card_left_sideInterior G U V S, card_right_sideInterior G U V S hS]
  exact side_interior_count G U V S

theorem core_floating_count_le_maximum (G : SimpleGraph α) (U V S : Finset α)
    (hcore : BoundaryCore G U V) (hS : IsMinimumSeparator G U V S) :
    Fintype.card (FloatingComponent G U V S) ≤ maximumAttachedFloatingCount G U V := by
  change componentCount G U V S ≤ _
  rw [componentCount_eq_attachedFloatingCount hcore]
  exact attachedFloatingCount_le_maximum hS

theorem floating_card_le_roles (G : SimpleGraph α) (U V S : Finset α) :
    Fintype.card (FloatingComponent G U V S) ≤ Fintype.card α := by
  simpa only [floatingCount, Nat.card_eq_fintype_card] using floatingCount_le_card G U V S

end
end GraphMatrices.GraphCriticalPatterns
