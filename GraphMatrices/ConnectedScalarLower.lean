import GraphMatrices.ConnectedScalarMoments
import Mathlib.Data.Fintype.CardEmbedding

/-! Lossless Gaussian-baseline labelings for colored scalar moments. -/
namespace GraphMatrices.ConnectedScalarLower

noncomputable section
open ConnectedMomentCounting ConnectedScalarMoments OccupationCreation.Colored
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 512

variable {K C D : Type*} [Fintype K] [LinearOrder K]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {n : ℕ}

abbrev Leaders (p : Pairing K) := {i : K // i < p.val i}

def leader (p : Pairing K) (i : K) : Leaders p :=
  ⟨min i (p.val i), by
    by_cases hi : i < p.val i
    · simpa only [min_eq_left (le_of_lt hi)] using hi
    · have hp : p.val i < i := lt_of_le_of_ne (le_of_not_gt hi) (p.ne_self i)
      simpa only [min_eq_right (le_of_lt hp), p.involutive i] using hp⟩

theorem leader_apply (p : Pairing K) (i : Leaders p) : (leader p i.val) = i := by
  apply Subtype.ext
  exact min_eq_left (le_of_lt i.property)

theorem leader_partner (p : Pairing K) (i : K) : leader p (p.val i) = leader p i := by
  apply Subtype.ext
  simp only [leader, p.involutive i, min_comm]

theorem leader_eq_iff (p : Pairing K) (i j : K) :
    leader p i = leader p j ↔ j = i ∨ j = p.val i := by
  constructor
  · intro h
    have hval := congrArg Subtype.val h
    change min i (p.val i) = min j (p.val j) at hval
    rcases min_choice i (p.val i) with hi | hi <;>
      rcases min_choice j (p.val j) with hj | hj <;> rw [hi,hj] at hval
    · exact Or.inl hval.symm
    · exact Or.inr (by have h' := congrArg p.val hval; simpa only [p.involutive j] using h'.symm)
    · exact Or.inr hval.symm
    · exact Or.inl (p.involutive.injective hval).symm
  · rintro (rfl | rfl)
    · rfl
    · exact (leader_partner p i).symm

def pairingLeaderEquiv (p : Pairing K) : Bool × Leaders p ≃ K :=
  Equiv.ofBijective (fun z => if z.1 then p.val z.2.val else z.2.val) (by
    constructor
    · rintro ⟨b,i⟩ ⟨c,j⟩ h
      have hl : i = j := by
        have ht := congrArg (leader p) h
        cases b <;> cases c <;> simpa only [Bool.false_eq_true,↓reduceIte,leader_partner,leader_apply] using ht
      subst j
      cases b <;> cases c
      · rfl
      · exact False.elim ((p.ne_self i.val).symm (by simpa using h))
      · exact False.elim (p.ne_self i.val (by simpa using h))
      · rfl
    · intro i
      by_cases hi : i < p.val i
      · exact ⟨(false,⟨i,hi⟩),rfl⟩
      · have hp : p.val i < i := lt_of_le_of_ne (le_of_not_gt hi) (p.ne_self i)
        exact ⟨(true,⟨p.val i,by simpa only [p.involutive i] using hp⟩),p.involutive i⟩)

theorem card_leaders (p : Pairing K) (q : ℕ) (hK : Fintype.card K = 2*q) :
    Fintype.card (Leaders p) = q := by
  have h := Fintype.card_congr (pairingLeaderEquiv p)
  simp only [Fintype.card_prod,Fintype.card_bool,hK] at h
  omega

abbrev PairedLabels (C K : Type*) [LinearOrder K] (n : ℕ) :=
  (p : Pairing K) × (C → (Leaders p ↪ Fin n))

def pairedAssignment (a : PairedLabels C K n) : K → C → Fin n :=
  fun i x => a.2 x (leader a.1 i)

theorem pairedAssignment_partner (a : PairedLabels C K n) (i : K) :
    pairedAssignment a (a.1.val i) = pairedAssignment a i := by
  funext x
  simp only [pairedAssignment,leader_partner]

theorem pairedAssignment_label_eq_iff (a : PairedLabels C K n) (x : C) (i j : K) :
    pairedAssignment a j x = pairedAssignment a i x ↔ j = i ∨ j = a.1.val i := by
  change a.2 x (leader a.1 j) = a.2 x (leader a.1 i) ↔ _
  rw [(a.2 x).injective.eq_iff]
  exact (eq_comm.trans (leader_eq_iff a.1 i j))

theorem pairedAssignment_labelFiber (a : PairedLabels C K n) (x : C) (i : K) :
    labelFiber (pairedAssignment a) x (pairedAssignment a i x) = {i,a.1.val i} := by
  ext j
  simp only [mem_labelFiber, pairedAssignment_label_eq_iff,Finset.mem_insert,Finset.mem_singleton]

theorem pairedAssignment_clean (a : PairedLabels C K n) (i : K) : Clean (pairedAssignment a) i := by
  intro x
  rw [pairedAssignment_labelFiber]
  simp [(a.1.ne_self i).symm]

theorem pairedAssignment_even (incident : D → Finset C) (a : PairedLabels C K n) :
    EvenEdges incident (pairedAssignment a) := by
  intro e
  let S := edgeFiber incident (pairedAssignment a) e
  have hinv (i : K) (hi : i ∈ S) : a.1.val i ∈ S := by
    apply (mem_edgeFiber incident (pairedAssignment a) e (a.1.val i)).2
    rw [pairedAssignment_partner]
    exact (mem_edgeFiber _ _ _ _).1 hi
  let p : Pairing S := ⟨fun i => ⟨a.1.val i.val,hinv i.val i.property⟩,
    (by intro i; apply Subtype.ext; exact a.1.involutive i.val),
    (by intro i h; exact a.1.ne_self i.val (congrArg Subtype.val h))⟩
  simpa only [Fintype.card_coe] using p.even_card


theorem pairedAssignment_injective [Nonempty C] :
    Function.Injective (pairedAssignment (C := C) (K := K) (n := n)) := by
  intro a b h
  have hp : a.1 = b.1 := by
    apply Subtype.ext
    funext i
    let x : C := Classical.choice inferInstance
    have heq : pairedAssignment a (b.1.val i) x = pairedAssignment a i x := by
      rw [h,pairedAssignment_partner]
    rcases (pairedAssignment_label_eq_iff a x i (b.1.val i)).mp heq with hf | ht
    · exact False.elim (b.1.ne_self i hf)
    · exact ht.symm
  obtain ⟨p,l⟩ := a
  obtain ⟨r,m⟩ := b
  dsimp at hp
  subst r
  apply congrArg (Sigma.mk p)
  funext x
  apply Function.Embedding.ext
  intro i
  have ht := congrFun (congrFun h i.val) x
  simpa only [pairedAssignment,leader_apply] using ht

theorem pairedAssignment_excess_zero (a : PairedLabels C K n) :
    labelExcess (pairedAssignment a) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨i,hi⟩ := (mem_usedLabels (pairedAssignment a) x v).mp hv
  rw [←hi,(pairedAssignment_clean a i) x]
  rfl

theorem pairedAssignment_defect_zero (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (a : PairedLabels C K n)
    (q : ℕ) (hK : Fintype.card K = 2*q) : defect q (pairedAssignment a) = 0 := by
  have h := twice_defect_eq_excess incident hincident (pairedAssignment a)
    (pairedAssignment_even incident a) q hK
  rw [pairedAssignment_excess_zero] at h
  omega

theorem card_pairedLabels (q : ℕ) (hK : Fintype.card K = 2*q) :
    Fintype.card (PairedLabels C K n) = pairingNumber q * (n.descFactorial q)^Fintype.card C := by
  have hc (p : Pairing K) : Fintype.card (Leaders p) = q := card_leaders p q hK
  simp only [PairedLabels,Fintype.card_sigma,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,hc,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [card_pairing_eq_pairingNumber q hK]

/-- The complete Gaussian baseline injects into actual defect-zero surviving lists. -/
theorem card_defectAssignments_zero_ge [Nonempty C] (incident : D → Finset C)
    (hincident : ∀ x, ∃ e, x ∈ incident e) (q : ℕ) (hK : Fintype.card K = 2*q) :
    pairingNumber q * (n.descFactorial q)^Fintype.card C ≤
      Fintype.card (DefectAssignments (K := K) incident q 0 n) := by
  let f : PairedLabels C K n → DefectAssignments (K := K) incident q 0 n := fun a =>
    ⟨pairedAssignment a,pairedAssignment_even incident a,
      pairedAssignment_defect_zero incident hincident a q hK⟩
  have hf : Function.Injective f := by
    intro a b h
    exact pairedAssignment_injective (congrArg Subtype.val h)
  simpa only [card_pairedLabels q hK] using Fintype.card_le_of_injective f hf

end
end GraphMatrices.ConnectedScalarLower




