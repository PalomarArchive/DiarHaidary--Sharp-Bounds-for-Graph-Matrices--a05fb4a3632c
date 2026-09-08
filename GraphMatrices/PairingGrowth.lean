import GraphMatrices.ConnectedScalarLower
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Stirling

set_option maxHeartbeats 800000

namespace GraphMatrices.ConnectedScalarMoments

noncomputable section
open scoped BigOperators
open ConnectedScalarLower
attribute [local instance] Classical.propDecidable

namespace PairingGrowth

variable {K : Type*} [Fintype K] [LinearOrder K]

def leaderSet (p : Pairing K) : Finset K := Finset.univ.filter (fun i => i < p.val i)

@[simp] theorem mem_leaderSet (p : Pairing K) (i : K) :
    i ∈ leaderSet p ↔ i < p.val i := by simp [leaderSet]

theorem leaderSet_card (p : Pairing K) (q : ℕ) (hK : Fintype.card K = 2*q) :
    (leaderSet p).card = q := by
  have he : (leaderSet p) ≃ Leaders p :=
    Equiv.subtypeEquivRight (fun i => mem_leaderSet p i)
  have h := Fintype.card_congr he
  rw [Fintype.card_coe, card_leaders p q hK] at h
  exact h

abbrev Code (K : Type*) (q : ℕ) := (S : {S : Finset K // S.card = q}) × (S.val → K)

def encode (q : ℕ) (hK : Fintype.card K = 2*q) (p : Pairing K) : Code K q :=
  ⟨⟨leaderSet p,leaderSet_card p q hK⟩,fun i => p.val i.val⟩

def decode (q : ℕ) (c : Code K q) (i : K) : K :=
  if hi : i ∈ c.1.val then c.2 ⟨i,hi⟩ else
    if hj : ∃ j, c.2 j = i then (Classical.choose hj).val else i

theorem decode_encode (q : ℕ) (hK : Fintype.card K = 2*q) (p : Pairing K) (i : K) :
    decode q (encode q hK p) i = p.val i := by
  by_cases hi : i ∈ leaderSet p
  · simp [decode,encode,hi]
  · have hp : p.val i ∈ leaderSet p := by
      rw [mem_leaderSet, p.involutive i]
      exact lt_of_le_of_ne (le_of_not_gt (by simpa using hi)) (p.ne_self i)
    have hex : ∃ j : leaderSet p, p.val j.val = i := ⟨⟨p.val i,hp⟩,p.involutive i⟩
    dsimp only [decode,encode]
    rw [dif_neg hi,dif_pos hex]
    calc
      _ = p.val (p.val (Classical.choose hex).val) := (p.involutive _).symm
      _ = p.val i := congrArg p.val (Classical.choose_spec hex)

theorem encode_injective (q : ℕ) (hK : Fintype.card K = 2*q) :
    Function.Injective (encode (K := K) q hK) := by
  intro p r h
  apply Subtype.ext
  funext i
  rw [← decode_encode q hK p i, h, decode_encode]

theorem code_card_le (q : ℕ) :
    Fintype.card (Code K q) ≤ 2^(Fintype.card K) * (Fintype.card K)^q := by
  calc
    Fintype.card (Code K q) = Fintype.card {S : Finset K // S.card=q} * (Fintype.card K)^q := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fun, Fintype.card_coe]
      have hsum : (∑ S : {S : Finset K // S.card=q}, (Fintype.card K)^S.val.card) =
          ∑ _ : {S : Finset K // S.card=q}, (Fintype.card K)^q := by
        apply Finset.sum_congr rfl
        intro S _
        rw [S.property]
      rw [hsum]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by
      simpa using Fintype.card_subtype_le (fun S : Finset K => S.card=q))

def bipartitePairing {q : ℕ} (π : Equiv.Perm (Fin q)) : Pairing (Bool × Fin q) :=
  ⟨fun z => if z.1 then (false,π.symm z.2) else (true,π z.2),
    (by intro ⟨b,i⟩; cases b <;> simp),
    (by intro ⟨b,i⟩ h; cases b <;> simp at h)⟩

theorem bipartitePairing_injective (q : ℕ) :
    Function.Injective (bipartitePairing (q := q)) := by
  intro π ρ h
  apply Equiv.ext
  intro i
  have hv := congrArg (fun p : Pairing (Bool × Fin q) => (p.val (false,i)).2) h
  exact hv

end PairingGrowth

theorem factorial_le_pairingNumber (q : ℕ) : q.factorial ≤ pairingNumber q := by
  have h := Fintype.card_le_of_injective _ (PairingGrowth.bipartitePairing_injective q)
  have he : Bool × Fin q ≃ Fin (2*q) := Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_congr (Pairing.congr he)] at h
  simpa only [Fintype.card_perm, Fintype.card_fin, pairingNumber] using h

theorem pairingNumber_le_eight_pow (q : ℕ) : pairingNumber q ≤ (8*q)^q := by
  have h := Fintype.card_le_of_injective _ (PairingGrowth.encode_injective q (Fintype.card_fin (2*q)))
  have hcode := PairingGrowth.code_card_le (K := Fin (2*q)) q
  simp only [Fintype.card_fin] at hcode
  have hc : Fintype.card (PairingGrowth.Code (Fin (2*q)) q) ≤ 2^(2*q)*(2*q)^q := by
    convert hcode using 1
    congr 1
    exact Subsingleton.elim _ _
  calc
    pairingNumber q ≤ 2^(2*q)*(2*q)^q := h.trans hc
    _ = (8*q)^q := by
      rw [pow_mul, ← mul_pow]
      congr 1
      ring

end
end GraphMatrices.ConnectedScalarMoments
