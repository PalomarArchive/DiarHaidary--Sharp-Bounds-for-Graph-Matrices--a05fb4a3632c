import GraphMatrices.FloatingRolePartition

/-! Exact finite sum/product tensorization on disjoint role and edge fibers. -/

open scoped BigOperators Classical

namespace GraphMatrices.SeparatorFactorization

noncomputable section

variable {I J E B : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype B]
  [DecidableEq J]

def fillFiber (part : I → J) (base : I → B) (j : J) (ψ : {x : I // part x = j} → B) : I → B :=
  fun x => if h : part x = j then ψ ⟨x, h⟩ else base x

@[simp] theorem fillFiber_on (part : I → J) (base : I → B) (j : J)
    (ψ : {x : I // part x = j} → B) (x : {x : I // part x = j}) :
    fillFiber part base j ψ x.val = ψ x := by simp [fillFiber, x.property]

def EdgeLocal (part : I → J) (owner : E → J) (value : (I → B) → E → ℝ) : Prop :=
  ∀ e φ ψ, (∀ x, part x = owner e → φ x = ψ x) → value φ e = value ψ e

def fiberField (part : I → J) (owner : E → J) (value : (I → B) → E → ℝ)
    (color : I → B → Prop) (base : I → B) (j : J) : ℝ :=
  ∑ ψ : {x : I // part x = j} → B,
    if ∀ x, color x.val (ψ x) then
      ∏ e ∈ Finset.univ.filter (fun e => owner e = j), value (fillFiber part base j ψ) e
    else 0

theorem product_fiber_decomposition (part : I → J) (owner : E → J)
    (value : (I → B) → E → ℝ) (hv : EdgeLocal part owner value)
    (base φ : I → B) :
    (∏ e : E, value φ e) = ∏ j : J,
      ∏ e ∈ Finset.univ.filter (fun e => owner e = j),
        value (fillFiber part base j (fun x => φ x.val)) e := by
  rw [← Finset.prod_fiberwise Finset.univ owner (value φ)]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro e he
  have hej := (Finset.mem_filter.mp he).2
  apply hv e
  intro x hx
  simp [fillFiber, hx.trans hej]

theorem pointwiseColor_iff_fibers (part : I → J) (color : I → B → Prop) (φ : I → B) :
    (∀ x, color x (φ x)) ↔ ∀ j : J, ∀ x : {x : I // part x = j}, color x.val (φ x.val) := by
  exact ⟨fun h _ x => h x.val, fun h x => h (part x) ⟨x, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- The full colored field factors into the product of fields on each independent
vertex/edge fiber. No distributional or probabilistic assumption occurs here. -/
theorem sum_product_tensorization (part : I → J) (owner : E → J)
    (value : (I → B) → E → ℝ) (hv : EdgeLocal part owner value)
    (color : I → B → Prop) (base : I → B) :
    (∑ φ : I → B, if ∀ x, color x (φ x) then ∏ e : E, value φ e else 0) =
      ∏ j : J, fiberField part owner value color base j := by
  have hterm (φ : I → B) :
      (if ∀ x, color x (φ x) then ∏ e : E, value φ e else 0) =
        ∏ j : J, if ∀ x : {x : I // part x = j}, color x.val (φ x.val) then
          ∏ e ∈ Finset.univ.filter (fun e => owner e = j),
            value (fillFiber part base j (fun x => φ x.val)) e else 0 := by
    rw [Fintype.prod_ite_zero]
    simp only [← pointwiseColor_iff_fibers part color φ]
    split_ifs
    · exact product_fiber_decomposition part owner value hv base φ
    · rfl
  calc
    _ = ∑ φ : I → B, ∏ j : J, if ∀ x : {x : I // part x = j}, color x.val (φ x.val) then
        ∏ e ∈ Finset.univ.filter (fun e => owner e = j),
          value (fillFiber part base j (fun x => φ x.val)) e else 0 :=
      Finset.sum_congr rfl (fun φ _ => hterm φ)
    _ = _ := by
      unfold fiberField
      convert! sum_prod_fibers part (fun j (ψ : {x : I // part x = j} → B) =>
        if ∀ x, color x.val (ψ x) then
          ∏ e ∈ Finset.univ.filter (fun e => owner e = j), value (fillFiber part base j ψ) e else 0) using 1

end
end GraphMatrices.SeparatorFactorization
