import GraphMatrices.OccupationCreation
import GraphMatrices.FloatingComponents
import GraphMatrices.SchurBound

/-!
Literal pure-creation operators with input and output boundary registers.
All role labels are retained in primitive edges. Different roles have different
colors, so an arbitrary role assignment is a globally injective colored labeling.
-/

namespace GraphMatrices.BoundaryCreation

noncomputable section

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open OccupationCreation
open OccupationCreation.Colored

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

abbrev Labels (B : Finset C) (n : ℕ) := {x // x ∈ B} → Fin n

def boundaryLabels (B : Finset C) {n : ℕ} (φ : C → Fin n) : Labels B n :=
  fun x => φ x.val

abbrev Index (incident : D → Finset C) (B : Finset C) (n : ℕ) :=
  Labels B n × State (Primitive incident n)

/-- One embedding's actual boundary-register creation transition. -/
def atom (incident : D → Finset C) (S U : Finset C) {n : ℕ} (φ : C → Fin n) :
    Matrix (Index incident U n) (Index incident S n) ℝ :=
  fun target source =>
    if source.1 = boundaryLabels S φ ∧ target.1 = boundaryLabels U φ then
      creationAtom (edges incident φ) target.2 source.2
    else 0

def creator (incident : D → Finset C) (S U : Finset C) (n : ℕ) :
    Matrix (Index incident U n) (Index incident S n) ℝ :=
  ∑ φ : C → Fin n, atom incident S U φ

theorem atom_apply (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (φ : C → Fin n) (target : Index incident U n) (source : Index incident S n) :
    atom incident S U φ target source =
      if source.1 = boundaryLabels S φ ∧ target.1 = boundaryLabels U φ ∧
        Disjoint (edges incident φ) source.2 ∧ target.2 = source.2 ∪ edges incident φ
      then 1 else 0 := by
  simp only [atom, creationAtom_apply]
  split_ifs <;> simp_all

/-- The boundary-register Gram pair is precisely add-then-remove with the
shared output assignment forced equal. Multiplicities are not discarded. -/
theorem atom_gram_apply (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (φ ψ : C → Fin n) (target source : Index incident S n) :
    ((atom incident S U ψ).transpose * atom incident S U φ) target source =
      if source.1 = boundaryLabels S φ ∧ target.1 = boundaryLabels S ψ ∧
        boundaryLabels U φ = boundaryLabels U ψ ∧
        Disjoint (edges incident φ) source.2 ∧
        edges incident ψ ⊆ source.2 ∪ edges incident φ ∧
        target.2 = (source.2 ∪ edges incident φ) \ edges incident ψ
      then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single
    (boundaryLabels U φ, source.2 ∪ edges incident φ)]
  · simp only [Matrix.transpose_apply, atom_apply]
    have hrel := add_remove_relation (edges incident ψ) target.2
      (source.2 ∪ edges incident φ)
    by_cases hsource : source.1 = boundaryLabels S φ
    · by_cases hdis : Disjoint (edges incident φ) source.2
      · simp only [hsource, hdis, true_and, and_true, if_true, mul_one]
        simp only [← and_assoc, hrel]
      · simp [hdis]
    · simp [hsource]
  · intro z _ hz
    have hzfalse : ¬ (z.1 = boundaryLabels U φ ∧ z.2 = source.2 ∪ edges incident φ) := by
      rintro ⟨h₁, h₂⟩
      exact hz (Prod.ext h₁ h₂)
    have hatom : atom incident S U φ z source = 0 := by
      rw [atom_apply]
      split_ifs with h
      · exact False.elim (hzfalse ⟨h.2.1, h.2.2.2⟩)
      · rfl
    rw [hatom, mul_zero]
  · simp

theorem creator_gram_eq_sum_pairs (incident : D → Finset C) (S U : Finset C) (n : ℕ) :
    (creator incident S U n).transpose * creator incident S U n =
      ∑ φ : C → Fin n, ∑ ψ : C → Fin n,
        (atom incident S U ψ).transpose * atom incident S U φ := by
  simp only [creator, Matrix.transpose_sum, Matrix.sum_mul, Matrix.mul_sum]

/-- Role assignments with the prescribed input register. -/
abbrev AssignmentsAt (S : Finset C) {n : ℕ} (A : Labels S n) :=
  {φ : C → Fin n // boundaryLabels S φ = A}

def assignmentAtEquiv (S : Finset C) {n : ℕ} (A : Labels S n) :
    AssignmentsAt S A ≃ ({x : C // x ∉ S} → Fin n) where
  toFun φ := fun x => φ.val x.val
  invFun t := ⟨fun x => if h : x ∈ S then A ⟨x, h⟩ else t ⟨x, h⟩, by
    funext x
    simp [boundaryLabels, x.property]⟩
  left_inv φ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · have h := congrFun φ.property ⟨x, hx⟩
      simpa [boundaryLabels, hx] using h.symm
    · simp [hx]
  right_inv t := by
    funext x
    simp [x.property]

theorem card_assignmentsAt (S : Finset C) {n : ℕ} (A : Labels S n) :
    Fintype.card (AssignmentsAt S A) = n ^ (Fintype.card C - S.card) := by
  rw [Fintype.card_congr (assignmentAtEquiv S A), Fintype.card_fun, Fintype.card_fin]
  congr 1
  simp [Fintype.card_subtype_compl, Fintype.card_coe]

/-- A pair encoded by a fixed input assignment, all changed removed labels in
the old support, and one old creation label outside the fixed input register. -/
abbrev SupportedPairs (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) :=
  {p : (C → Fin n) × (C → Fin n) //
    boundaryLabels S p.1 = A ∧
    (∀ x, p.1 x ≠ p.2 x → (x, p.2 x) ∈ O) ∧
    ∃ y : {x : C // x ∉ S}, (y.val, p.1 y.val) ∈ O}

abbrev PairCode (S : Finset C) {n : ℕ} (O : Finset (C × Fin n)) :=
  (y : {x : C // x ∉ S}) ×
    (({x : {x : C // x ∉ S} // x ≠ y} → Fin n) × O × (C → Option O))

def encodePair (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) (p : SupportedPairs S A O) : PairCode S O :=
  ⟨p.property.2.2.choose, (fun x => p.val.1 x.val.val),
    ⟨(p.property.2.2.choose.val, p.val.1 p.property.2.2.choose.val), p.property.2.2.choose_spec⟩,
    fun x => if h : p.val.1 x = p.val.2 x then none
      else some ⟨(x, p.val.2 x), p.property.2.1 x h⟩⟩

def decodeFirst (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) (p : PairCode S O) : C → Fin n :=
  fun x => if hx : x ∈ S then A ⟨x, hx⟩
    else if hy : (⟨x, hx⟩ : {x : C // x ∉ S}) = p.1 then p.2.2.1.val.2
      else p.2.1 ⟨⟨x, hx⟩, hy⟩

def decodePair (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) (p : PairCode S O) : (C → Fin n) × (C → Fin n) :=
  ⟨decodeFirst S A O p, fun x => match p.2.2.2 x with
    | none => decodeFirst S A O p x
    | some z => z.val.2⟩

theorem decodeFirst_encodePair (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) (p : SupportedPairs S A O) :
    decodeFirst S A O (encodePair S A O p) = p.val.1 := by
  funext x
  by_cases hx : x ∈ S
  · have ha := congrFun p.property.1 ⟨x, hx⟩
    simpa [decodeFirst, encodePair, boundaryLabels, hx] using ha.symm
  · by_cases hy : (⟨x, hx⟩ : {x : C // x ∉ S}) = p.property.2.2.choose
    · have hxy : x = p.property.2.2.choose.val := congrArg Subtype.val hy
      simp [decodeFirst, encodePair, hxy, p.property.2.2.choose.property]
    · simp [decodeFirst, encodePair, hx, hy]

theorem decode_encodePair (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) (p : SupportedPairs S A O) :
    decodePair S A O (encodePair S A O p) = p.val := by
  apply Prod.ext
  · exact decodeFirst_encodePair S A O p
  · funext x
    change (match (encodePair S A O p).2.2.2 x with
      | none => decodeFirst S A O (encodePair S A O p) x
      | some z => z.val.2) = p.val.2 x
    rw [decodeFirst_encodePair]
    by_cases h : p.val.1 x = p.val.2 x <;> simp [encodePair, h]

theorem encodePair_injective (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) : Function.Injective (encodePair S A O) := by
  intro p q h
  apply Subtype.ext
  simpa only [decode_encodePair] using congrArg (decodePair S A O) h

/-- The explicit count has one fewer free creation label than the diagonal.
The code is injective and reconstructs both complete role assignments. -/
theorem card_supportedPairs_le (S : Finset C) {n : ℕ} (A : Labels S n)
    (O : Finset (C × Fin n)) :
    Fintype.card (SupportedPairs S A O) ≤
      (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
        O.card * (O.card + 1) ^ Fintype.card C := by
  calc
    _ ≤ Fintype.card (PairCode S O) :=
      Fintype.card_le_of_injective _ (encodePair_injective S A O)
    _ = _ := by
      simp [PairCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe, Nat.mul_assoc]

/-- Active distinct Gram embedding pairs at a fixed input state. -/
abbrev ActivePairs (incident : D → Finset C) (S U : Finset C) {n : ℕ}
    (A : Labels S n) (Ω : State (Primitive incident n)) :=
  {p : (C → Fin n) × (C → Fin n) // p.1 ≠ p.2 ∧
    boundaryLabels S p.1 = A ∧ boundaryLabels U p.1 = boundaryLabels U p.2 ∧
    Disjoint (edges incident p.1) Ω ∧ edges incident p.2 ⊆ Ω ∪ edges incident p.1}

theorem activePairs_support_restrictions (G : SimpleGraph C) (incident : D → Finset C)
    (S U : Finset C) (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (hedges : ∀ x y, G.Adj x y → ∃ d, x ∈ incident d ∧ y ∈ incident d)
    {n : ℕ} (A : Labels S n) (Ω : State (Primitive incident n))
    (p : ActivePairs incident S U A Ω) :
    (∀ x, p.val.1 x ≠ p.val.2 x → (x, p.val.2 x) ∈ support incident Ω) ∧
      ∃ y : {x : C // x ∉ S}, (y.val, p.val.1 y.val) ∈ support incident Ω := by
  have hout : ∀ x ∈ U, p.val.1 x = p.val.2 x := by
    intro x hx
    exact congrFun p.property.2.2.1 ⟨x, hx⟩
  have hchanged : ∀ x ∈ changedRoles p.val.1 p.val.2, x ∉ U := by
    intro x hx hxU
    exact (mem_changedRoles _ _ x).1 hx (hout x hxU)
  constructor
  · intro x hx
    have hxU : x ∉ U := fun hxU => hx (hout x hxU)
    obtain ⟨y, hxy⟩ := nonisolated_of_side_hypotheses hmin hnf hxU
    obtain ⟨d, hxd, _⟩ := hedges x y hxy
    exact endpoint_mem_support incident Ω (primitive incident p.val.2 d)
      (changed_edge_is_occupied incident p.val.1 p.val.2 Ω p.property.2.2.2.2 d x hxd hx)
      x hxd
  · obtain ⟨x, hxT, y, hyT, hyS, hxy⟩ := changed_set_has_unchanged_neighbor hmin hnf
      (changedRoles p.val.1 p.val.2) (changedRoles_nonempty_of_ne _ _ p.property.1) hchanged
    obtain ⟨d, hxd, hyd⟩ := hedges x y hxy
    have hyEq : p.val.1 y = p.val.2 y := by simpa using hyT
    refine ⟨⟨y, hyS⟩, ?_⟩
    rw [hyEq]
    exact endpoint_mem_support incident Ω (primitive incident p.val.2 d)
      (changed_edge_is_occupied incident p.val.1 p.val.2 Ω p.property.2.2.2.2 d x hxd
        ((mem_changedRoles _ _ x).1 hxT)) y hyd

/-- The one-free-label-saving count is derived from genuine minimum-separator
and graph-component hypotheses, not assumed as a numerical certificate. -/
theorem card_activePairs_le (G : SimpleGraph C) (incident : D → Finset C)
    (S U : Finset C) (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (hedges : ∀ x y, G.Adj x y → ∃ d, x ∈ incident d ∧ y ∈ incident d)
    {n : ℕ} (A : Labels S n) (Ω : State (Primitive incident n)) :
    Fintype.card (ActivePairs incident S U A Ω) ≤
      (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
        (support incident Ω).card * ((support incident Ω).card + 1) ^ Fintype.card C := by
  let f : ActivePairs incident S U A Ω → SupportedPairs S A (support incident Ω) :=
    fun p => ⟨p.val, p.property.2.1, activePairs_support_restrictions G incident S U
      hmin hnf hedges A Ω p⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : SupportedPairs S A (support incident Ω) => z.val) h)
  exact (Fintype.card_le_of_injective f hf).trans (card_supportedPairs_le S A _)

theorem card_activePairs_le_grade (G : SimpleGraph C) (incident : D → Finset C)
    (S U : Finset C) (hmin : IsMinimumSeparator G S U S) (hnf : NoFloatingAt G S U)
    (hedges : ∀ x y, G.Adj x y → ∃ d, x ∈ incident d ∧ y ∈ incident d)
    (hdegree : ∀ d, (incident d).card ≤ 2)
    {n : ℕ} (A : Labels S n) (Ω : State (Primitive incident n)) :
    Fintype.card (ActivePairs incident S U A Ω) ≤
      (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
        (1 + 2 * Ω.card) ^ (Fintype.card C + 1) := by
  have hm := card_support_le incident hdegree Ω
  have hma : (support incident Ω).card + 1 ≤ 1 + 2 * Ω.card := by omega
  calc
    _ ≤ (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
        (support incident Ω).card * ((support incident Ω).card + 1) ^ Fintype.card C :=
      card_activePairs_le G incident S U hmin hnf hedges A Ω
    _ ≤ (Fintype.card C - S.card) * n ^ (Fintype.card C - S.card - 1) *
        (1 + 2 * Ω.card) * (1 + 2 * Ω.card) ^ Fintype.card C := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hma _)
    _ = _ := by rw [pow_succ]; ring

/-- The incidence data of a literal finite simple graph: every edge has its
actual two endpoints. -/
abbrev graphIncident (G : SimpleGraph C) : G.edgeSet → Finset C :=
  fun e => e.val.toFinset

theorem graphIncident_degree (G : SimpleGraph C) (d : G.edgeSet) :
    (graphIncident G d).card ≤ 2 := by
  have h : ¬ d.val.IsDiag := G.not_isDiag_of_mem_edgeSet d.property
  exact le_of_eq (Sym2.card_toFinset_of_not_isDiag d.val h)

theorem graphIncident_represents (G : SimpleGraph C) (x y : C) (hxy : G.Adj x y) :
    ∃ d : G.edgeSet, x ∈ graphIncident G d ∧ y ∈ graphIncident G d := by
  refine ⟨⟨s(x, y), hxy⟩, ?_, ?_⟩ <;> simp [graphIncident]

/-- Tagged primitive edges realized as actual unordered pairs of globally
distinct role-colored ambient vertices. -/
def graphPrimitive (G : SimpleGraph C) {n : ℕ} (p : Primitive (graphIncident G) n) :
    Sym2 (C × Fin n) :=
  p.1.val.pmap (fun x hx => (x, p.2 ⟨x, hx⟩))
    (fun _ hx => Sym2.mem_toFinset.2 hx)

theorem graphPrimitive_roles (G : SimpleGraph C) {n : ℕ}
    (p : Primitive (graphIncident G) n) :
    (graphPrimitive G p).map Prod.fst = p.1.val := by
  unfold graphPrimitive
  rw [Sym2.pmap_map]
  · rw [Sym2.pmap_eq_map]
    exact congrFun Sym2.map_id p.1.val
  · exact fun _ _ => True.intro

theorem graphPrimitive_member (G : SimpleGraph C) {n : ℕ}
    (p : Primitive (graphIncident G) n) (x : C) (a : Fin n) :
    (x, a) ∈ graphPrimitive G p ↔
      ∃ hx : x ∈ graphIncident G p.1, a = p.2 ⟨x, hx⟩ := by
  unfold graphPrimitive
  rw [Sym2.mem_pmap_iff]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hxy : x = y := congrArg Prod.fst heq
    subst y
    exact ⟨Sym2.mem_toFinset.2 hy, congrArg Prod.snd heq⟩
  · rintro ⟨hx, ha⟩
    exact ⟨x, Sym2.mem_toFinset.1 hx, Prod.ext rfl ha⟩

theorem graphPrimitive_injective (G : SimpleGraph C) (n : ℕ) :
    Function.Injective (graphPrimitive G (n := n)) := by
  intro p q hpq
  have hroles : p.1 = q.1 := by
    apply Subtype.ext
    simpa only [graphPrimitive_roles] using congrArg (Sym2.map Prod.fst) hpq
  obtain ⟨d, f⟩ := p
  obtain ⟨e, g⟩ := q
  dsimp at hroles
  subst e
  congr 1
  funext x
  have hmem : (x.val, f x) ∈ graphPrimitive G ⟨d, f⟩ :=
    (graphPrimitive_member G ⟨d, f⟩ x.val (f x)).2 ⟨x.property, rfl⟩
  rw [hpq] at hmem
  obtain ⟨hx, hfg⟩ := (graphPrimitive_member G ⟨d, g⟩ x.val (f x)).1 hmem
  exact hfg

def graphPrimitiveEmbedding (G : SimpleGraph C) (n : ℕ) :
    Primitive (graphIncident G) n ↪ Sym2 (C × Fin n) :=
  ⟨graphPrimitive G, graphPrimitive_injective G n⟩

/-- Each generated edge is exactly the corresponding edge under the globally
injective colored vertex assignment x ↦ (x, φ x). -/
theorem graphPrimitive_of_assignment (G : SimpleGraph C) {n : ℕ}
    (φ : C → Fin n) (d : G.edgeSet) :
    graphPrimitive G (primitive (graphIncident G) φ d) =
      d.val.map (fun x => (x, φ x)) := by
  exact Sym2.pmap_eq_map (fun x => (x, φ x)) d.val _

end

end GraphMatrices.BoundaryCreation
