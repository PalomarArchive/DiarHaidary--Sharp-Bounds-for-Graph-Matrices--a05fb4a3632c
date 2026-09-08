import GraphMatrices.FloatingComponentScalar

/-! Root-frozen scalar primitives embedded in the actual unordered sign coordinates. -/
namespace GraphMatrices.RootedComponentPrimitive
noncomputable section
open FloatingComponentScalar OccupationCreation.Colored BoundaryCreation
open scoped Classical
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (C : SeparatorFactorization.FloatingComponent G U V S)
variable {m n : ℕ}

abbrev RootLabels := {z // z∈S} → Fin n

/-- Interior labels may lie in arbitrary disjoint role pools; root labels are fixed. -/
def fullPrimitive (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m) : Primitive (graphIncident G) n :=
  ⟨p.1.val,fun y =>
    if hy : ∃ x : Interior G U V S C, role G U V S C x=y.val then
      l hy.choose (p.2 ⟨hy.choose,by
        apply (mem_incident G U V S C p.1 hy.choose).mpr
        rw [hy.choose_spec]
        exact Sym2.mem_toFinset.mp y.property⟩)
    else ρ ⟨y.val,by
      rcases edge_endpoint_component_or_separator G U V S C p.1 y.val
        (Sym2.mem_toFinset.mp y.property) with h | h
      · exact False.elim (hy h)
      · exact h⟩⟩

theorem fullPrimitive_edge (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m) : (fullPrimitive G U V S C l ρ p).1=p.1.val := rfl

theorem fullPrimitive_label (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (p : Primitive (incident G U V S C) m) (x : {x // x∈incident G U V S C p.1}) :
    (fullPrimitive G U V S C l ρ p).2
      ⟨role G U V S C x.val,Sym2.mem_toFinset.mpr ((mem_incident G U V S C p.1 x.val).mp x.property)⟩ =
      l x.val (p.2 x) := by
  have hy : ∃ z : Interior G U V S C, role G U V S C z=role G U V S C x.val := ⟨x.val,rfl⟩
  have heq : hy.choose=x.val := (role G U V S C).injective hy.choose_spec
  simp only [fullPrimitive,dif_pos hy]
  let z : {x // x∈incident G U V S C p.1} := ⟨hy.choose,by
    rw [heq]
    exact x.property⟩
  have hz : z=x := Subtype.ext heq
  change l z.val (p.2 z)=l x.val (p.2 x)
  rw [hz]

theorem fullPrimitive_injective (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S) :
    Function.Injective (fullPrimitive G U V S C l ρ) := by
  intro p q h
  have hd : p.1=q.1 := Subtype.ext (congrArg Sigma.fst h)
  obtain ⟨d,f⟩ := p
  obtain ⟨e,g⟩ := q
  dsimp at hd
  subst e
  apply congrArg (Sigma.mk d)
  funext x
  have hp : (role G U V S C x.val,l x.val (f x)) ∈
      graphPrimitive G (fullPrimitive G U V S C l ρ ⟨d,f⟩) := by
    apply (graphPrimitive_member G _ _ _).mpr
    refine ⟨Sym2.mem_toFinset.mpr ((mem_incident G U V S C d x.val).mp x.property),?_⟩
    exact (fullPrimitive_label G U V S C l ρ ⟨d,f⟩ x).symm
  rw [h] at hp
  obtain ⟨hx,hfg⟩ := (graphPrimitive_member G _ _ _).mp hp
  apply (l x.val).injective
  exact hfg.trans (fullPrimitive_label G U V S C l ρ ⟨d,g⟩ x)

/-- Only labels present in this primitive need satisfy their role pool constraints. -/
def Good (χ : Fin n → Option α) (l : Interior G U V S C → (Fin m ↪ Fin n))
    (p : Primitive (incident G U V S C) m) : Prop :=
  ∀ x : {x // x∈incident G U V S C p.1}, χ (l x.val (p.2 x))=some (role G U V S C x.val)

theorem fullPrimitive_good (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val)
    (p : Primitive (incident G U V S C) m) (hp : Good G U V S C χ l p) :
    PoolPrimitive.Good G χ (fullPrimitive G U V S C l ρ p) := by
  intro y
  dsimp only [fullPrimitive]
  split_ifs with hy
  · have h := hp ⟨hy.choose,by
      apply (mem_incident G U V S C p.1 hy.choose).mpr
      rw [hy.choose_spec]
      exact Sym2.mem_toFinset.mp y.property⟩
    simpa only [hy.choose_spec] using h
  · exact hρ _

def embedding (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val) :
    {p // Good G U V S C χ l p} ↪ OffDiagonalModel.EdgeCoordinate n :=
  Function.Embedding.trans ⟨
    (fun p => ⟨fullPrimitive G U V S C l ρ p.val,
      fullPrimitive_good G U V S C χ l ρ hρ p.val p.property⟩),
    (fun p q h => Subtype.ext (fullPrimitive_injective G U V S C l ρ (congrArg Subtype.val h)))⟩ (PoolPrimitive.embedding G χ)


/-- Freezing the roots is exact on each original graph edge. -/
theorem fullPrimitive_of_assignment (l : Interior G U V S C → (Fin m ↪ Fin n))
    (ρ : RootLabels (n := n) S) (ψ : Interior G U V S C → Fin m) (φ : α → Fin n)
    (hinterior : ∀ x, φ (role G U V S C x)=l x (ψ x)) (hroot : ∀ z, φ z.val=ρ z)
    (d : EdgeRole G U V S C) :
    fullPrimitive G U V S C l ρ (primitive (incident G U V S C) ψ d) =
      primitive (graphIncident G) φ d.val := by
  apply congrArg (Sigma.mk d.val)
  funext y
  dsimp only [fullPrimitive,primitive]
  split_ifs with hy
  · exact (hinterior hy.choose).symm.trans (congrArg φ hy.choose_spec)
  · exact (hroot _).symm

theorem primitive_good_of_pool_labels (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ψ : Interior G U V S C → Fin m)
    (hψ : ∀ x, χ (l x (ψ x))=some (role G U V S C x)) (d : EdgeRole G U V S C) :
    Good G U V S C χ l (primitive (incident G U V S C) ψ d) := fun x => hψ x.val

/-- Exact value of the primitive injection on every actual component assignment. -/
theorem embedding_primitive_val (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n)) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val) (ψ : Interior G U V S C → Fin m)
    (hψ : ∀ x, χ (l x (ψ x))=some (role G U V S C x)) (φ : α → Fin n)
    (hinterior : ∀ x, φ (role G U V S C x)=l x (ψ x)) (hroot : ∀ z, φ z.val=ρ z)
    (d : EdgeRole G U V S C) :
    (embedding G U V S C χ l ρ hρ ⟨primitive (incident G U V S C) ψ d,
      primitive_good_of_pool_labels G U V S C χ l ψ hψ d⟩).val = d.val.val.map φ := by
  change (graphPrimitive G (fullPrimitive G U V S C l ρ (primitive (incident G U V S C) ψ d))).map Prod.snd = _
  rw [fullPrimitive_of_assignment G U V S C l ρ ψ φ hinterior hroot d,
    graphPrimitive_of_assignment,Sym2.map_map]
  rfl

/-- Uniform subpools make every primitive valid, so the actual injection needs no ghosts. -/
theorem good_of_uniform_pools (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x a, χ (l x a)=some (role G U V S C x))
    (p : Primitive (incident G U V S C) m) : Good G U V S C χ l p := fun x => hl x.val (p.2 x)

def uniformEmbedding (χ : Fin n → Option α)
    (l : Interior G U V S C → (Fin m ↪ Fin n))
    (hl : ∀ x a, χ (l x a)=some (role G U V S C x)) (ρ : RootLabels (n := n) S)
    (hρ : ∀ z, χ (ρ z)=some z.val) :
    Primitive (incident G U V S C) m ↪ OffDiagonalModel.EdgeCoordinate n :=
  Function.Embedding.trans ⟨(fun p => ⟨p,good_of_uniform_pools G U V S C χ l hl p⟩),
    (fun _ _ h => congrArg Subtype.val h)⟩ (embedding G U V S C χ l ρ hρ)

end
end GraphMatrices.RootedComponentPrimitive


