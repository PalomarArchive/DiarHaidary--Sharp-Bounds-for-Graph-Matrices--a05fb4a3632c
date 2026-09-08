import GraphMatrices.FloatingRolePartition
import GraphMatrices.ConnectedScalarMax
import GraphMatrices.PoolPrimitive

/-! Actual deleted-graph floating components as the connected scalar incidence model. -/
namespace GraphMatrices.FloatingComponentScalar
noncomputable section
open SeparatorFactorization OccupationCreation.Colored
open scoped Classical BigOperators
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (C : FloatingComponent G U V S)

abbrev Interior : Type _ := C.val

def role : Interior G U V S C ↪ α :=
  ⟨fun x => x.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩

instance interiorNonempty : Nonempty (Interior G U V S C) :=
  C.val.connected_toSimpleGraph.nonempty

theorem card_interior : Fintype.card (Interior G U V S C) = Nat.card C.val.supp :=
  Nat.card_eq_fintype_card.symm

/-- Exactly the original edges having an endpoint in this component. -/
abbrev EdgeRole := {d : G.edgeSet // ∃ x : Interior G U V S C, role G U V S C x ∈ d.val}

def incident (d : EdgeRole G U V S C) : Finset (Interior G U V S C) :=
  Finset.univ.filter (fun x => role G U V S C x ∈ d.val.val)

@[simp] theorem mem_incident (d : EdgeRole G U V S C) (x : Interior G U V S C) :
    x ∈ incident G U V S C d ↔ role G U V S C x ∈ d.val.val := by simp [incident]

theorem incident_nonempty (d : EdgeRole G U V S C) : (incident G U V S C d).Nonempty := by
  obtain ⟨x,hx⟩ := d.property
  exact ⟨x,(mem_incident G U V S C d x).mpr hx⟩

theorem incident_degree (d : EdgeRole G U V S C) : (incident G U V S C d).card ≤ 2 := by
  have hs : (incident G U V S C d).image (role G U V S C) ⊆ d.val.val.toFinset := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Sym2.mem_toFinset.mpr ((mem_incident G U V S C d y).mp hy)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (role G U V S C).injective] at hc
  exact hc.trans (BoundaryCreation.graphIncident_degree G d.val)

def edgeOfAdj (x : Interior G U V S C) (y : α) (hxy : G.Adj (role G U V S C x) y) :
    EdgeRole G U V S C := ⟨⟨s(role G U V S C x,y),hxy⟩,x,by simp⟩

theorem incident_connected : CrossesEveryCut (incident G U V S C) := by
  apply crossesEveryCut_of_preconnected C.val.toSimpleGraph C.val.connected_toSimpleGraph.preconnected
  intro x y hxy
  refine ⟨edgeOfAdj G U V S C x (role G U V S C y) hxy, ?_, ?_⟩ <;> simp [edgeOfAdj]

theorem incident_covered_of_noIsolated (hno : NoIsolatedInterior G U V)
    (x : Interior G U V S C) : ∃ d, x ∈ incident G U V S C d := by
  have hx := C.property x.val x.property
  obtain ⟨y,hxy⟩ := hno x.val.val hx.1 hx.2
  exact ⟨edgeOfAdj G U V S C x y hxy,by simp [edgeOfAdj]⟩

theorem incident_covered_of_attached (ha : IsAttached G S C.val)
    (x : Interior G U V S C) : ∃ d, x ∈ incident G U V S C d := by
  obtain ⟨y,hy,z,hz,hyz⟩ := ha
  let y' : Interior G U V S C := ⟨y,hy⟩
  by_cases hxy : x=y'
  · subst x
    exact ⟨edgeOfAdj G U V S C y' z hyz,by simp [edgeOfAdj]⟩
  · letI : Nontrivial (Interior G U V S C) := ⟨⟨x,y',hxy⟩⟩
    obtain ⟨y'',hxy''⟩ := C.val.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial x
    exact ⟨edgeOfAdj G U V S C x (role G U V S C y'') hxy'',by simp [edgeOfAdj]⟩

/-- Edges meeting the separator are exactly the attaching roles. -/
def AttachedRole (d : EdgeRole G U V S C) : Prop := ∃ z ∈ S, z ∈ d.val.val

theorem exists_attaching_role (ha : IsAttached G S C.val) :
    ∃ d : EdgeRole G U V S C, AttachedRole G U V S C d := by
  obtain ⟨x,hx,z,hz,hxz⟩ := ha
  exact ⟨edgeOfAdj G U V S C ⟨x,hx⟩ z hxz,z,hz,by simp [edgeOfAdj]⟩

/-- Any endpoint outside the separator lies in the same deleted component. -/
theorem edge_endpoint_component_or_separator (d : EdgeRole G U V S C) (y : α) (hy : y ∈ d.val.val) :
    (∃ x : Interior G U V S C, role G U V S C x=y) ∨ y∈S := by
  by_cases hyS : y∈S
  · exact Or.inr hyS
  · left
    obtain ⟨x,hx⟩ := d.property
    by_cases hxy : role G U V S C x=y
    · exact ⟨x,hxy⟩
    · have hadj : G.Adj (role G U V S C x) y := by
        have he := d.val.property
        have hd : d.val.val=s(role G U V S C x,y) := by
          have hgen (e : Sym2 α) : role G U V S C x ∈ e → y∈e → e=s(role G U V S C x,y) := by
            induction e using Sym2.inductionOn with
            | hf a b =>
              intro hx hy
              simp only [Sym2.mem_iff] at hx hy
              rcases hx with hx | hx <;> rcases hy with hy | hy
              · exact False.elim (hxy (hx.trans hy.symm))
              · simp only [hx,hy]
              · simp only [hx,hy,Sym2.eq_swap]
              · exact False.elim (hxy (hx.trans hy.symm))
          exact hgen _ hx hy
        rw [hd] at he
        exact he
      have hmem : (⟨y,hyS⟩ : {y // y∉S}) ∈ C.val.supp :=
        C.val.mem_supp_of_adj_mem_supp x.property hadj
      exact ⟨⟨⟨y,hyS⟩,hmem⟩,rfl⟩

end
end GraphMatrices.FloatingComponentScalar


