import GraphMatrices.RootedComponentPrimitive
import GraphMatrices.EqualRolePools

/-! Exact identification of the actual separator component field with its colored scalar. -/
namespace GraphMatrices.ComponentFieldScalarIdentity
noncomputable section
open SeparatorFactorization FloatingComponentScalar RootedComponentPrimitive
open ColoredSecondMoment ColoredScalarExpectation OccupationCreation.Colored
open ColorProjectionNorm OffDiagonalModel
open scoped Classical BigOperators
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) (U V S : Finset α) (C : FloatingComponent G U V S)

abbrev VertexFiber := {x : Part (separatorTag G U V S) 3 // floatingComponentOf G U V S x=C}
abbrev EdgeFiber := {e : (partGraph G (separatorTag G U V S) 3).edgeSet // floatingEdgeOwner G U V S e=C}

def interiorPart (x : Interior G U V S C) : Part (separatorTag G U V S) 3 :=
  ((floatingFiberEquiv G U V S C).symm x).val

@[simp] theorem interiorPart_role (x : Interior G U V S C) :
    (interiorPart G U V S C x).val=role G U V S C x := rfl

theorem interiorPart_owner (x : Interior G U V S C) :
    floatingComponentOf G U V S (interiorPart G U V S C x)=C :=
  ((floatingFiberEquiv G U V S C).symm x).property

def originalEdge (e : (partGraph G (separatorTag G U V S) 3).edgeSet) : G.edgeSet :=
  ⟨e.val.map Subtype.val,by
    obtain ⟨e,he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y => exact he.1⟩

theorem originalEdge_injective : Function.Injective (originalEdge G U V S) := by
  intro e f h
  apply Subtype.ext
  exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)

def fiberEdgeToRole (e : EdgeFiber G U V S C) : EdgeRole G U V S C :=
  ⟨originalEdge G U V S e.val,
    (floatingFiberEquiv G U V S C) ⟨floatingEdgeInterior G U V S e.val,e.property⟩,
    floatingEdgeInterior_mem G U V S e.val⟩

theorem fiberEdgeToRole_injective : Function.Injective (fiberEdgeToRole G U V S C) := by
  intro e f h
  apply Subtype.ext
  exact originalEdge_injective G U V S (congrArg Subtype.val h)

theorem edgeClass_three_of_interior (d : EdgeRole G U V S C) :
    edgeClass (separatorTag G U V S) d.val.val=3 := by
  obtain ⟨x,hx⟩ := d.property
  have htag : separatorTag G U V S (role G U V S C x)=3 := (interiorPart G U V S C x).property
  have hg (e : Sym2 α) : role G U V S C x ∈ e → edgeClass (separatorTag G U V S) e=3 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      simp only [Sym2.mem_iff] at h
      rcases h with h | h
      · rw [←h,edgeClass_mk,htag,max_eq_left (show separatorTag G U V S b≤3 by omega)]
      · rw [←h,edgeClass_mk,htag,max_eq_right (show separatorTag G U V S a≤3 by omega)]
  exact hg _ hx

theorem fiberEdgeToRole_surjective (hS : Separates G U V S) :
    Function.Surjective (fiberEdgeToRole G U V S C) := by
  intro d
  have hd : d.val.val ∈ G.edgeFinset.filter (fun e => edgeClass (separatorTag G U V S) e=3) :=
    Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr d.val.property,edgeClass_three_of_interior G U V S C d⟩
  rw [←partGraph_edgeFinset_image G _ (separatorTag_aligned hS) 3] at hd
  obtain ⟨e,he,hed⟩ := Finset.mem_image.mp hd
  let e' : (partGraph G (separatorTag G U V S) 3).edgeSet := ⟨e,SimpleGraph.mem_edgeFinset.mp he⟩
  have howner : floatingEdgeOwner G U V S e'=C := by
    obtain ⟨x,hx⟩ := d.property
    have hx' : (interiorPart G U V S C x).val∈e'.val.map Subtype.val := by
      rw [interiorPart_role]
      change _∈e.map Subtype.val
      rw [hed]
      exact hx
    exact (floatingComponent_eq_edgeOwner G U V S e' (interiorPart G U V S C x) hx').symm.trans
      (interiorPart_owner G U V S C x)
  refine ⟨⟨e',howner⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hed

def edgeEquiv (hS : Separates G U V S) : EdgeFiber G U V S C ≃ EdgeRole G U V S C :=
  Equiv.ofBijective (fiberEdgeToRole G U V S C)
    ⟨fiberEdgeToRole_injective G U V S C,fiberEdgeToRole_surjective G U V S C hS⟩


variable {n m : ℕ}

def poolMaps (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m) :
    Interior G U V S C → (Fin m ↪ Fin n) :=
  fun x => ⟨poolLabel χ hm (role G U V S C x),poolLabel_injective χ hm _⟩

def rootLabels (a : Part (separatorTag G U V S) 0 → Fin n) : RootLabels (n := n) S :=
  fun z => a ⟨z.val,(separatorTag_zero G U V S z.val).mpr z.property⟩

def fieldInjection (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a) :
    Primitive (incident G U V S C) m ↪ EdgeCoordinate n :=
  uniformEmbedding G U V S C χ (poolMaps G U V S C χ hm)
    (fun x i => poolLabel_color χ hm _ _) (rootLabels G U V S a)
    (fun z => ha ⟨z.val,(separatorTag_zero G U V S z.val).mpr z.property⟩)

def fieldLabelsEquiv (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m) :
    (Interior G U V S C → Fin m) ≃
      {b : VertexFiber G U V S C → Fin n // ∀ x, χ (b x)=some x.val.val} :=
  (Equiv.arrowCongr (floatingFiberEquiv G U V S C).symm (Equiv.refl (Fin m))).trans
    (roleAssignmentEquiv (fun x : VertexFiber G U V S C => x.val.val) χ hm)

@[simp] theorem fieldLabelsEquiv_apply (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (ψ : Interior G U V S C → Fin m) (x : VertexFiber G U V S C) :
    (fieldLabelsEquiv G U V S C χ hm ψ).val x =
      poolLabel χ hm x.val.val (ψ (floatingFiberEquiv G U V S C x)) := rfl

def assignmentExtension (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ψ : Interior G U V S C → Fin m) : α → Fin n :=
  fun y => if hyS : y∈S then rootLabels G U V S a ⟨y,hyS⟩
    else if hyC : ∃ x : Interior G U V S C, role G U V S C x=y then
      poolLabel χ hm y (ψ hyC.choose)
    else poolMaps G U V S C χ hm (Classical.choice inferInstance) (ψ (Classical.choice inferInstance))

theorem assignmentExtension_root (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ψ : Interior G U V S C → Fin m) (z : {z // z∈S}) :
    assignmentExtension G U V S C χ hm a ψ z.val=rootLabels G U V S a z := by
  simp only [assignmentExtension,dif_pos z.property]

theorem assignmentExtension_interior (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ψ : Interior G U V S C → Fin m)
    (x : Interior G U V S C) :
    assignmentExtension G U V S C χ hm a ψ (role G U V S C x)=poolMaps G U V S C χ hm x (ψ x) := by
  have hx : role G U V S C x∉S := x.val.property
  have hc : ∃ y : Interior G U V S C, role G U V S C y=role G U V S C x := ⟨x,rfl⟩
  have heq : hc.choose=x := (role G U V S C).injective hc.choose_spec
  simp only [assignmentExtension,dif_neg hx,dif_pos hc,heq,poolMaps,Function.Embedding.coeFn_mk]

theorem extension_join_on_edge (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (base : Part (separatorTag G U V S) 3 → Fin n)
    (ψ : Interior G U V S C → Fin m) (e : EdgeFiber G U V S C)
    (x : Scope (separatorTag G U V S) 3) (hx : x∈e.val.val) :
    assignmentExtension G U V S C χ hm a ψ x.val =
      joinScope (separatorTag G U V S) 3 a
        (fillFiber (floatingComponentOf G U V S) base C (fieldLabelsEquiv G U V S C χ hm ψ).val) x := by
  by_cases hx0 : separatorTag G U V S x.val=0
  · have hxS := (separatorTag_zero G U V S x.val).mp hx0
    simp only [assignmentExtension,dif_pos hxS,rootLabels,joinScope,dif_pos hx0]
  · have hx3 := x.property.resolve_left hx0
    let x' : Part (separatorTag G U V S) 3 := ⟨x.val,hx3⟩
    have howner : floatingComponentOf G U V S x'=C :=
      (floatingComponent_eq_edgeOwner G U V S e.val x' (Sym2.mem_map.mpr ⟨x,hx,rfl⟩)).trans e.property
    let xf : VertexFiber G U V S C := ⟨x',howner⟩
    have hrole : role G U V S C (floatingFiberEquiv G U V S C xf)=x.val := rfl
    rw [←hrole,assignmentExtension_interior]
    change poolLabel χ hm x.val (ψ (floatingFiberEquiv G U V S C xf)) = _
    simp only [joinScope,dif_neg hx0,fillFiber,fieldLabelsEquiv_apply]
    split_ifs with ho
    · rfl
    · exact False.elim (ho howner)

theorem fieldInjection_primitive_val (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n)
    (ψ : Interior G U V S C → Fin m) (e : EdgeFiber G U V S C) :
    (fieldInjection G U V S C χ hm a ha (primitive (incident G U V S C) ψ (fiberEdgeToRole G U V S C e))).val =
      e.val.val.map (joinScope (separatorTag G U V S) 3 a
        (fillFiber (floatingComponentOf G U V S) base C (fieldLabelsEquiv G U V S C χ hm ψ).val)) := by
  rw [show (fieldInjection G U V S C χ hm a ha (primitive (incident G U V S C) ψ
      (fiberEdgeToRole G U V S C e))).val =
      (fiberEdgeToRole G U V S C e).val.val.map (assignmentExtension G U V S C χ hm a ψ) from
    embedding_primitive_val G U V S C χ (poolMaps G U V S C χ hm) (rootLabels G U V S a)
      (fun z => ha ⟨z.val,(separatorTag_zero G U V S z.val).mpr z.property⟩) ψ
      (fun x => poolLabel_color χ hm _ _) _ (assignmentExtension_interior G U V S C χ hm a ψ)
      (assignmentExtension_root G U V S C χ hm a ψ) _]
  change (e.val.val.map Subtype.val).map _ = _
  rw [Sym2.map_map]
  apply Sym2.map_congr
  exact extension_join_on_edge G U V S C χ hm a base ψ e

theorem floatingEdgeValue_eq_sign (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n)
    (ψ : Interior G U V S C → Fin m) (e : EdgeFiber G U V S C) (σ : EdgeCoordinate n → Bool) :
    floatingEdgeValue G U V S (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric a
      (fillFiber (floatingComponentOf G U V S) base C (fieldLabelsEquiv G U V S C χ hm ψ).val) e.val =
      Walsh.sign (σ (fieldInjection G U V S C χ hm a ha
        (primitive (incident G U V S C) ψ (fiberEdgeToRole G U V S C e)))) := by
  let f := joinScope (separatorTag G U V S) 3 a
    (fillFiber (floatingComponentOf G U V S) base C (fieldLabelsEquiv G U V S C χ hm ψ).val)
  let p := fieldInjection G U V S C χ hm a ha (primitive (incident G U V S C) ψ (fiberEdgeToRole G U V S C e))
  have hp : p.val=e.val.val.map f := fieldInjection_primitive_val G U V S C χ hm a ha base ψ e
  change edgeWeight (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric f e.val.val = Walsh.sign (σ p)
  have hgen (d : Sym2 (Scope (separatorTag G U V S) 3)) (hd : p.val=d.map f) :
      edgeWeight (offDiagonalInput σ) (offDiagonalInput_isSignMatrix σ).symmetric f d = Walsh.sign (σ p) := by
    induction d using Sym2.inductionOn with
    | _ x y =>
      have hne : f x≠f y := by
        intro h
        apply p.property
        rw [hd,Sym2.map_mk,Sym2.mk_isDiag_iff]
        exact h
      rw [edgeWeight_mk,offDiagonalInput_apply_ne σ _ _ hne]
      congr 1
      congr 1
      exact Subtype.ext hd.symm
  exact hgen _ hp


theorem sum_valid_eq {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] (f : A → ℝ) :
    (∑ a, if p a then f a else 0) = ∑ a : {a // p a}, f a.val := by
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem fiberField_eq_sum_valid {I J E B : Type*} [Fintype I] [Fintype J] [Fintype E] [Fintype B]
    [DecidableEq J] (part : I → J) (owner : E → J) (value : (I → B) → E → ℝ)
    (color : I → B → Prop) (base : I → B) (j : J) :
    fiberField part owner value color base j =
      ∑ ψ : {ψ : {x : I // part x=j} → B // ∀x, color x.val (ψ x)},
        ∏e∈Finset.univ.filter (fun e => owner e=j), value (fillFiber part base j ψ.val) e := by
  unfold fiberField
  exact sum_valid_eq _ _

set_option maxHeartbeats 400000 in
/-- The actual component field is exactly the canonical colored scalar pulled back
along its literal off-diagonal primitive injection. -/
theorem floatingComponentField_eq_scalar (hS : Separates G U V S)
    (χ : Fin n → Option α) (hm : ∀ x, poolSize χ x=m)
    (a : Part (separatorTag G U V S) 0 → Fin n) (ha : ValidSeparator χ _ a)
    (base : Part (separatorTag G U V S) 3 → Fin n) (σ : EdgeCoordinate n → Bool) :
    floatingComponentField G U V S χ (offDiagonalInput σ)
      (offDiagonalInput_isSignMatrix σ).symmetric a base C =
        scalar (edges (incident G U V S C)) (fun p => σ (fieldInjection G U V S C χ hm a ha p)) := by
  unfold floatingComponentField
  rw [fiberField_eq_sum_valid]
  unfold scalar
  apply Finset.sum_bij (fun ψ _ => (fieldLabelsEquiv G U V S C χ hm).symm ψ)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact (fieldLabelsEquiv G U V S C χ hm).symm.injective h
  · intro ψ _
    refine ⟨fieldLabelsEquiv G U V S C χ hm ψ, ?_, ?_⟩
    · simp only [Finset.mem_univ]
    · exact Equiv.symm_apply_apply _ _
  · intro b _
    let ψ := (fieldLabelsEquiv G U V S C χ hm).symm b
    have hb : b=fieldLabelsEquiv G U V S C χ hm ψ := (Equiv.apply_symm_apply _ b).symm
    rw [hb]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_subtype _ (by simp : ∀ e, e∈Finset.univ.filter (fun e => floatingEdgeOwner G U V S e=C) ↔
      floatingEdgeOwner G U V S e=C)]
    simp_rw [floatingEdgeValue_eq_sign G U V S C χ hm a ha base ψ]
    rw [Walsh.character_eq_prod,edges,Finset.prod_image (primitive_injective (incident G U V S C) ψ).injOn]
    exact (edgeEquiv G U V S C hS).prod_comp (fun d =>
      Walsh.sign (σ (fieldInjection G U V S C χ hm a ha (primitive (incident G U V S C) ψ d))))

end
end GraphMatrices.ComponentFieldScalarIdentity




