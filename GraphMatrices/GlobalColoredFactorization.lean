import GraphMatrices.GlobalComponentReduction
import GraphMatrices.ColorProjectionNorm
import GraphMatrices.ColoredSecondMoment
import GraphMatrices.UnrootedScalarMoments

/-! Exact colored factorization between the boundary core and the full rootless complement. -/
namespace GraphMatrices.GlobalColoredFactorization
noncomputable section
open ColorProjectionNorm GlobalComponentReduction
open scoped BigOperators Classical
set_option synthInstance.maxSize 512
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {n r s : ℕ}

def splitAssignments (D : Set α) : (α → Fin n) ≃
    (D → Fin n) × (↥(Dᶜ) → Fin n) where
  toFun φ := (fun x => φ x.val,fun x => φ x.val)
  invFun ψ := fun x => if hx : x∈D then ψ.1 ⟨x,hx⟩ else ψ.2 ⟨x,hx⟩
  left_inv φ := by funext x; dsimp; split_ifs <;> rfl
  right_inv ψ := by
    apply Prod.ext
    · funext x; simp [x.property]
    · funext x; dsimp; exact dif_neg x.property

theorem sum_split (D : Set α) (a : (D → Fin n) → ℝ)
    (b : (↥(Dᶜ) → Fin n) → ℝ) :
    (∑φ : α → Fin n, a (fun x => φ x.val)*b (fun x => φ x.val)) =
      (∑ψ, a ψ)*(∑η,b η) := by
  rw [Finset.sum_mul_sum]
  exact (splitAssignments D).sum_comp (fun p => a p.1*b p.2) |>.trans (Fintype.sum_prod_type _)

theorem induced_monomial (G : SimpleGraph α) (D : Set α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) (φ : α → Fin n) :
    shapeMonomial (G.induce D) W hW (fun x => φ x.val) =
      ∏e∈G.edgeFinset.filter (fun e => ∀x∈e,x∈D),edgeWeight W hW φ e := by
  calc
    _ = ∏e∈(G.induce D).edgeFinset.map (Function.Embedding.subtype (·∈D)).sym2Map,
        edgeWeight W hW φ e := by
      rw [Finset.prod_map]
      unfold shapeMonomial
      apply Finset.prod_congr rfl
      intro e _
      induction e using Sym2.inductionOn with
      | _ x y => rfl
    _ = _ := by
      rw [SimpleGraph.map_edgeFinset_induce]
      congr 1
      ext e
      simp only [Finset.mem_inter,Finset.mem_filter,Finset.mem_sym2_iff,Set.mem_toFinset]

theorem edge_in_compl_iff (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (e : Sym2 α) (he : e∈G.edgeFinset) :
    (∀x∈e,x∉D) ↔ ¬(∀x∈e,x∈D) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have hxye : x∈D ↔ y∈D := ⟨hclosed hxy,hclosed hxy.symm⟩
    simp only [Sym2.forall,Sym2.mem_iff]
    constructor
    · intro h hn; exact h x (Or.inl rfl) (hn x (Or.inl rfl))
    · intro h z hz hzD
      have hxD : x∈D := hz.elim (fun hzx => hzx ▸ hzD) (fun hzy => hxye.mpr (hzy ▸ hzD))
      exact h (fun w hw => hw.elim (fun hwx => hwx.symm ▸ hxD) (fun hwy => hwy.symm ▸ hxye.mp hxD))

theorem monomial_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) (φ : α → Fin n) :
    shapeMonomial G W hW φ =
      shapeMonomial (G.induce D) W hW (fun x => φ x.val)*
      shapeMonomial (G.induce Dᶜ) W hW (fun x => φ x.val) := by
  have hd := induced_monomial G D W hW φ
  have hc := induced_monomial G Dᶜ W hW φ
  have hc' : shapeMonomial (G.induce Dᶜ) W hW (fun x => φ x.val) =
      ∏e∈G.edgeFinset.filter (fun e => ∀x∈e,x∉D),edgeWeight W hW φ e := by
    convert! hc using 1 <;> congr!
  rw [hd]
  rw [hc']
  have hfilter : G.edgeFinset.filter (fun e => ∀x∈e,x∉D) =
      G.edgeFinset.filter (fun e => ¬∀x∈e,x∈D) := by
    apply Finset.filter_congr
    intro e he
    exact edge_in_compl_iff G D hclosed e he
  rw [hfilter,Finset.prod_filter_mul_prod_filter_not]
  rfl

def restrictEmbedding (D : Set α) (b : Fin r ↪ α) (hb : ∀i,b i∈D) : Fin r ↪ D :=
  ⟨fun i => ⟨b i,hb i⟩,fun _ _ h => b.injective (congrArg Subtype.val h)⟩

def restrictedPool (D : Set α) (χ : Fin n → Option α) : Fin n → Option D :=
  fun i => (χ i).bind (fun x => if hx : x∈D then some ⟨x,hx⟩ else none)

@[simp] theorem restrictedPool_eq_some (D : Set α) (χ : Fin n → Option α) (i : Fin n) (x : D) :
    restrictedPool D χ i=some x ↔ χ i=some x.val := by
  unfold restrictedPool
  cases h : χ i with
  | none => simp
  | some y =>
    simp only [Option.bind_some,Option.some.injEq]
    by_cases hy : y∈D
    · simp only [dif_pos hy,Option.some.injEq]
      exact Subtype.ext_iff
    · simp only [dif_neg hy,reduceCtorEq,false_iff]
      intro heq
      exact hy (heq ▸ x.property)

def rootlessField (G : SimpleGraph α) (D : Set α) (χ : Fin n → Option α)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) : ℝ :=
  ∑ψ : ↥(Dᶜ) → Fin n, if ∀x,χ (ψ x)=some x.val then
    shapeMonomial (G.induce Dᶜ) W hW ψ else 0

def coreTerm (G : SimpleGraph α) (D : Set α)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) (ψ : D → Fin n) : ℝ :=
  if (∀x,χ (ψ x)=some x.val) ∧ (∀i,ψ ⟨left i,hl i⟩=row i) ∧ (∀j,ψ ⟨right j,hr j⟩=col j) then
    shapeMonomial (G.induce D) W hW ψ else 0

theorem colored_integrand_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) (φ : α → Fin n) :
    (if Compatible left right row col φ ∧ PoolColored χ φ then shapeMonomial G W hW φ else 0) =
      coreTerm G D left hl right hr χ W hW row col (fun x => φ x.val) *
      (if ∀x : ↥(Dᶜ),χ (φ x.val)=some x.val then
        shapeMonomial (G.induce Dᶜ) W hW (fun x => φ x.val) else 0) := by
  have hc : (Compatible left right row col φ ∧ PoolColored χ φ) ↔
      ((∀x : D,χ (φ x.val)=some x.val) ∧ (∀i,φ (left i)=row i) ∧ (∀j,φ (right j)=col j)) ∧
        (∀x : ↥(Dᶜ),χ (φ x.val)=some x.val) := by
    constructor
    · rintro ⟨⟨_,hl',hr'⟩,hp⟩; exact ⟨⟨fun x => hp x.val,hl',hr'⟩,fun x => hp x.val⟩
    · rintro ⟨⟨hp,hl',hr'⟩,hq⟩
      have hc : PoolColored χ φ := fun x => by
        by_cases hx : x∈D
        · exact hp ⟨x,hx⟩
        · exact hq ⟨x,hx⟩
      exact ⟨⟨ColoredSecondMoment.poolColored_injective χ φ hc,hl',hr'⟩,hc⟩
  rw [monomial_split G D hclosed W hW φ]
  unfold coreTerm
  simp only [hc]
  split_ifs <;> simp_all

theorem coreTerm_eq_poolIntegrand (G : SimpleGraph α) (D : Set α)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i)
    (row : Fin r → Fin n) (col : Fin s → Fin n) (ψ : D → Fin n) :
    coreTerm G D left hl right hr χ W hW row col ψ =
      if Compatible (restrictEmbedding D left hl) (restrictEmbedding D right hr) row col ψ ∧
          PoolColored (restrictedPool D χ) ψ then
        shapeMonomial (G.induce D) W hW ψ else 0 := by
  have hp : PoolColored (restrictedPool D χ) ψ ↔ ∀x,χ (ψ x)=some x.val := by
    simp only [PoolColored,restrictedPool_eq_some]
  have hc : ((∀x,χ (ψ x)=some x.val) ∧ (∀i,ψ ⟨left i,hl i⟩=row i) ∧ (∀j,ψ ⟨right j,hr j⟩=col j)) ↔
      Compatible (restrictEmbedding D left hl) (restrictEmbedding D right hr) row col ψ ∧
        PoolColored (restrictedPool D χ) ψ := by
    constructor
    · rintro ⟨hχ,hL,hR⟩
      have hp' := hp.mpr hχ
      exact ⟨⟨ColoredSecondMoment.poolColored_injective _ ψ hp',hL,hR⟩,hp'⟩
    · rintro ⟨⟨_,hL,hR⟩,hp'⟩; exact ⟨hp.mp hp',hL,hR⟩
  simp only [coreTerm,hc]

/-- The original colored matrix factors exactly, before taking any norm or expectation. -/
theorem poolGraphMatrix_split (G : SimpleGraph α) (D : Set α)
    (hclosed : ∀{x y},G.Adj x y → x∈D → y∈D)
    (left : Fin r ↪ α) (hl : ∀i,left i∈D) (right : Fin s ↪ α) (hr : ∀j,right j∈D)
    (χ : Fin n → Option α) (W : Matrix (Fin n) (Fin n) ℝ) (hW : ∀i j,W i j=W j i) :
    poolGraphMatrix G left right χ W hW = rootlessField G D χ W hW •
      poolGraphMatrix (G.induce D) (restrictEmbedding D left hl) (restrictEmbedding D right hr)
        (restrictedPool D χ) W hW := by
  ext row col
  change _ = rootlessField G D χ W hW * _
  unfold poolGraphMatrix
  simp_rw [colored_integrand_split G D hclosed left hl right hr χ W hW row col]
  have hsum := sum_split D (coreTerm G D left hl right hr χ W hW row col)
    (fun ψ : ↥(Dᶜ) → Fin n => if ∀x,χ (ψ x)=some x.val then
      shapeMonomial (G.induce Dᶜ) W hW ψ else 0)
  rw [hsum]
  simp_rw [coreTerm_eq_poolIntegrand]
  exact mul_comm _ _

end
end GraphMatrices.GlobalColoredFactorization


