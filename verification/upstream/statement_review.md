# Semantic review of the classification statement

Reviewed 8 September 2026 against `ChatGPT/reports/96_graph_matrix_logarithmic_classification.md`, Sections 1–2 and 6–8, following the Lean definition chains below.

**Finding:** `ClassificationTarget.FullClassificationStatement` faithfully expresses report 96, Theorem 1, equation (2.1). I found no substantive mismatch in its model, exponents, or quantifiers.

| Report requirement | Checked Lean representation |
|---|---|
| Fixed finite simple graph; ordered boundaries without internal repetitions; overlap and empty boundaries allowed | `Classification.Shape` uses `SimpleGraph (Fin vertexCount)` and two independent embeddings `Fin leftSize ↪ Fin vertexCount`, `Fin rightSize ↪ Fin vertexCount`. No disjointness or nonemptiness is imposed. |
| One common symmetric array, independent uniform signs above the diagonal, zero diagonal | `OffDiagonalModel.EdgeCoordinate n` contains exactly unordered distinct label pairs. `signInput` explicitly sets its diagonal to zero; all graph edges read the same sign assignment. `independentSignLaw` is the literal product of `fairBitLaw`, whose two weights are each `1/2`. `FiniteLaw.expect` is the weighted finite sum. |
| Sum over globally injective embeddings, each abstract edge once, no normalization | `graphMatrix` sums over all role functions and retains exactly the globally injective functions satisfying both boundary restrictions; the monomial is the product over `G.edgeFinset`. Incompatible shared-role labels and cross-boundary collisions give zero. |
| Matrix indexed by injective boundary tuples; Euclidean operator norm | Lean stores all boundary functions with zero rows/columns outside injective tuples. The proved `spectralNorm_injectiveBoundaryGraphMatrix` identifies its norm exactly with the report's injective-tuple matrix. `spectralNorm` is explicitly the continuous operator norm between Euclidean coordinate spaces. This is an equivalent representation, not a weakened norm statement. |
| Separator may contain boundary roles; zero-length paths count | `Separates` forbids outside-graph reachability between surviving boundary roles. `common_boundary_mem` and `separates_iff_walk_hits` prove the stated zero-length and path-hitting conventions. `minimumSeparators` is the complete nonempty family of cardinality-minimal separators. |
| `i0` counts isolated roles outside both boundaries | `isolatedInteriors` uses exactly these three conditions, and `isolatedInteriorCount` is its finite cardinality. |
| Count attached floating components, maximize over all minimum separators | `IsFloating` means missing both boundary sets; `IsAttached` requires an actual original edge to the separator. `attachedFloatingCount` counts connected components, and `maximumAttachedFloatingCount` takes their maximum over `minimumSeparators`. Original boundary-free components are not spuriously counted merely for being floating. |
| Exact exponents `(h+i0-s)/2` and `b*/2` | `polynomialExponent` performs subtraction in the reals, and `logarithmicExponent` divides the actual maximum count by two. `Shape.rate` uses real powers of `n` and `log(2n)`, with no rounding or extra logarithm. |
| Every fixed `p>0`, constants depending on shape and `p`, eventual two-sided bound | The quantifier order is `∀ H p, 0<p → ∃ c C, 0<c ∧ c≤C ∧ ∃ N, ∀ n≥N, ...`. `normMoment` is exactly `(E randomNorm^p)^(1/p)`. No restriction to integer or `p≥1` moments remains. The constants are finite real numbers. |
| Empty shape | `EmptyShape` proves the actual scalar-one matrix, zero exponents, unit rate and unit positive moment. The universal target does not exclude this case. |

## Scope distinction requiring accurate delivery language

The target is **the fixed-positive-moment classification (2.1)** and therefore its expectation specialization (2.2). It does **not itself state** the report's uniform growing-moment estimate (2.4), polynomial upper-tail and almost-sure assertions (2.5), or the limited-independence upper corollary (8.1). Proving `FullClassificationStatement` alone must not be described as formal certification of every additional claim in report 96. Those are stronger or separate quantified statements.

This review concerns semantic correspondence. A proposition definition is not its proof; a final claim of kernel verification must refer to the completed theorem and its actual axiom audit. The conditional `GlobalUpperAssembly.full_moment_upper_of_core` is an assembly lemma and does not, by itself, discharge `CoreColoredUpperStatement`.

Reviewed files: `ClassificationTarget.lean`, `GraphMatrix.lean`, `SignGraphDegree.lean`, `OffDiagonalModel.lean`, `FiniteProbability.lean`, `Walsh.lean`, `SpectralNorm.lean`, `InjectiveBoundaryNorm.lean`, `Separators.lean`, `FloatingComponents.lean`, `EmptyShape.lean`, and `PositiveMoments.lean`.
