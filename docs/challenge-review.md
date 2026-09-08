# Independent review of the local Challenge

Reviewed 8 September 2026 by a separate Codex agent task from the one that
prepared `Challenge.lean` and `Solution.lean`. This is an internal agent review,
not an external human review. No Challenge or Solution source was edited.

**Finding:** the Challenge faithfully states report 96's fixed-positive-moment
classification and the two additional advertised consequences. I found no
changed graph model, weakened norm, altered exponent, missing case, extra
analytic hypothesis, or circular import of the proof development.

## Three advertised statements

The Challenge's final declarations are:

1. `GraphMatrices.Classification.full_dense_sign_classification`: report 96,
   Theorem 1, equation (2.1), for every finite simple shape and every fixed
   real `p > 0`.
2. `GraphMatrices.Classification.expected_dense_sign_classification`: the
   expected-norm specialization, equation (2.2), expressed at the equivalent
   scale using `log(2*n)`.
3. `GraphMatrices.Classification.classification_logarithmic_exponent`: the
   exponent is `b/2` for a natural number `b`, so it is a nonnegative
   half-integer.

The first statement quantifies `H` and `p` before the positive constants and
dimension threshold. Its bounds therefore allow dependence on the fixed
shape and moment order, while requiring a common pair of constants for all
large enough `n`. The lower constant is strictly positive; `c <= C` then
makes the upper constant positive too. There is no restriction to integer
moments or to `p >= 1`. There is no uniformity claim for growing shapes or
growing moment orders, and no sharp leading constant is asserted.

## Definition correspondence

I compared the Challenge definitions with `GraphMatrices/ClassificationTarget.lean`
and the substantive files that define their dependencies.

| Aspect | Checked Challenge meaning |
|---|---|
| Shape | A finite simple graph on `Fin vertexCount`, with two embeddings specifying ordered boundaries. Their ranges may overlap; their lengths may differ; either or both may be empty. |
| Matrix entries | A finite sum over all role functions, retaining exactly the functions injective across the entire graph and agreeing with both boundary tuples. Each abstract edge contributes once to the product, with coefficient one and no normalization. |
| Incompatible boundaries | Both boundary constraints apply to the same role function. They force zero for a shared role assigned two labels or distinct roles assigned the same label. |
| Sign law | Actual masses on the finite Boolean coordinate space. Each bit has mass `1/2`; the product law multiplies those masses and proves total mass one. Coordinates are unordered pairs of distinct labels. |
| Shared ambient input | All graph edges evaluate the same symmetric sign assignment. The diagonal is explicitly zero; extending the off-diagonal bits adds only unused diagonal bits. |
| Norm | The continuous linear operator between Euclidean coordinate spaces associated to the literal matrix. It is not an entrywise matrix norm or a bound certificate. |
| Boundary indexing | All functions index the matrix. Noninjective tuples give zero rows or columns; the substantive development proves equality of this norm with the injective-tuple convention in the report. |
| Separators | Deleting the separator leaves no reachable pair of surviving boundary roles. Reachability includes length-zero paths, so every common boundary role must belong to a separator. Boundary roles may be deleted. |
| Minimum | `Nat.find` is applied to an explicitly inhabited separator-cardinality set. `minimumSeparators` contains every separator of the minimum cardinality. |
| Logarithmic count | The number of actual connected components after deletion that miss both boundaries and have an original graph edge to the separator, maximized over all minimum separators. Original boundary-free components are not incorrectly charged a logarithm. |
| Polynomial exponent | Real arithmetic computes `(number of roles + isolated interior count - minimum separator size)/2`. There is no natural-number truncation of the subtraction. |
| Moment and scale | The literal finite expectation of the norm raised to `p`, followed by real exponent `1/p`; the scale is `n^f * log(2*n)^g` using real powers. |

Empty shapes remain valid `Shape` values. Their boundary embeddings force
empty boundaries, and the graph matrix has its single empty embedding with
empty edge product one. An empty set of random coordinates still has one
Boolean function as outcome. Small dimensions can lack injective embeddings;
this does not make the eventual statement vacuous because the natural-number
tail above any finite threshold is unbounded. No connectivity, boundary-core,
non-isolation, attachment, or nonemptiness assumption is imposed on the main
theorem.

## Import separation and proof holes

The Challenge has six explicit imports, all under `Mathlib`:

```text
Mathlib.Analysis.CStarAlgebra.Matrix
Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
Mathlib.Combinatorics.SimpleGraph.Finite
Mathlib.Data.Fintype.Powerset
Mathlib.Data.Fintype.BigOperators
Mathlib.Tactic
```

`lake env lean --deps Challenge.lean` resolved those imports to the Mathlib
dependency and Lean's `Init`. I also loaded the compiled Challenge alone and
inspected Lean's actual environment header, which records direct and
transitive imports. It contained 4,630 modules including `Challenge` itself,
with roots `Init`, `Lean`, `Std`, `Aesop`, `Batteries`, `Mathlib`, `ImportGraph`,
`Qq`, `Plausible`, `LeanSearchClient`, `ProofWidgets`, and `Lake`. The check
rejected imports equal to `Solution` or prefixed by `GraphMatrices`; none
occurred. The `GraphMatrices` declarations in Challenge are defined there,
not imported from the substantive proof.

The three advertised theorem bodies are the only deliberate `sorry` holes in
the Challenge. Its probability normalization, symmetry, and separator
existence lemmas have actual proofs. Its model definitions have no holes or
estimate hypotheses. The Solution imports only
`GraphMatrices.FullClassification`, which supplies the three completed
declarations in the separate environment. It does not import Challenge and
contains no substitute model or new axiom.

This review establishes the observed semantic correspondence and import
separation. It does not replace Comparator's comparison of the separate
elaborated environments or the Solution's proof audit. The current comparison
logs, rather than this note, determine whether that mechanical step passed.

## Reviewed source fingerprints

| File | SHA-256 |
|---|---|
| `Challenge.lean` | `411920E886D2C28FF361C6F7245A49BDFB1AB9C8ED42A50A9C204F864000C851` |
| `Solution.lean` | `E58C21E1E0190E97513100CF13E9B4813F16A7AA94F58A852A21E384125C222F` |

The Challenge was being prepared in parallel. This review includes the
corrected implicit parameter order `{α ι : Type*}` for
`FiniteLaw.independentProduct`. I subsequently rechecked the explicit
`{n r s : ℕ} {α : Type*} [Fintype α] [DecidableEq α]` parameter order in
`signGraphMatrix` and `OffDiagonalModel.offDiagonalGraphMatrix` in the final
251-line source. Those edits align declaration signatures with the Solution;
their argument types, defining bodies, and mathematical meaning are unchanged.
The import list is unchanged. The source fingerprints above identify this
rechecked version. Later changes require corresponding rechecking.

## Engineering follow-up after workflow run 6 — 8 September 2026

The independent semantic review above is preserved as a historical review of
the 251-line source and its recorded fingerprint. This follow-up was prepared
by the agent that made the structural comparison correction; it is not a new
independent or external human review of the mathematical proof.

GitHub workflow run 6 reached Comparator and rejected
`GraphMatrices.logarithmicExponent` because a generated numeral proof constant
did not match the separately compiled Solution. The earlier local diagnostic
had reported three structurally different definition bodies and accepted
`rfl` equalities between the numeral witnesses. Those equalities do not satisfy
Comparator's stricter requirement that the exported constants match.

The corrected Challenge is 270 lines and 12,789 bytes, with SHA-256
`9358C3B53246440095F6A2D96EBACF1719BF3A5887D43BA6C7D3E01615E7141E`.
It explicitly proves the two numeral witnesses
`GraphMatrices.polynomialExponent._proof_1` and
`GraphMatrices.Classification.Shape.rate._proof_1` using the same concrete
proof terms as the Solution and narrowly scoped local instances. Its formulas,
quantifier order, six Mathlib-only imports, and three advertised theorem stubs
are unchanged. The substantive `GraphMatrices` proof modules and `Solution.lean`
were not changed by this correction.

`lake build Challenge` and the layout validator pass. The strengthened local
Lean diagnostic compares 104 declaration signatures and all 95 non-headline
declaration bodies, including helper theorem proofs; both mismatch counts are
zero. Only the three explicit advertised theorem bodies are excluded. The
check now exits nonzero on missing declarations or signature/body differences.
The initial local check normalized universe parameter names. A subsequent
comparison using the actual pinned exporter and Comparator parser exposed
five literal universe-name differences that the normalization had hidden.
The final source explicitly fixes the names in `FiniteLaw.independentProduct`,
`euclideanOperator`, `spectralNorm`, `signGraphMatrix`, and
`OffDiagonalModel.offDiagonalGraphMatrix`. Their universe-polymorphic
mathematical meanings and parameter order are unchanged. The tracked local
check now requires literal universe-name equality, with no universe renaming;
it still reports 104 matching signatures and 95 matching non-headline bodies.
A separate raw-environment audit reports zero universe or declaration-metadata
differences. Actual exported-constant comparison of this final fingerprint
subsequently passed the pinned Comparator's `compareAt` and `checkAxioms`
functions using the pinned exporter and parser. This native diagnostic did
not perform sandbox orchestration, NanoDa, or kernel replay; see the separate
full Linux workflow for those checks.

See `challenge-signature-review.md` and
`verification/diagnostics/signature_body_review.lean` for the method and its
limits. These results do not establish a successful full Comparator or NanoDa
run; that status requires the actual verification output.
