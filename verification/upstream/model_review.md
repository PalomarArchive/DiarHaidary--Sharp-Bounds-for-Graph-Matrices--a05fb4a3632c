# Independent model and trust review

Reviewed on 8 September 2026 by the creation/scalar agent, independently of the final theorem assembly. This review inspected definitions and their interfaces, rather than re-proving the analytic argument. No active Lean source was edited.

**Finding:** I found no semantic weakening, empty-domain loophole, artificial norm, degenerate probability law, or kernel shortcut in the reviewed model. The target is the fixed-positive-moment classification for the actual globally injective dense symmetric sign graph matrix.

## Literal graph matrix

`GraphMatrices/GraphMatrix.lean`, definition `graphMatrix`, sums over **all functions from the complete role type to `Fin n`** and retains a summand exactly when the function is globally injective and agrees with both boundary tuples. Thus injectivity includes interior–interior, interior–boundary, and distinct cross-boundary roles. It is not merely separate injectivity on the two boundaries.

The monomial is the product over `G.edgeFinset`, with coefficient one and no scaling or normalization. `G` is Mathlib's `SimpleGraph`: edges are undirected, loops are excluded, and a finite edge set includes every edge once. `edgeWeight` is the symmetric lift of `W (φ a) (φ b)` to the unordered pair. Every edge reads the same ambient random matrix.

`Classification.Shape` uses two independent embeddings into `Fin vertexCount`. This encodes ordered boundaries with no repetition within either boundary. The embeddings need not have disjoint ranges, their lengths can differ, and either can be empty. For an overlapping role, both boundary restrictions use the same value of the global function. The theorems `graphMatrix_zero_of_shared_vertex_mismatch` and `graphMatrix_zero_of_cross_collision` confirm the two relevant collision conventions.

The stored matrix has all boundary functions as indices. This does not enlarge its norm: noninjective boundary tuples index identically zero rows or columns, and `InjectiveBoundaryNorm.spectralNorm_injectiveBoundaryGraphMatrix`—whose actual namespace is `GraphMatrices`—proves exact equality with the matrix indexed only by injective boundary tuples.

## Actual Euclidean norm

`SpectralNorm.lean` defines `euclideanOperator A` as the continuous linear map associated to `Matrix.toEuclideanLin A`, with domain and codomain `EuclideanSpace ℝ` on the column and row index types. `spectralNorm A` is its operator norm. The coordinate action is proved to be `∑ j, A i j * x j`.

This is the Euclidean operator norm of the literal matrix. It is neither the default entrywise matrix norm nor a combinatorial certificate defined to equal the desired bound. The checked `spectralNorm_eq_l2Operator` bridge also identifies it with Mathlib's explicitly scoped L2 operator norm. Rectangular matrices and zero-dimensional coordinate spaces use the same definition.

## Actual independent signs and normalization

`OffDiagonalModel.EdgeCoordinate n` is the subtype of `Sym2 (Fin n)` consisting of non-diagonal unordered pairs. Therefore `(i,j)` and `(j,i)` are one coordinate, and diagonal bits are absent from the primary probability space.

`SignGraphDegree.fairBitLaw` gives each Boolean value mass `1/2`. `independentSignLaw` is `FiniteLaw.independentProduct` of these laws. The product construction defines the weight of an assignment as the literal product of its coordinate weights and proves that the total weight is one by finite product/sum factorization. Thus all `2^|E|` sign assignments have the same positive mass, `2^(-|E|)`, and all coordinates are mutually independent. Independence is a consequence of this construction, not an unconstrained hypothesis attached to an arbitrary distribution.

`FiniteLaw` requires nonnegative weights and total weight one. `FiniteLaw.expect` is the actual weighted finite sum. `independentSignLaw_expect_eq_walsh` identifies it with the uniform Walsh average, whose denominator is `2^|E|`; there is no division by a possibly zero sample-space cardinality.

`Walsh.sign true = 1` and `Walsh.sign false = -1`. `signInput` explicitly sets `W i i = 0`. `offDiagonalInput` supplies arbitrary fixed fillers only to the already unused diagonal positions, and `offDiagonalInput_apply_ne` shows that every off-diagonal entry is exactly its assigned sign. `offDiagonalGraphMatrix` unfolds to the same `graphMatrix` with this input.

## Vacuity and degenerate cases

- The sign sample space is always inhabited: functions from any edge-coordinate type to `Bool` exist, even when the coordinate type is empty. With no coordinates, there is one assignment with mass one. This does not create a zero-mass expectation.
- An empty role graph forces both boundary domains to be empty, so each boundary-function index type is a singleton. `EmptyShape.lean` proves that the actual matrix is the scalar one, its norm and moments are one, and both exponents are zero. It is not treated as an empty zero matrix.
- When `n` is too small for a global injective role assignment, the literal matrix can be zero. The target is eventual in `n`; it does not make an invalid positive lower claim at every small dimension. A natural-number tail `∀ n≥N` is nonempty and unbounded, so the asymptotic claim cannot be made vacuous by the choice of `N`.
- The target imposes no boundary-core, nonempty-boundary, non-isolated-interior, or connectedness assumption on `Shape`. Rootless components and isolated interiors remain within its quantifiers. `IsolatedInteriorReduction.lean` separately provides their exact falling-factorial factor; it does not remove them from the statement.
- Constants `c,C` are finite real numbers, with `0<c` and `c≤C`. For every `n>0`, the rate is strictly positive. Thus the lower statement cannot be satisfied by setting the comparison constant to zero or the scale identically to zero.

## Exponents and quantifiers

`Separates` forbids reachability between surviving boundary roles in the induced graph outside a separator. Reachability includes length-zero paths, so shared boundary roles must be in the separator. Boundary vertices may be selected. The minimum exists because the full vertex set separates; `minimumSeparators_nonempty` prevents an empty-family maximum.

`isolatedInteriorCount` counts precisely roles outside both boundaries with no neighbor. `attachedFloatingCount` counts actual connected components of the deleted graph that miss both boundaries and have an original edge to the separator. These component types are finite because the role type is finite, so `Nat.card` is not being used on an uncontrolled infinite type. The logarithmic exponent is half the maximum of this count over **all** minimum separators. Globally boundary-free components with no separator attachment are not charged a logarithm.

The polynomial exponent is `(h+i0-s)/2` with subtraction in the reals. The scale uses real powers `n^f * log(2n)^g`. `Shape.normMoment p n` is exactly `(E ‖M‖^p)^(1/p)`. `FullClassificationStatement` quantifies every fixed real `p>0`, then constants and a dimension threshold depending on the shape and `p`. There is no restriction to even, integer, or at-least-one moments, and no graph norm estimate is assumed in the target.

The primary target does **not** by itself formalize the report's stronger uniform growing-moment bounds, almost-sure assertions, or limited-independence corollary. A completed proof of this target certifies the fixed-positive-moment classification and its expectation specialization. Final delivery should preserve this scope distinction.

## Kernel and source trust checks

The source scan covered all 154 `GraphMatrices/*.lean` files present at the scan time. Searches found no `sorry`, `admit`, `sorryAx`, declared axioms, `native_decide`, `mkSorry`, `ofReduceBool`, `ofReduceNat`, `implemented_by`, external implementation attributes, unsafe declarations, custom elaborator declarations, or kernel/trust-level disabling options. Broader word searches produced ordinary comments and a theorem named `constant`; those were inspected and are not shortcuts. Increased heartbeat limits and elaborator transparency options affect proof elaboration, not the propositions or kernel trust boundary.

A separate Lean invocation imported the reviewed modules and printed the dependencies of `graphMatrix`, `spectralNorm`, `independentSignLaw`, `independentSignLaw_expect_eq_walsh`, `spectralNorm_injectiveBoundaryGraphMatrix`, `graphNorm_of_isEmpty`, and `FullClassificationStatement`. Each listed only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The configured versions are Lean `v4.33.0` and Mathlib `v4.33.0`. This review does not substitute for recompiling the completed final theorem and auditing that theorem's dependency closure. Final assembly was still being integrated during this review; a proposition definition and conditional assembly lemma alone are not a verified endpoint.

### Reviewed source fingerprints

SHA-256 at review time:

| File | SHA-256 |
|---|---|
| `ClassificationTarget.lean` | `74916769213948F861CB89D6EF7482FFBF9E593CFE8C13643274930EE4BEB575` |
| `GraphMatrix.lean` | `3F00400D36C5D08E4C6A802617726830F61D4A41222313D034CF56ACA98F622C` |
| `SpectralNorm.lean` | `D2B800FF6F8E209B09BC59D5F03419311358765DB14B686721BEA126967BD43D` |
| `FiniteProbability.lean` | `BCEB39E64EDEB1ADCE65FFF13FA92E084CA25DC7CD0DC0997B078C387B948DE7` |
| `SignGraphDegree.lean` | `1DEA2F53A01789557E03D3C356FFEDBCA869989D25BF54B9142F04267FBC9C28` |
| `OffDiagonalModel.lean` | `5F19F401B5C51A38EC340364D512AB0D11F5E4A6FB46B3080CCA5F8D19B4E36F` |
| `InjectiveBoundaryNorm.lean` | `947A6A5EAF750962005F6B350D81D0045AF38CC71E188A4C9F72C1CC8F8A11E9` |
| `Separators.lean` | `FE3C3EE5E19B201C99E2028A35C131E0673675D16D8ECC20B514324E17738B03` |
| `FloatingComponents.lean` | `A4169FDB5240A067BD2DC9A0ABDF13D51E8A5DAB46BC2F557E3268F292BF1BF2` |
| `EmptyShape.lean` | `6EE9374127F9B3FF8F71D926FAB1CA5A540C0BD890FF7189B28BCDA6DA8043BC` |
