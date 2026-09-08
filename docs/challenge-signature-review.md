# Challenge / Solution signature review

Reviewed locally on 8 September 2026. **This is not a completed Comparator or NanoDa run.**

## Frozen statement surface

- `Challenge.lean`: 251 lines; SHA256 `411920E886D2C28FF361C6F7245A49BDFB1AB9C8ED42A50A9C204F864000C851`.
- `Solution.lean`: SHA256 `E58C21E1E0190E97513100CF13E9B4813F16A7AA94F58A852A21E384125C222F`.
- Challenge imports six Mathlib modules and no project module. The independent closure review is in `challenge-review.md`.
- Solution imports `GraphMatrices.FullClassification`, supplying the original proved declarations without importing Challenge or redeclaring its mathematical objects.
- Both modules compile under the copied project's Lean v4.33.0 and pinned Mathlib environment. Challenge has exactly three intentional headline theorem stubs; all its definitions and its three elementary helper theorems have explicit values or proofs.

## Comparator configuration

The advertised `theorem_names` are exactly:

1. `GraphMatrices.Classification.full_dense_sign_classification`
2. `GraphMatrices.Classification.expected_dense_sign_classification`
3. `GraphMatrices.Classification.classification_logarithmic_exponent`

Use `definition_names: []`. In Comparator this field denotes definitions whose values are deliberately left unspecified, not ordinary fixed definitions to compare. This Challenge has **no definition holes**. Comparator recursively compares the fixed definitions used by the advertised theorem statements.

The other explicit Challenge theorems are the proved helpers `GraphMatrices.signInput_symmetric`, `GraphMatrices.separates_univ`, and `GraphMatrices.exists_separator_card`. They are not separate advertised research results.

The complete ordinary definition/abbreviation inventory is:

- `GraphMatrices.FiniteLaw`: `expect`, `independentProduct`.
- `GraphMatrices`: `fairBitLaw`, `independentSignLaw`, `signInput`, `edgeWeight`, `graphMatrix`, `signGraphMatrix`, `euclideanOperator`, `spectralNorm`, `outsideGraph`, `Separates`, `minimumSeparatorSize`, `IsMinimumSeparator`, `minimumSeparators`, `IsFloating`, `IsAttached`, `IsAttachedFloating`, `attachedFloatingCount`, `maximumAttachedFloatingCount`, `isolatedInteriors`, `isolatedInteriorCount`, `polynomialExponent`, `logarithmicExponent`.
- `GraphMatrices.Walsh`: `sign`.
- `GraphMatrices.OffDiagonalModel`: `EdgeCoordinate`, `extendSigns`, `offDiagonalGraphMatrix`.
- `GraphMatrices.Classification.Shape`: `leftVertices`, `rightVertices`, `f`, `g`, `rate`, `randomNorm`, `expectedNorm`, `normMoment`.
- `GraphMatrices.Classification`: `FullClassificationStatement`, `ExpectedClassificationStatement`.

The two structures are `GraphMatrices.FiniteLaw` and `GraphMatrices.Classification.Shape`, with their ordinary generated constructors, projections and eliminators. All 38 definitions/abbreviations and both structures are fixed, not solution-selected objects.

## Checks performed

A local Lean diagnostic loaded the Challenge and Solution as separate environments. It checked every `GraphMatrices.`-prefixed declaration in the Challenge environment, including generated structure declarations and auxiliaries, against the same qualified name in Solution. Universe parameters were renamed consistently by position; binder names and expression metadata were erased. Argument order, binder kind, constants, universe structure and expression structure were retained.

**Result: 102 declaration signatures compared; zero mismatches.**

This check caught and corrected implicit-parameter order differences in the initial draft of `FiniteLaw.independentProduct`, `signGraphMatrix`, and `OffDiagonalModel.offDiagonalGraphMatrix`. The frozen version above has the original parameter order.

The same diagnostic compared 63 definition bodies (including generated definitions). Sixty were structurally identical after the same normalization. The only three structural differences were in `polynomialExponent`, `logarithmicExponent`, and `Classification.Shape.rate`: the compiler reused a different generated proof of `(1 + 1).AtLeastTwo` while elaborating the numeral `2`. No arithmetic operation or mathematical argument differed. Both relevant equalities were independently accepted by Lean with `rfl`:

```lean
example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.polynomialExponent._proof_1 := rfl
example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.Classification.Shape.rate._proof_1 := rfl
```

These auxiliary names are compiler-generated and unstable across refactors; they are recorded only to explain this frozen snapshot's diagnostic result. They are not used as submission API.

The executable diagnostic sources, captured outputs, exit status, and a short
rerun command are preserved under `verification/diagnostics/`. They remain
separate from Challenge, Solution, and the Lake build targets.

## Confidence and limits

The signature audit, explicit-body comparison, proof-irrelevance checks, native module builds, and independent semantic review provide strong local evidence that the standalone statement is the one proved by the copied development. They do not reproduce Comparator's sandboxed export, dependency comparison, kernel replay, or independent NanoDa replay. The strict local Comparator runner stopped at the host sandbox preflight; actual Comparator verification has **not been executed** and must not be reported as passed.

The advertised mathematics remains precisely the fixed-positive-moment classification and its expectation/half-integer corollaries. Uniform logarithmic moment ranges, upper-tail corollaries and finite-independence extensions are not additional advertised Challenge theorems.

References: [Palomar submission requirements](https://palomar-registry.org/how-to-submit), [Comparator configuration and definition holes](https://github.com/leanprover/comparator/blob/master/README.md), and the copied source `GraphMatrices/FullClassification.lean`.
