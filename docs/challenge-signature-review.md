# Challenge / Solution signature review

Updated locally on 8 September 2026 after GitHub workflow run 6 rejected a generated numeral witness. **This review does not establish a successful full Comparator or NanoDa run.**

## Frozen statement surface

- `Challenge.lean`: 270 lines, 12,789 bytes; SHA256 `9358C3B53246440095F6A2D96EBACF1719BF3A5887D43BA6C7D3E01615E7141E`.
- `Solution.lean`: SHA256 `E58C21E1E0190E97513100CF13E9B4813F16A7AA94F58A852A21E384125C222F`.
- Challenge imports six Mathlib modules and no project module. The historical independent semantic and closure review, followed by a separately labeled engineering update, is in `challenge-review.md`.
- Solution imports `GraphMatrices.FullClassification`, supplying the original proved declarations without importing Challenge or redeclaring its mathematical objects.
- Both modules compile under the copied project's Lean v4.33.0 and pinned Mathlib environment. Challenge has exactly three intentional headline theorem stubs; all its definitions, its three elementary helper theorems, and its two explicit numeral-witness theorems have concrete values or proofs.

## Comparator configuration

The advertised `theorem_names` are exactly:

1. `GraphMatrices.Classification.full_dense_sign_classification`
2. `GraphMatrices.Classification.expected_dense_sign_classification`
3. `GraphMatrices.Classification.classification_logarithmic_exponent`

Use `definition_names: []`. In Comparator this field denotes definitions whose values are deliberately left unspecified, not ordinary fixed definitions to compare. This Challenge has **no definition holes**. Comparator recursively compares the fixed definitions used by the advertised theorem statements.

The other explicit Challenge theorems are the proved helpers `GraphMatrices.signInput_symmetric`, `GraphMatrices.separates_univ`, and `GraphMatrices.exists_separator_card`. The two additional proved numeral witnesses are `GraphMatrices.polynomialExponent._proof_1` and `GraphMatrices.Classification.Shape.rate._proof_1`. These five helpers are not separate advertised research results, and their bodies are not excluded from the local comparison.

The complete ordinary definition/abbreviation inventory is:

- `GraphMatrices.FiniteLaw`: `expect`, `independentProduct`.
- `GraphMatrices`: `fairBitLaw`, `independentSignLaw`, `signInput`, `edgeWeight`, `graphMatrix`, `signGraphMatrix`, `euclideanOperator`, `spectralNorm`, `outsideGraph`, `Separates`, `minimumSeparatorSize`, `IsMinimumSeparator`, `minimumSeparators`, `IsFloating`, `IsAttached`, `IsAttachedFloating`, `attachedFloatingCount`, `maximumAttachedFloatingCount`, `isolatedInteriors`, `isolatedInteriorCount`, `polynomialExponent`, `logarithmicExponent`.
- `GraphMatrices.Walsh`: `sign`.
- `GraphMatrices.OffDiagonalModel`: `EdgeCoordinate`, `extendSigns`, `offDiagonalGraphMatrix`.
- `GraphMatrices.Classification.Shape`: `leftVertices`, `rightVertices`, `f`, `g`, `rate`, `randomNorm`, `expectedNorm`, `normMoment`.
- `GraphMatrices.Classification`: `FullClassificationStatement`, `ExpectedClassificationStatement`.

The two structures are `GraphMatrices.FiniteLaw` and `GraphMatrices.Classification.Shape`, with their ordinary generated constructors, projections and eliminators. All 38 definitions/abbreviations and both structures are fixed, not solution-selected objects.

## Current structural checks

The executable diagnostic `verification/diagnostics/signature_body_review.lean` loads Challenge and Solution as separate environments. It checks every `GraphMatrices.`-prefixed declaration in the Challenge environment, including generated structure declarations and auxiliaries, against the same qualified name in Solution. Universe parameter names must match literally; no universe renaming is performed. Binder names and expression metadata are erased. Argument order, binder kind, constants, universe structure, and expression structure are retained. No reduction, proof irrelevance, or constant-name substitution is used to make bodies agree.

**Result: 104 declaration signatures compared; zero mismatches. All 95 non-headline declaration bodies compared; zero structural differences.**

The body check uses `ConstantInfo.value? (allowOpaque := true)`, so it includes helper theorem proofs and opaque bodies as well as ordinary definitions. It excludes exactly the bodies of the three advertised theorem stubs listed above; their signatures are still checked. It rejects a missing advertised theorem or missing same-name Solution declaration, a signature difference, either side lacking the other's body, or a body difference. Any such failure makes `lake env lean verification/diagnostics/signature_body_review.lean` exit nonzero.

`lake build Challenge` and `python scripts/validate_comparator.py` also pass for the source fingerprint above. Challenge still imports only the same six Mathlib modules and contains exactly three intentional `sorry` stubs. The two explicit numeral witnesses use the concrete proof term `@Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)` and narrow local-instance scopes. Five declaration headers additionally pin the universe parameter names used by the separately compiled Solution. The mathematical formulas and the substantive proof development were not changed.

The diagnostic and captured output are under `verification/diagnostics/` and remain separate from Challenge, Solution, and the Lake build targets. The existing `run.ps1` invokes this strengthened check and the earlier numeral-proof equality diagnostic. These are local diagnostics, not an independent proof checker.

## Historical result and the run 6 correction

The original 251-line snapshot, SHA256 `411920E886D2C28FF361C6F7245A49BDFB1AB9C8ED42A50A9C204F864000C851`, matched 102 declaration signatures. That review also corrected implicit-parameter order differences in the first draft of `FiniteLaw.independentProduct`, `signGraphMatrix`, and `OffDiagonalModel.offDiagonalGraphMatrix`.

The original body diagnostic inspected only 63 ordinary definition bodies and printed, without failing, three structural differences: `polynomialExponent`, `logarithmicExponent`, and `Classification.Shape.rate`. Lean had reused `fairBitLaw._proof_1` while elaborating the real numeral `2` in the single Challenge module, whereas the separate Solution source modules used their own generated numeral witnesses. Both equalities below were accepted by Lean with `rfl`:

```lean
example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.polynomialExponent._proof_1 := rfl
example : GraphMatrices.fairBitLaw._proof_1 =
    GraphMatrices.Classification.Shape.rate._proof_1 := rfl
```

Those equalities explain the mathematical equivalence but do not meet Comparator's stricter structural comparison. GitHub workflow run 6 reached the actual comparison and rejected `GraphMatrices.logarithmicExponent` with `Const does not match between challenge and target`. Treating the earlier `rfl` checks as sufficient evidence for that step would have been incorrect.

The 270-line Challenge explicitly proves the two witness declarations under the source-module names and uses each only in the appropriate local scope. Both the witnesses' names and their proof bodies now match the corresponding Solution declarations. The witnesses have no analytic content; they certify that the natural number `1 + 1` is at least two. Their names depend on the pinned source and compiler, so future refactors require rerunning the structural check. The historical semantic review is retained unchanged before its clearly labeled follow-up in `challenge-review.md`.

## Literal universe names in the exported comparison

After the numeral correction, a local diagnostic using the actual pinned exporter and Comparator parser exposed another strict mismatch at `GraphMatrices.OffDiagonalModel.offDiagonalGraphMatrix`. The earlier diagnostic had renamed universe parameters by position before comparing expressions; that normalization concealed a distinction preserved in the exported constants. The actual exported comparison identified exactly five declarations with differing literal universe names:

| Declaration | Earlier Challenge names | Solution names |
|---|---|---|
| `FiniteLaw.independentProduct` | `[u_1, u_2]` | `[u_1, u_3]` |
| `euclideanOperator` | `[u_2, u_3]` | `[u_1, u_2]` |
| `spectralNorm` | `[u_2, u_3]` | `[u_1, u_2]` |
| `signGraphMatrix` | `[u_2]` | `[u_1]` |
| `OffDiagonalModel.offDiagonalGraphMatrix` | `[u_2]` | `[u_1]` |

The final source pins these names with explicit universe parameters and `Type u_1` annotations in the five headers. These are names for the same universe-polymorphic parameters, with no change to their ordering, constraints, argument types up to renaming, or mathematical meaning. The tracked diagnostic now requires literal `levelParams` equality and compares expressions without universe-name normalization. Its only body exclusions remain the three explicit advertised theorem stubs.

A separate raw-environment audit found zero remaining literal-universe, alpha-expression, declaration-kind, reducibility-hint/height, safety, mutual-block, or inductive/constructor/recursor metadata differences. That local audit is not a substitute for comparing the exported constants or replaying proofs.

**Actual exported-constant comparison of the final fingerprint: passed locally.** The project-toolchain exporter at `15f6055e299ad5b89345e533cc2192f4cc00f659` exported the same declaration roots used by CI. Comparator at `575674928e239f5bc452aab72d1dd7b0f1326494`, using its pinned parser and Lean v4.34.0-rc1, accepted both `Comparator.compareAt` and `Comparator.checkAxioms` on those exports. This native Windows diagnostic called the unmodified comparison and axiom-traversal functions directly; it did not run sandbox orchestration, NanoDa, or kernel replay. The complete Linux workflow remains a separate required check.

## Confidence and limits

The current signature and all-body diagnostic, native build, and historical semantic review support the correspondence of the standalone statement to the copied development. They do not reproduce Comparator's full exported-constant comparison, sandboxed execution, kernel replay, or independent NanoDa replay. The initial strict local runner stopped at host sandbox preflight; later GitHub run 6 executed the actual comparison and failed as described above. This note records the source correction and local diagnostics only. A successful full Comparator/NanoDa result must be established by its own verification logs and must not be inferred from this review.

The advertised mathematics remains precisely the fixed-positive-moment classification and its expectation/half-integer corollaries. Uniform logarithmic moment ranges, upper-tail corollaries and finite-independence extensions are not additional advertised Challenge theorems.

References: [Palomar submission requirements](https://palomar-registry.org/how-to-submit), [Comparator configuration and definition holes](https://github.com/leanprover/comparator/blob/master/README.md), and the copied source `GraphMatrices/FullClassification.lean`.
