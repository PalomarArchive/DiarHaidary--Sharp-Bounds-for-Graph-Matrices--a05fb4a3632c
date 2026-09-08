# Sharp Bounds for Graph Matrices

This repository contains the completed fixed-shape graph-matrix formalization in a Palomar Challenge/Comparator layout. The main theorem covers every finite simple shape and every fixed positive real moment order. The project metadata, sources, authorship, automation disclosures, and review status are recorded in [formalization.yaml](formalization.yaml). This repository is licensed under the [MIT License](LICENSE).

## The statement and proof are separate

- **[Challenge.lean](Challenge.lean)** is the small independent statement a mathematician can read. It imports only Mathlib and spells out the graph matrix, independent sign law, Euclidean operator norm, minimum separators, attached floating components, and asymptotic quantifiers. Its three theorem stubs are deliberate Challenge holes; its mathematical definitions are explicit.
- **[Solution.lean](Solution.lean)** imports the actual completed proof development. It does not import Challenge and has no theorem stubs.
- **[GraphMatrices/](GraphMatrices/)** contains the complete substantive proof, copied byte-for-byte from the verified Lean project. The endpoint is in [FullClassification.lean](GraphMatrices/FullClassification.lean).
- **[comparator.json](comparator.json)** selects the corresponding declarations in these two independent environments. Ordinary definition dependencies are compared recursively; the configuration has no definition holes.

The two environments deliberately use the same qualified declaration names. Do not import Challenge and Solution into a single Lean module: their independent definitions are what Comparator compares.

## Compared results

1. `GraphMatrices.Classification.full_dense_sign_classification`: for every fixed finite simple shape and every fixed real p>0, the positive-p size of the actual injective sign graph-matrix norm has matching upper and lower bounds at

       n^((h+i0-s)/2) * log(2n)^(b*/2).

2. `GraphMatrices.Classification.expected_dense_sign_classification`: the expected-norm specialization.
3. `GraphMatrices.Classification.classification_logarithmic_exponent`: the logarithmic exponent is a nonnegative half-integer.

Here s is the minimum boundary-separator size, i0 counts isolated interior roles, and b* is the maximum attached floating-component count over all minimum separators. Boundaries may overlap, differ in size, or be empty. Empty shapes and original boundary-free components are included. The scope is the fixed-p classification, not the separate growing-moment, tail, or asymptotic limited-independence corollaries.

## Local checks

The pinned toolchain is Lean 4.33.0 with Mathlib v4.33.0 at the exact revision in `lake-manifest.json`. `lakefile.lean` registers the proof library, Challenge, and Solution as separate default build targets.

```powershell
lake build
./verify_full.ps1
```

The intentional Challenge stubs produce warnings when Challenge is built. The full proof audit imports only the solution development and rejects proof holes or nonstandard axioms in that proof. Its permitted transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The independent Comparator/NanoDa workflow and its pinned tool dependencies are documented in [docs/tooling.md](docs/tooling.md). That check is separate from a successful Lean build or the existing axiom audit. Consult the saved verification logs for what has actually run locally.

## Review records

- [docs/challenge-review.md](docs/challenge-review.md): independent comparison of the Challenge with the intended model and theorem.
- [docs/provenance.md](docs/provenance.md): mathematical sources, reused infrastructure, automation, and review history.
- [docs/proof-map.md](docs/proof-map.md): the substantive proof chain.
- [verification/source-copy.json](verification/source-copy.json): hashes confirming that all 154 substantive Lean modules were copied unchanged.
- [verification/full_classification.json](verification/full_classification.json): the main proof's local build and endpoint audit result in this directory.
- `verification/upstream/`: historical verification and reviews from the original Lean directory, explicitly separated from checks of this layout.

The generated `.lake/` cache is excluded from Git. For convenience, this Windows working copy reuses the already installed dependency cache through a local junction; the committed Lake configuration uses pinned Git dependencies and does not depend on that junction. A fresh checkout should run `lake exe cache get` before building. Linux verification needs Linux-built tools and artifacts.

[Palomar's instructions](https://palomar-registry.org/how-to-submit) describe the eventual public-repository, exact-commit, metadata, and licensing requirements. Those submission steps are outside this local layout conversion.
