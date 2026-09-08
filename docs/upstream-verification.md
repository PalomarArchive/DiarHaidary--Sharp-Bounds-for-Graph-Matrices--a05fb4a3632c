# Verification record: full fixed-moment classification

**Final verification passed on 8 September 2026 at 16:07 UTC.** The whole-project build completed successfully (3,782 Lake jobs). All 2,565 exported theorem declarations, including generated auxiliary declarations, passed the transitive-axiom audit. The exact unconditional endpoint passed, and `verification/full_classification.json` records `status: complete`. The source set contains 154 Lean modules.

The delivered main theorem is:

    GraphMatrices.Classification.full_dense_sign_classification
      : GraphMatrices.Classification.FullClassificationStatement

It proves report 96 equation (2.1) for the literal independent dense sign graph matrix, for every fixed finite simple shape and every fixed real p>0. Its expected-norm specialization is `expected_dense_sign_classification`.

The theorem's type contains no auxiliary analytic, counting, independence, separator-factorization, or lower-bound hypotheses. All such ingredients are proved and instantiated in the dependency chain. The exact type is checked by `FullClassificationAudit.lean`, rather than inferred from the theorem's name or a successful build of some helper files.

The endpoint dependency check accepts exactly these standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

There are no project axiom declarations or proof holes in the checked source set. The independent source review also looked for native evaluation shortcuts, custom proof elaborators, external implementations, and kernel-check bypasses; none were found in the project modules.

## Reproducible evidence

Run `./verify_full.ps1` from the project root. It writes:

- `verification/build.log`: whole-project Lake build output.
- `verification/axioms.log`: transitive axiom checks for all exported project theorems.
- `verification/manifest.json`: source hashes, pinned toolchain/revision, and project verification outcome.
- `verification/full_classification.log`: exact final theorem type/dependency check.
- `verification/full_classification.json`: the completion certificate, written with status `complete` only when all required checks succeed.

The definitive current verification result is the machine-generated certificate, not this explanatory record. Earlier manifests and development notes are retained as historical records.

## Statement and model review

`verification/statement_review.md` compares the formal target against the source report's definitions and quantifiers. `verification/model_review.md` independently inspects the actual graph matrix, Euclidean operator norm, normalized independent fair-sign law, empty cases, and source trust boundary. Both reviews found the target faithful to the fixed-moment classification.

The proof handles overlapping and empty boundaries, unequal boundary sizes, isolated interior vertices, original components missing both boundaries, and the empty shape. Bounds are eventual in dimension, as required; no false small-dimension lower claim is introduced.

The stronger growing-p, upper-tail, almost-sure, and asymptotic limited-independence corollaries appearing elsewhere in the research report are separate from this endpoint. This record certifies the complete fixed-moment classification proof and its expected-norm specialization, not those additional quantified statements. It also does not establish publication priority or sharp leading constants.
