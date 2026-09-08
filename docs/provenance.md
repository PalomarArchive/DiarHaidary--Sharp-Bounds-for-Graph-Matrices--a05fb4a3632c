# Source and verification provenance

This directory packages the substantive graph-matrix Lean development together
with a small Challenge/Solution interface for local comparison. It is not a
submission record, publication, external review, or claim of priority. The full
proof sources are included under `GraphMatrices/`; this is not a wrapper around
an unavailable proof repository.

## Mathematical statement and source reports

The principal source is [technical report 96](sources/96_graph_matrix_logarithmic_classification.md),
*The polynomial and logarithmic order of every fixed dense sign graph matrix*,
dated 8 September 2026. The selected result is Theorem 1, equation (2.1), for
every fixed finite simple shape and every fixed real moment order `p > 0`.
Its expected-norm specialization is equation (2.2).

The underlying theorem is
`GraphMatrices.Classification.full_dense_sign_classification`, in
[`FullClassification.lean`](../GraphMatrices/FullClassification.lean). The exact
model and quantifiers are defined in
[`ClassificationTarget.lean`](../GraphMatrices/ClassificationTarget.lean).

The proof uses the following internal reports, preserved here as mathematical
sources rather than as substitutes for Lean proofs:

- [Report 97](sources/97_critical_separator_occupation_upper.md), *Critical
  separator operators and connected creation commutators*: occupied-state
  operator bounds, critical separator factorization, and the upper argument.
- [Report 98](sources/98_separator_extremes_lower_bound.md), *Separator extremes
  survive in the graph-matrix norm*: coloring projection, conditional extrema,
  and the lower argument.
- [Report 90](sources/90_connected_floating_moments.md), *Connected floating
  fields and the critical occupation operators*: scalar moments and the
  connected-component counting framework.
- [Report 95](sources/95_connected_component_maximum_classification.md),
  *Maximum exponents of all connected floating components*: conditional scalar
  moments and maximum estimates.

The [proof map](proof-map.md) records the implementation's dependency chain.
The formalization uses finite sign probability spaces, exact combinatorial
counts, and occupation matrices. Its intermediate bounds can be coarser than
those in the research notes while proving the same fixed-moment asymptotic
classification.

The compared classification does not assert sharp leading constants,
uniformity in growing shapes, or the separate growing-moment, tail,
almost-sure, and limited-independence asymptotic corollaries in report 96. The
complete graph model includes overlapping or empty boundaries, original
boundary-free components, isolated interior vertices, and the empty shape.
All embeddings are globally injective and all edges use the same symmetric
array of independent off-diagonal fair signs.

The source reports are historical research documents. Their statements about
the then-unfinished formalization and their links to reports outside this
selected source collection should be read as such. Current Lean verification
evidence is recorded separately; those reports have not been rewritten to
present later machine checks as earlier research evidence.

## Prior mathematical work

The project did not originate the graph-matrix model, separator-based
polynomial exponent, or role-coloring method. The source account credits
Ahn, Medarametla, and Potechin's [*Graph Matrices: Norm Bounds and
Applications*, arXiv:1604.03423v5](https://arxiv.org/abs/1604.03423v5),
including its role-color averaging identity, Corollary 5.6.

Related bounds and the multipartite lower-bound approach are discussed in
Bandeira, Lucca, Nizić-Nikolac, and van Handel's [*Matrix Chaos Inequalities
and Chaos of Combinatorial Type*, arXiv:2412.18468v2](https://arxiv.org/abs/2412.18468v2),
Theorem 4.8 and Remark 4.9. Separator-relative dangling factors have precedent
in Kothari, Potechin, and Xu's [*Sum-of-Squares Lower Bounds for Independent
Set in Ultra-Sparse Random Graphs*, arXiv:2406.18429v1](https://arxiv.org/abs/2406.18429v1).
The latter uses a different random-graph model.

[Report 101](sources/101_priority_and_novelty_audit.md) records the project's
literature comparison and its limits. Its search results do not certify
novelty, external endorsement, or the contents of unavailable manuscripts.
No such assertion is made by the Lean theorem or this package. Bibliographic
credit is distinct from authorship of the current formalization.

## Reused Lean material

Four generic modules were ported from the user's earlier local project,
`F:/Lean2/SparseFockFormal`. Their source comments are preserved in this
package. They identify the prior source files and record these SHA-256 hashes
of the source versions used:

| Ported module | Recorded prior-source SHA-256 |
|---|---|
| [`FiniteL2.lean`](../GraphMatrices/FiniteL2.lean) | `3458808EFC640543597FB374D2A3998975E8933CD1B793D287449606C54BAD31` |
| [`FiniteProbability.lean`](../GraphMatrices/FiniteProbability.lean) | `DD4DC454139C756000138340CDB135EA7DB4E898BBE9296D9DD3BF1EFBB034F1` |
| [`FiniteLocalMoments.lean`](../GraphMatrices/FiniteLocalMoments.lean) | `8C10470FD008A7D2CC2D52D9160BC0D40D78104A74DA0BB8B54B949A0DEFDE53` |
| [`MatrixTail.lean`](../GraphMatrices/MatrixTail.lean) | `C453C9C177CABFE4202BD51CE9844C8DE03DA0E81FA0EF849DD9D400610C416E` |

`FiniteL2` supplies generic finite weighted-basis multiplication identities;
its outer namespace was changed from `SparseFock` to `GraphMatrices`.
`FiniteProbability` supplies finite laws, expectation, independent products,
and elementary inequalities. `FiniteLocalMoments` supplies bounded-support
expectation matching. `MatrixTail` ports the generic real-Hermitian
norm/trace and finite Markov material, not the earlier SparseStack model or
its graph-specific estimates. Namespace and imports were adapted where
necessary. These are provenance hashes, not hashes of the adapted files.

The copies are part of this package and do not require access to `F:/Lean2`
to build. No claim is made that their proofs were newly developed for graph
matrices. The graph-specific counting, exact model identifications, upper
and lower estimates, and asymptotic assembly are established in the current
development rather than assumed from the earlier project.

The proof also builds on Lean and Mathlib. The project toolchain is Lean
4.33.0. The Mathlib dependency is pinned in `lake-manifest.json` to
[`db584cd6d46c92f209a44c0f1c829460d327499d`](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d).
The manifest records the other transitive dependencies. Dependency authorship
and existing notices remain distinct from authorship of this development.
This repository is licensed under the [MIT License](../LICENSE). External
dependencies retain their respective licenses and notices.

## Development and review process

The user directed the research and requested the complete Lean verification.
The Lean development and this local packaging were carried out through an
OpenAI Codex agent workflow, with parallel agents producing proofs and
separate agents checking statements and model definitions. The preceding
research conversation also included user-supplied Claude feedback correcting
an earlier conjecture. These are material AI contributions, not evidence of
external human review.

The internal statement and model reviews are task-separated agent reviews
within the same project. They are not human peer review. Diar Heidary is the
user-confirmed public author and responsible maintainer, recorded in
[`formalization.yaml`](../formalization.yaml). These credits do not imply
manual authorship of every proof, human peer review, or source-author endorsement.

The original `Lean/verification/full_classification.json` records a completed
check at `2026-09-08T16:07:05.0252283Z`: the exact unconditional endpoint was
accepted and its transitive axioms were `propext`, `Classical.choice`, and
`Quot.sound`. The accompanying all-theorem audit reported 2,565 project
theorems using only these standard axioms. The
[upstream verification note](upstream-verification.md) explains the preserved
evidence and its scope.

Those original checks and this package's local Challenge/Solution comparison
are separate checks. A deliberate hole in the Challenge states the proposed
theorem; it is not part of the Solution proof. Whether the local comparison
has completed is determined by its own current logs and scripts, not by the
existence of this note. No Palomar registry verification, independent-kernel
replay, submission, or registration is claimed here.
