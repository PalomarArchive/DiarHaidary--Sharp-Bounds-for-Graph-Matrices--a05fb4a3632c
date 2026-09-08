# Priority and novelty audit of the general graph-matrix classification

Date searched: 8 September 2026.

Scope: the exact expected-norm theorem in [report 96](96_graph_matrix_logarithmic_classification.md), with proof ingredients from [report 97](97_critical_separator_occupation_upper.md) and [report 98](98_separator_extremes_lower_bound.md). This is a literature comparison, not a new correctness audit or an external review.

## 1. Assessment

**The full logarithmic classification appears novel relative to the public sources checked. No earlier equivalent theorem was located. Priority is not certified.**

There is positive evidence beyond a lack of search hits: a March 2026 research manuscript explicitly poses the polynomial-times-logarithm classification as a conjecture. There is also substantial prior work on the ingredients. The claim should focus on the exact logarithmic exponent and the matching general lower bound, rather than the already known separator polynomial exponent or coloring method.

The largest identifiable uncertainty is an announced companion manuscript by Bandeira, Lucca, Nizić-Nikolac, and van Handel, titled *Matrix Chaos Inequalities*. No separate public version was located in this search. Its unpublished contents cannot be inferred.

## 2. The precise claim being compared

For a fixed finite simple shape \(H\), independent symmetric Rademacher edge signs, ordered boundaries \(U,V\), and globally injective embeddings, our theorem states
\[
 \mathbb E\|M_{H,n}\|
 \asymp_H
 n^{(h+i_0-s)/2}(\log n)^{b_*/2}.
\]
Here \(h\) is the vertex count, \(i_0\) counts isolated interior roles, \(s\) is the minimum boundary-separator size, and
\[
 b_*=\max_{\substack{S\text{ separates }U,V\\|S|=s}}
 \#\{C\text{ component of }H-S:
 C\cap(U\cup V)=\varnothing,\ E(C,S)\ne\varnothing\}.
\]

The candidate new content is:

- this explicit \(b_*/2\) exponent for arbitrary fixed shapes;
- a lower bound attaining the same logarithmic power;
- the resulting exact criterion for the absence of a logarithm, after the stated global-component and isolate reductions.

The distinction between an attached component of \(H-S\) and an original boundary-free component is essential. The latter does not receive a logarithm in fixed moments. Matching an earlier paper requires matching these definitions and the input law, not merely finding the words “floating component.”

## 3. Strongest evidence that the target was still open recently

Bandeira, Dmitriev, Lucca, Nizić-Nikolac, and Rödder's *Randomstrasse101: Open Problems of 2025* was submitted on 31 March 2026. Entry 14, Conjecture 31 asks for functions giving the expected norm as a polynomial in \(n\) times a power of \(\log n\). The entry uses independent Rademacher edge variables and injective realizations. It does not state our component formula. [Versioned primary text](https://arxiv.org/html/2603.29571v1), [submission record](https://arxiv.org/abs/2603.29571).

This supports the significance of our proposed classification in the standard fixed-shape sign model. It does not prove that no solution appeared after March. The entry's brief boundary description should be read together with the standard graph-matrix definitions in its references; our report states its interior and overlapping-boundary conventions explicitly.

The earlier [problem 31 blog post](https://randomstrasse101.math.ethz.ch/posts/Graphmatrices/) is useful context. The dated arXiv manuscript is the better stable reference for a paper.

## 4. What is already established prior work

### The polynomial exponent and coloring

Ahn, Medarametla, and Potechin's *Graph Matrices: Norm Bounds and Applications* gives the separator-based bounds and the vertex-partition method. In the inspected v5, Definition 2.16 uses the same injective ordered-boundary model; Remark 2.17 explains the automorphism normalization. Corollary 5.6 is exactly the role-color averaging identity used in our upper transfer. These are not new contributions of our project. [Primary text, v5](https://arxiv.org/html/1604.03423v5).

That record originated in April 2016 and its inspected latest revision is dated 29 April 2021. [Version history](https://arxiv.org/abs/1604.03423).

### The strongest general matrix-chaos comparison

Theorem 4.8 of Bandeira–Lucca–Nizić-Nikolac–van Handel gives the polynomial exponent \((h+i_0-s)/2\), with logarithmic upper exponent
\[
 \frac{s-|U\cap V|+|I|-i_0}{2}.
\]
It does not assert that this logarithmic loss is necessary. Remark 4.9 explicitly precedes our work in suggesting a multipartite restriction for the lower bound. The inspected v2 is dated 31 March 2025; the conference paper appeared at STOC 2025. [Theorem and remark](https://arxiv.org/html/2412.18468v2), [published record](https://doi.org/10.1145/3717823.3718238).

The precise claim of originality must therefore be the exact replacement by \(b_*/2\) and its matching lower bound, not the polynomial normalization, the possibility of log removal in special cases, or the broad multipartite-restriction idea.

### Separator-relative dangling factors

Kothari–Potechin–Xu's ultra-sparse independent-set paper already maximizes a norm estimate over separators and includes a dangling factor outside the chosen separator. Theorem 2.41 charges a square-root moment factor per branch, with additional sparse factors. Thus the separator-relative viewpoint and a per-branch square-root cost have clear precedent.

Its degree pruning, local cycle condition, sparse law, and branch-based upper estimate do not directly establish our all-shape dense-sign matching formula. A substitution of dense parameters alone is not a proof of equivalence. [Theorems 2.40–2.41](https://arxiv.org/html/2406.18429v1).

Jeff Xu's August 2025 thesis develops this machinery further in Chapter 2. The inspected portions include Section 2.4.6 and Proposition 2.4.32; they explicitly emphasize counting branches instead of all dangling vertices. Those ideas must be credited, rather than presented as originating here. [Thesis](https://csd-web-01.andrew.cmu.edu/sites/default/files/phd-thesis/CMU-CS-25-137.pdf).

### Classical scalar and probability ingredients

Asymptotic Gaussianity of connected unrooted graph factors is established background. Sah–Sawhney, Section 2.5, recalls Janson's graph-factor results and identifies the original 1994 memoir in its references. Our uniform rooted conditional moments and simultaneous extrema require stronger statements, but their separate priority has not been settled by this audit. [Primary research exposition](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.12523).

Hypercontractivity, Paley–Zygmund, Hölder, sign symmetries, and matching low-degree moments under limited independence are standard tools. Reusing them does not itself create a priority claim.

## 5. Recent related results checked

**August 2026 ellipsoid-fitting preprint.** De la Cerda–Potechin–Tulsiani–Xu submitted *Sharp Phase Transition for Ellipsoid Fitting* on 12 August 2026. Definition 2.20 specifies backbone-dangling shapes in its Gaussian/Hermite setting; Theorem 5.18 gives a sharp spectral-radius bound for their symmetric linear combinations, and Theorem 5.32 treats polynomial concatenations. These are substantial related results, but the inspected statements do not give an arbitrary fixed simple dense-sign logarithmic classification. [Primary text](https://arxiv.org/html/2608.12415v1), [dated record](https://arxiv.org/abs/2608.12415).

**Random regular graphs.** Xu's CCC 2025 paper has distinct floating-component corrections and norm upper bounds for random regular inputs. The inspected Theorem 14 concerns another probability law and retains moment factors; it does not state our theorem. [Proceedings text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.11/LIPIcs.CCC.2025.11.html).

**ICM survey.** Bandeira's survey discusses matrix-chaos tools and graph-matrix applications. Its Section 3.3 also distinguishes controlling individual norms from understanding coupled chaoses in sum-of-squares arguments. The inspected passage is not a competing classification theorem. [Survey](https://arxiv.org/html/2510.01021v1).

These comparisons concern stated results and relevant definitions. They are not full audits of every proof in those papers.

## 6. The unresolved companion-manuscript issue

The matrix-chaos reference list names *Matrix Chaos Inequalities* as forthcoming, and defers some lower-bound details to it. This makes it a concrete priority question, rather than a generic possibility of unseen literature. [Reference BLNv and Remark 4.9](https://arxiv.org/html/2412.18468v2).

I searched the title and author combinations and checked the accessible publication lists of [van Handel](https://web.math.princeton.edu/~rvan/), [Nizić-Nikolac](https://pnizicnikolac.github.io/), and [Bandeira](https://people.math.ethz.ch/~abandeira/publicationsAfonso.pdf). I located the conference/arXiv paper but no separate public companion. The last of these lists is explicitly dated January 2026 and cannot exclude later work.

The correct conclusion is “not located,” not “does not exist” or “contains nothing overlapping.” A focused question to the authors, accompanied by our exact statement, would be the most useful remaining priority check. No message has been sent.

## 7. Novelty by claim

| Claim or ingredient | Assessment |
|---|---|
| Minimum-separator polynomial exponent, including isolated interiors | Established prior work |
| Exact role-color averaging identity | Explicit prior work: AMP, Corollary 5.6 |
| Multipartite restriction as a lower-bound strategy | Explicit precedent: BLNV, Remark 4.9 |
| Separator-relative dangling factors and branch costs | Clear precedent: KPX and Xu |
| Full \(b_*/2\) logarithmic exponent, with matching lower bound for all fixed simple dense sign shapes | No equivalent result located; strongest novelty candidate |
| General no-log characterization in the stated model | Consequence of the preceding candidate theorem |
| Specific arbitrary-occupation commutator in report 97 | No matching lemma located; separate method priority unverified |
| Exact Fourier parity projection with automorphism factor in report 98 | Specific implementation not matched; related restriction method already known |
| Normalized-column symmetry argument and simultaneous separator extremes | Specific argument not matched; ingredients are standard |
| Fixed-moment and upper finite-independence consequences | Useful consequences; not the main originality claim |
| Sharp constants across the earlier project | Outside this audit's scope; no blanket novelty determination |

The word “new” in a project report should be understood as newly derived here unless a separate literature comparison supports a publication-level claim.

## 8. Wording suitable for the research draft

A precise contribution statement can avoid an unsupported first-priority assertion:

> We determine the exact logarithmic correction in the expected norm of every fixed simple graph matrix with independent Rademacher edge variables and globally injective labelings. The correction is one half of the maximum number of boundary-free components attached to a minimum boundary separator. Together with the known polynomial separator exponent, this yields matching norm bounds and an exact criterion for the absence of logarithmic growth.

Then cite the earlier separator bounds and coloring methods, the sparse dangling-factor work, and Conjecture 31. State that the present manuscript is a proof draft under review.

At this stage I would not use “the first general graph-matrix norm bound,” “a new coloring method,” “all matrix-chaos norms are classified,” or “priority established.” Nor should a literature search be presented as independent verification of our proof.

If the proof survives expert scrutiny and the companion-paper question yields no overlapping theorem, the exact classification would be a substantial contribution addressing the stated open problem. That is the justified conditional assessment.

## 9. Search record and limits

The search used 27 targeted web queries, reference following, versioned arXiv records, publisher text, and author publication lists. Query families included exact and variant combinations of “graph matrices” with “logarithmic exponent,” “floating,” “half-integer,” “classification,” “minimum separator,” “log-free,” “Fock,” “creation,” “annihilation,” “Walsh,” and “Fourier projection”; recent-2026 searches; and title/author searches for the matrix-chaos companion.

Secondary indexes and summaries were used only to discover leads. The mathematical comparisons above rely on primary papers, the thesis, or author-maintained pages. Failed older AMP HTML retrieval was resolved by reading the latest v5. A workshop-report PDF was initially indexed but could not be reliably reopened; it is not evidence for the conclusion. Only relevant portions of the 468-page thesis were inspected. A final supplementary request for the random-regular paper's Theorem 15 stalled and was stopped; the comparison above uses the previously retrieved Theorem 14.

Absence from search results does not rule out different terminology, unindexed manuscripts, conference talks, independent work in progress, or private results. Local report timestamps and the project's hash manifest document our saved work; they do not establish public scientific priority.

No new theorem was proved in this audit. No paper was submitted, published, or sent to anyone. The current status is **a specific, apparently novel theorem claim with a documented public-literature comparison and unresolved external-review/priority questions**.
