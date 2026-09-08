# The polynomial and logarithmic order of every fixed dense sign graph matrix

Date: 8 September 2026. Technical report 96.

This report assembles a complete proof of the expected-norm classification for every fixed finite simple shape in the globally injective dense Rademacher model. The proof is internal research: its principal lemmas and their assembly have received independent mathematical audits within this project. External review, formal certification of the full theorem, and publication priority are not established.

The two new general arguments are the arbitrary-occupation upper estimate in [report 97](97_critical_separator_occupation_upper.md) and the separator-extreme lower estimate in [report 98](98_separator_extremes_lower_bound.md). The scalar counting input is in [reports 90](90_connected_floating_moments.md) and [95](95_connected_component_maximum_classification.md). The earlier literal C0-prime theorem is a special case.

## 1. Model and the two combinatorial exponents

Let \(H=(\mathcal V,E)\) be a fixed finite simple graph, with \(h=|\mathcal V|\) distinguished vertex roles and \(e=|E|\). Let \(U,V\) be ordered lists of roles, without repetitions within either list. They can overlap, have different lengths, or be empty. In set operations the same letters denote their underlying sets.

Let \(W_{ij}=W_{ji}\), \(i<j\), be independent uniform signs, and set \(W_{ii}=0\). The rows and columns of \(M_{H,n}\) are indexed by injective label assignments to \(U,V\). Its entries are
\[
 M_{H,n}[a,b]
 =\sum_{\substack{\phi:\mathcal V\hookrightarrow[n]\\
                   \phi|_U=a,\ \phi|_V=b}}
        \prod_{xy\in E}W_{\phi(x)\phi(y)}.
 \tag{1.1}
\]
An incompatible pair of boundary assignments has entry zero. Each embedding is injective across the entire shape. All edges use the same symmetric array \(W\).

A vertex separator \(S\subseteq\mathcal V\) meets every path from \(U\) to \(V\), and may contain boundary vertices. A common boundary role gives a path of length zero. Thus \(U\cap V\subseteq S\) for every separator. Equivalently, no component of \(H-S\) meets both \(U\setminus S\) and \(V\setminus S\). Write
\[
 s=\min\{|S|:S\text{ separates }U,V\},\qquad
 \mathcal S_{\min}=\{S:S\text{ separates }U,V,\ |S|=s\}.
 \tag{1.2}
\]

Let \(i_0\) be the number of isolated roles outside \(U\cup V\). For \(S\in\mathcal S_{\min}\), define
\[
 b_{\rm att}(S)=
 \#\left\{C\text{ component of }H-S:
 \begin{array}{l}
 C\cap(U\cup V)=\varnothing,\\
 E(C,S)\ne\varnothing
 \end{array}\right\},
 \qquad
 b_*=\max_{S\in\mathcal S_{\min}}b_{\rm att}(S).
 \tag{1.3}
\]
These are separator-floating components that actually attach to the separator. An original connected component missing both boundaries never contributes to this count.

Define
\[
 \boxed{\qquad
 f(H)=\frac{h+i_0-s}{2},\qquad
 g(H)=\frac{b_*}{2},\qquad
 T_{H,n}=n^{f(H)}(\log(2n))^{g(H)}.
 \qquad} \tag{1.4}
\]
These definitions cover empty graphs and boundaries. The empty shape gives the scalar matrix \(1\), and has \(f=g=0\).

## 2. Main theorem

**Theorem 1 (complete fixed-shape order in the dense sign model).**
For every fixed shape in Section 1 and every fixed \(p>0\), there are constants \(0<c_{H,p}\le C_{H,p}<\infty\) such that, for all sufficiently large \(n\),
\[
 \boxed{\qquad
 c_{H,p}T_{H,n}
 \le \big(\mathbb E\|M_{H,n}\|^p\big)^{1/p}
 \le C_{H,p}T_{H,n}.
 \qquad} \tag{2.1}
\]
In particular,
\[
 \boxed{\mathbb E\|M_{H,n}\|
 =\Theta_H\!\left(
 n^{(h+i_0-s)/2}(\log n)^{b_*/2}
 \right).} \tag{2.2}
\]
The constants depend on the fixed abstract shape; this is not a theorem uniform in growing \(h\) or \(e\). No sharp leading constant is asserted in general.

If every original connected component meets a boundary, there are no isolated interiors and every separator-floating component attaches to its separator. In this usual core class, (2.2) simplifies to
\[
 \mathbb E\|M_{H,n}\|
 =\Theta_H\!\left[
 n^{(h-s)/2}
 (\log n)^{\frac12
     \max_{S\in\mathcal S_{\min}}
      \#\{C\subseteq H-S:C\cap(U\cup V)=\varnothing\}}
 \right].
 \tag{2.3}
\]

The theorem determines the logarithmic exponent rather than only giving an unspecified polylogarithmic upper loss. It also proves that the exponent is always a nonnegative half-integer in this model.

### Strong upper moments, with the disconnected-component qualification

Let \(t\) be the number of original connected components that miss both boundaries and contain at least one edge. For every fixed \(A>0\),
\[
 \big\|\,\|M_{H,n}\|\,\big\|_{L^p}
 \le C_{H,A}T_{H,n}\,p^{t/2},
 \qquad 1\le p\le A\log(2n).
 \tag{2.4}
\]
When \(t=0\), the expected scale itself therefore has arbitrarily small polynomial upper-tail probabilities after multiplication by a sufficiently large constant. Explicitly, for every \(D>0\), there is \(C_{H,D}\) with
\[
 \Pr\{\|M_{H,n}\|>C_{H,D}T_{H,n}\}\le n^{-D}
 \tag{2.5}
\]
for all sufficiently large \(n\). This gives an eventual upper bound almost surely under any coupling across sizes.

For \(t>0\), (2.4) instead gives the same polynomial-tail assertion at scale \(T_{H,n}(\log(2n))^{t/2}\). It does not give (2.5) at \(T_{H,n}\). A rootless connected scalar may have a nondegenerate Gaussian limit after polynomial normalization, so a fixed-threshold failure probability need not vanish.

For general shapes, (2.1) gives a positive fixed probability of attaining a fixed multiple of \(T_{H,n}\). An uncolored lower bound with probability tending to one is not part of this theorem.

## 3. Exact coloring identities

The role-color averaging identity below is established prior work: see Ahn–Medarametla–Potechin, [Corollary 5.6](https://arxiv.org/html/1604.03423v5). We include its proof for completeness. The separate [priority audit](101_priority_and_novelty_audit.md) distinguishes the classification claim from the earlier methods it uses.

Give each role \(x\) a prescribed pool \(P_x\), with all pools disjoint, and keep only embeddings satisfying \(\phi(x)\in P_x\). Denote the resulting matrix by \(M^{\rm col}\).

For upper bounds, assign every label independently a uniform color from the \(h\) roles. The exact identity is
\[
 M_{H,n}=h^h\mathbb E_{\rm colors}M^{\rm col},
 \qquad h>0.
 \tag{3.1}
\]
Each injective embedding has its prescribed role colors with probability \(h^{-h}\). Colored matrices are embedded in the same row and column spaces. Jensen and Minkowski transfer any uniform colored \(L^p\) upper bound for \(p\ge1\) to the uncolored matrix.

There is also a lower comparison, requiring no isolated interior roles. For arbitrary fixed disjoint pools, put \(a_H=|\operatorname{Aut}(H;U\cup V)|\), with boundary roles fixed pointwise. Then
\[
 \big\|\,\|M_{H,n}\|\,\big\|_{L^p}
 \ge a_H\big\|\,\|M^{\rm col}\|\,\big\|_{L^p},
 \qquad p\ge1.
 \tag{3.2}
\]
To see this, compress boundary indices to their prescribed pools, average all signs outside the allowed edge-role blocks, and project onto odd degree in every allowed block by signed block flips. A surviving monomial has degree \(e\) and uses each of the \(e\) blocks exactly once. Every nonisolated pool is occupied, and boundary compression occupies any remaining isolated boundary pools. Its role-to-pool map is consequently a boundary-fixing graph automorphism. The resulting matrix is exactly \(a_HM^{\rm col}\).

Both averaging operations contract the \(L^p\) norm of the matrix norm; for the signed projection this follows from Minkowski and invariance of the sign law. This proves (3.2). It is a comparison of moments, not a pointwise norm comparison. The full coefficient argument is [report 98, Section 2](98_separator_extremes_lower_bound.md).

## 4. The upper bound for the boundary-containing core

Assume first that every component of \(H\) meets a boundary. Work with arbitrary disjoint role pools of sizes at most \(n\).

Edges internal to \(U\) or \(V\) are norm-preserving diagonal sign factors. They can be removed without changing the minimum-separator family or its floating counts; see [report 97, Section 7](97_critical_separator_occupation_upper.md). Common roles remain in the boundary registers, and incident edges outside a boundary are retained.

Use the Walsh basis indexed by occupied primitive-edge sets \(\Omega\). Multiplication by a graph monomial toggles its edge set. An occupied abstract pattern \(F\subseteq E\) records the edges already in \(\Omega\). With \(B=U\cap V\) and \(I=\mathcal V\setminus(U\cup V)\), define
\[
 R_F=\{x\in(U\setminus B)\cup I:\delta(x)\subseteq F\},\quad
 Z_F=\{x\in(V\setminus B)\cup I:\delta(x)\cap F=\varnothing\},
 \quad S_F=\mathcal V\setminus(R_F\cup Z_F).
 \tag{4.1}
\]
There are no isolated interiors, so \(R_F,Z_F\) are disjoint. There is no edge between them, and \(S_F\) contains every common role. Hence \(S_F\) is a separator, and
\[
 |R_F|+|Z_F|\le h-s.
 \tag{4.2}
\]
The two sides count the forward and reverse free labels in the occupation transition.

A noncritical pattern, meaning strict inequality in (4.2), has norm at most
\[
 C_H n^{(h-s-1)/2}(K+1)^{D_H}
 \tag{4.3}
\]
on occupied grades at most \(K\). This is the elementary forward/reverse Schur count: every nonfree summed label belongs to the support of the occupied set and has at most \(2K\) choices.

For a critical pattern, \(S=S_F\) is a minimum separator. Its components outside \(S\) are purely annihilated or purely created. The exact operator factorization is
\[
 \mathcal A_F
 =\mathcal C_R\mathcal D_{S,F\cap E(S)}
       \left(\prod_{j=1}^{b_{\rm att}(S)}\mathcal B_j\right)
       \mathcal C_L^*.
 \tag{4.4}
\]
The side operators create the pieces meeting the respective boundary. Each \(\mathcal B_j\) creates or annihilates one connected floating component. The common separator-label register enforces consistency. The middle operator tests and toggles edges internal to \(S\), and has norm at most one. Disjoint edge-role families make (4.4) exact, including embedding multiplicities and occupation tests.

Two arbitrary-state estimates close the argument:

1. A side with \(\ell\) roles outside \(S\) has pure-creation norm at most \(n^{\ell/2}+C_H(K+1)^{D_H}n^{(\ell-1)/2}\). This uses minimality of its input separator and the fact that every side component meets its output boundary.
2. A connected floating component with \(c\) roles has pure-creation or annihilation norm at most \(C_H\sqrt{K+1}\,n^{c/2}+C_H(K+1)^{D_H}n^{(c-1)/2}\).

The second estimate is proved directly on arbitrary occupied states. If \(\mathcal C_k\) is the grade-\(k\) creation block for a connected component with \(e_J\) edges, [report 97, Lemma 1](97_critical_separator_occupation_upper.md) proves the commutator inequality
\[
 \mathcal C_k^*\mathcal C_k-
 \mathcal C_{k-e_J}\mathcal C_{k-e_J}^*
 \preceq
 \left[n^c+(2^c+c)n^{c-1}(1+2k)^{c+1}\right]I.
 \tag{4.5}
\]
Pairs with disjoint interior labels cancel. For a partially overlapping pair, connectedness forces an additional label into the old occupied support, giving the factor \(n^{-1}\) in the error. Iteration in grade yields the square-root cost in item 2. Thus this step does not infer an operator norm from vacuum moments.

Write \(f_0=(h-s)/2\). Multiplying the factors in (4.4), and noting that every error term loses at least \(n^{1/2}\), gives
\[
 \|P_{\le K}\mathcal A_FP_{\le K}\|
 \le C_Hn^{f_0}(K+1)^{b_{\rm att}(S)/2}
       +C_Hn^{f_0-1/2}(K+1)^{D_H}.
 \tag{4.6}
\]
Intermediate grades in (4.4) are at most \(K+e\); this fixed shift is absorbed in the constants. Summing over the finitely many patterns takes the largest floating count \(b_*\), not their sum.

A vacuum trace of length \(2q\) stays at grade at most \(eq\). The Walsh representation therefore implies
\[
 \mathbb E\operatorname{Tr}\big((M^{\rm col}(M^{\rm col})^*)^q\big)
 \le n^{|U|}
 \left[C_H n^{f_0}(q+1)^{b_*/2}
       +C_H n^{f_0-1/2}(q+1)^{D_H}\right]^{2q}.
 \tag{4.7}
\]
Take \(q\) a suitable fixed multiple of \(\log(2n)\). The dimension factor has bounded \(2q\)-th root and the error is negligible. Equation (3.1) then proves the core upper bound, uniformly through any fixed logarithmic \(p\) range.

## 5. The matching lower bound for the core

Choose a minimum separator \(S\) attaining \(b_*\), and use equal disjoint pools of size \(m=\lfloor n/h\rfloor\). The colored matrix has the exact random-matrix factorization
\[
 M^{\rm col}=LDR,\qquad
 D_A=\chi_{H[S]}(A)\prod_{j=1}^{b_*}F_{j,A}.
 \tag{5.1}
\]
Here \(L\) joins \(U\) to \(S\), \(R\) joins \(S\) to \(V\), and \(F_{j,A}\) is a scalar connected floating field at separator tuple \(A\). The objects \(L,R,D\) are independent, because their primitive edge-role blocks are disjoint. If the side sizes outside \(S\) are \(\ell,r\) and the floating sizes are \(c_j\), then
\[
 \ell+r+\sum_jc_j=h-s.
 \tag{5.2}
\]

### A chosen diagonal extreme survives in expectation

Let \(A\) maximize \(|D_A|\), depending only on \(D\), and use normalized test columns \(u_A=Le_A/\|Le_A\|\), \(v_A=R^*e_A/\|R^*e_A\|\), with zero vectors when a denominator vanishes. Minimality of \(S\) gives the exact sign-symmetry identities
\[
 \mathbb E_L[L^*u_A]=e_A\mathbb E\|Le_A\|,
 \qquad
 \mathbb E_R[Rv_A]=e_A\mathbb E\|R^*e_A\|.
 \tag{5.3}
\]
For a different separator tuple, either a common boundary coordinate makes column supports disjoint, or one incident edge-block flip changes that column's sign while leaving the chosen column unchanged. Minimality supplies the needed edge to the relevant side. See [report 98, Section 4](98_separator_extremes_lower_bound.md).

Conditioning on \(D\), testing \(LDR\) with these vectors, and multiplying by the sign of \(D_A\), proves
\[
 \mathbb E\|M^{\rm col}\|
 \ge \mathbb E\|Le_A\|\,
       \mathbb E\|R^*e_A\|\,
       \mathbb E\max_A\prod_j|F_{j,A}|.
 \tag{5.4}
\]
Colored orthogonality gives \(\mathbb E\|Le_A\|^2=m^\ell\) and \(\mathbb E\|R^*e_A\|^2=m^r\). Fixed-degree Boolean hypercontractivity bounds their fourth moments by fixed multiples of the squared second moments. Paley--Zygmund consequently supplies side factors of order \(m^{\ell/2}\) and \(m^{r/2}\).

### The floating fields become large at the same tuple

Every floating component in the core attaches to \(S\). Condition on its interior signs and write \(Z_q=\mathbb E_{\rm root}F^{2q}\). The colored connected-copy count gives, through every fixed polylogarithmic moment range,
\[
 \mathbb E Z_q=(1+o(1))(2q-1)!!m^{cq},\qquad
 \frac{\operatorname{Var}Z_q}{(\mathbb E Z_q)^2}
 \le C_c\frac{(4cq)^{6c+8}}m.
 \tag{5.5}
\]
For clarity, the defect-zero ordinary count is \((2q-1)!!(m)_q^c\). The second conditional-moment calculation uses two replicas of all separator-to-interior arrays; its defect-zero count is \(((2q-1)!!)^2(m)_{2q}^c\). At least one attachment edge forces each clean pair into its own replica group. No uncolored automorphism factor is inserted.

Take \(q=\lfloor\delta\log m\rfloor\), for sufficiently small fixed \(\delta>0\). Conditional Paley--Zygmund, using the concentrated \(Z_q,Z_{2q}\), gives probability at least \(\exp(-Cq)\) of
\[
 |F|\ge c_Hm^{c/2}\sqrt q.
 \tag{5.6}
\]
Enumerate every separator pool and take the \(m\) tuples using the \(i\)-th label of every pool simultaneously. Conditional on the interiors, different tuples and different components have independent root-edge arrays. With \(\delta\) small enough, all \(b_*\) excursions occur at one tuple with probability tending to one. Hence
\[
 \mathbb E\max_A\prod_j|F_{j,A}|
 \ge c_Hm^{(\sum_jc_j)/2}(\log m)^{b_*/2}.
 \tag{5.7}
\]
If \(b_*=0\), the product is one and this step is unnecessary.

Equations (5.2), (5.4), and (5.7) prove the colored lower bound. The Fourier contraction (3.2) returns it to the uncolored matrix, with \(m\asymp_H n\). This proves the core expectation theorem.

## 6. Globally floating components and isolated interiors

Suppose first there are no isolated interiors, but the original shape has boundary-free connected components \(G_1,\ldots,G_t\). Remove them to obtain a possibly empty core \(H_0\).

No minimum separator uses any vertex of a removed component: deleting such a vertex from the separator would preserve separation and reduce cardinality. Thus the separator size, minimum-separator family, and attached-floating counts are exactly those of the core.

For fixed role pools, there is an exact factorization into independent random objects,
\[
 M_H^{\rm col}=M_{H_0}^{\rm col}
                  \prod_{\nu=1}^t X_{G_\nu}^{\rm col}.
 \tag{6.1}
\]
For a rootless connected component with \(c_\nu\) vertices and at least one edge, the scalar estimates give
\[
 \mathbb E|X_{G_\nu}^{\rm col}|\asymp_H m^{c_\nu/2}
 \tag{6.2}
\]
on equal pools. On arbitrary pools of sizes at most \(n\),
\[
 \|X_{G_\nu}^{\rm col}\|_{L^p}
 \le C_{H,A}n^{c_\nu/2}\sqrt p,
 \qquad 1\le p\le A\log(2n).
 \tag{6.3}
\]
The lower estimate already follows from the exact second moment and fixed fourth moment. The connected Gaussian moment bounds of report 90 give (6.3).

Independence in (6.1), the core estimates, the Fourier lower comparison, and the coloring upper average prove the full expectation theorem and (2.4), without charging these components a logarithm in fixed moments. The uncolored matrix itself need not factor, because injectivity couples components; both transfers explicitly take place after coloring.

Finally delete \(i_0\) isolated interior roles and call the remaining shape \(H'\). Exactly,
\[
 M_{H,n}=(n-|V(H')|)_{i_0}M_{H',n},
 \tag{6.4}
\]
where \((x)_j=x(x-1)\cdots(x-j+1)\). There are that many ordered ways to extend each embedding to the isolated roles. This deterministic factor is asymptotic to \(n^{i_0}\), while \(s,b_*\) are unchanged. Since \(|V(H')|=h-i_0\), the polynomial exponent becomes
\[
 \frac{h-i_0-s}{2}+i_0=\frac{h+i_0-s}{2}.
 \tag{6.5}
\]
This includes the shape consisting only of isolated interiors, whose scalar value is \((n)_h\).

We have proved the expectation lower and every fixed-moment upper. If \(Z=\|M_{H,n}\|\), then \(\mathbb EZ\ge c_HT_{H,n}\) and \(\mathbb EZ^2\le C_HT_{H,n}^2\). Paley--Zygmund gives a fixed positive probability of \(Z\ge c_HT_{H,n}/2\), proving every fixed \(p>0\) lower bound. For \(0<p<1\), the upper follows from the expectation bound. This completes Theorem 1.

## 7. Consequences and checks against the earlier conjectures

**Exact no-log criterion.** After deleting original boundary-free components and isolated interiors, the expected norm is log-free at its separator polynomial scale if and only if every component left after every minimum separator meets a boundary. In the core class, this is precisely literal C0-prime.

**Component size and attachment degree.** A connected floating component contributes \(1/2\) to \(g\) whenever it attaches to the separator, regardless of its number of interior vertices or attachment edges. The number of interior vertices affects \(f\), not this logarithmic increment.

**Maximum, not addition across separators.** Different separators supply competing amplification mechanisms. The critical-pattern upper sum and the maximizing-separator lower bound give the maximum of their component counts. A count summed over different separators is generally too large.

| Shape and boundaries | \(f\) | \(g\) | Expected norm order |
|---|---:|---:|---|
| One edge, opposite singleton boundaries | \(1/2\) | \(0\) | \(n^{1/2}\) |
| \(k\ge1\) parallel length-two paths, singleton terminals | \((k+1)/2\) | \(0\) | \(n^{(k+1)/2}\) |
| One edge \(rx\), with \(U=V=(r)\) | \(1/2\) | \(1/2\) | \(\sqrt{n\log n}\) |
| Wedge \(a-x-b\), with \(U=V=(a,b)\) | \(1/2\) | \(1/2\) | \(\sqrt{n\log n}\) |
| Crossed edges with \(k\) parallel interior vertices, report 92 | \(1+k/2\) | \(k/2\) | \(n^{1+k/2}(\log n)^{k/2}\) |
| Endpoint edge with \(k_L,k_R\) branches, report 99 | \((T+1)/2\) | \(\max(k_L,k_R)/2\) | \(n^{(T+1)/2}(\log n)^{\max(k_L,k_R)/2}\) |
| Connected rootless graph on \(c\ge2\) vertices, empty boundaries | \(c/2\) | \(0\) | \(n^{c/2}\) |
| \(i\) isolated interior roles, empty boundaries | \(i\) | \(0\) | \(n^i\) |

The endpoint example has an independent proof in [report 99](99_weighted_endpoint_composition.md), using a weighted independent sign matrix. It is a check on the maximum-of-counts rule that does not use either the general occupation upper estimate or the normalized-column lower estimate.

The sharp constants proved previously for particular families remain stronger conclusions within those families. In particular, this theorem does not replace the constant \(2^k\) in [report 92](92_parallel_crossed_sharp_norm.md) by a new general constant formula.

## 8. Independence, limitations, and research status

The general matching logarithmic lower bound uses full independence. It relies on independent conditional root trials and on sign-law invariant Fourier projections. It has not been transferred to arbitrary logarithmic-wise independent signs.

There is an upper-only finite-independence corollary. For each fixed \(A>0\), enough independence of order \(C_{H,A}\log(2n)\) gives
\[
 \big\|\,\|M_{H,n}\|\,\big\|_{L^p}
 \le C'_{H,A}T_{H,n}\,p^{t/2},
 \qquad 1\le p\le A\log(2n).
 \tag{8.1}
\]
Here is the factorwise transfer, which is necessary to keep globally floating components from receiving an unnecessary logarithmic loss at fixed \(p\). For the colored core, choose a suitable even trace order \(2q=O_{H,A}(\log(2n))\). The polynomial \(\operatorname{Tr}((MM^*)^q)\) has degree at most \(2|E(H_0)|q\), so that degree of sign independence preserves its expectation exactly. The core upper bound consequently transfers uniformly through \(p\le(t+1)A\log(2n)\).

For each rootless connected scalar factor, choose an even order \(2r\) at least \((t+1)p\), with \(2r\le(t+1)p+2\). Its moment is a polynomial of degree at most \(2r|E(G_\nu)|\); the same logarithmic independence assumption therefore gives the scalar bound \(C_Hn^{c_\nu/2}\sqrt p\) at this moment order.

The colored factorization (6.1) is an algebraic identity even when the factors are not independent. Apply Hölder instead of independence:
\[
 \big\|\,\|M_H^{\rm col}\|\,\big\|_{L^p}
 \le
 \big\|\,\|M_{H_0}^{\rm col}\|\,\big\|_{L^{(t+1)p}}
 \prod_{\nu=1}^t\|X_{G_\nu}^{\rm col}\|_{L^{(t+1)p}}.
 \tag{8.2}
\]
Together with color averaging and the deterministic isolated-interior factor, this proves (8.1). Thus the correct expected-order upper bound transfers even in the presence of global components. No conditional lower argument is transferred this way.

The result is confined to fixed finite simple shapes, dense symmetric independent Rademacher inputs, and the injective convention (1.1). It does not establish a corresponding classification for sparse inputs, Gaussian or unbounded inputs, growing shapes, multigraphs, or noninjective graph homomorphism matrices. It does not supply general sharp constants, high-probability uncolored logarithmic lower bounds, or a new complete spectral law.

The expected polynomial-times-logarithm form is asked for in the public [Sharp Bounds for Graph Matrices, problem 31](https://randomstrasse101.math.ethz.ch/posts/Graphmatrices/). Equations (1.4) and (2.2) provide an explicit internally proved answer for the fixed simple dense sign model specified above. This is a mathematical comparison of statements, not a claim of external acceptance or verified publication priority. The source comparison and verification record are collected in [report 100](100_general_classification_research_summary.md).
