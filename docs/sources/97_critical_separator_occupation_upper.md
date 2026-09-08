# Critical separator operators and connected creation commutators

Date: 8 September 2026. Technical report 97.

The central distinction is between vacuum moments and operator norms on arbitrary occupied states. This report bounds the latter directly. The bound for a critical separator is obtained from a commutator estimate for each connected floating component, followed by an exact factorization through the separator-label register. The full formulation has passed independent internal audits, including common boundary roles, boundary isolates, empty boundaries, and exact factor multiplicities. Finite integer occupation checks are recorded in [report 100](100_general_classification_research_summary.md). The assembled expected-norm classification is [report 96](96_graph_matrix_logarithmic_classification.md).

All graphs and their role sets are fixed. Primitive variables are signs on unordered label pairs. Every abstract vertex role has a disjoint label class of size at most \(n\). Therefore two primitive edges can coincide only if their abstract edge roles coincide. Throughout, an occupation state is a finite set \(\Omega\) of primitive edges; its grade is \(|\Omega|\). Occupation states may contain arbitrary edges, including edges outside the factors being analyzed.

## 1. A connected rooted component

Let \(J\) have fixed root roles \(R\) and \(c\ge1\) interior roles \(C\). Assume \(J[C]\) is connected and each interior role has positive degree. Remove all edges internal to the roots. Fix a root-label assignment \(\lambda\). Write \(e_J\ge1\) for the remaining number of edges, and let \(E_\phi\) be the primitive edge set of a colored interior embedding \(\phi\).

Define the homogeneous pure-creation operator

\[
 \mathcal C|\Omega\rangle
 =\sum_{\phi:E_\phi\cap\Omega=\varnothing}
       |\Omega\cup E_\phi\rangle.
 \tag{1.1}
\]

It raises the grade by \(e_J\). Let \(\mathcal C_k\) be its restriction from grade \(k\) to grade \(k+e_J\), and put \(\mathcal C_j=0\) when \(j<0\). The root assignment is fixed in this section; every estimate is uniform in that assignment and in all label-class sizes.

**Lemma 1 (commutator).** With \(A_c=2^c+c\),

\[
 \boxed{\quad
 \mathcal C_k^*\mathcal C_k
 -\mathcal C_{k-e_J}\mathcal C_{k-e_J}^*
 \preceq
 \big[n^c+A_c n^{c-1}(1+2k)^{c+1}\big]I.
 \quad} \tag{1.2}
\]

In particular, for \(K\ge0\),

\[
 \boxed{\quad
 \|\mathcal C P_{\le K}\|
 \le \sqrt{K+1}\,n^{c/2}
 +\sqrt{A_c}\sqrt{K+1}(1+2K)^{(c+1)/2}n^{(c-1)/2}.
 \quad} \tag{1.3}
\]

The same upper bound controls \(\|\mathcal C^*P_{\le K}\|\). Thus a connected floating component has a leading \(\sqrt K\) cost even on arbitrary occupation states.

### Proof of the commutator

Fix a source state \(\Omega\) of grade \(k\). A term of \(\mathcal C_k^*\mathcal C_k\) first adds an embedding \(\phi\), then removes an embedding \(\psi\). Its conditions and target are

\[
 E_\phi\cap\Omega=\varnothing,
 \qquad E_\psi\subseteq\Omega\cup E_\phi,
 \qquad
 \Omega'=(\Omega\cup E_\phi)\setminus E_\psi.
 \tag{1.4}
\]

A term of \(\mathcal C_{k-e_J}\mathcal C_{k-e_J}^*\) first removes \(\psi\), then adds \(\phi\):

\[
 E_\psi\subseteq\Omega,
 \qquad E_\phi\cap(\Omega\setminus E_\psi)=\varnothing,
 \qquad
 \Omega'=(\Omega\setminus E_\psi)\cup E_\phi.
 \tag{1.5}
\]

If the two embeddings have disjoint interior image sets, their primitive edge sets are disjoint. In this case (1.4) and (1.5) are equivalent and have the same target. Such terms cancel exactly, with their multiplicities, in the commutator.

Because role classes are disjoint, the remaining pairs share an interior image label precisely when they agree at an interior role. Put

\[
 T=\{x\in C:\phi(x)\ne\psi(x)\}.
\]

The case \(T=C\) was just canceled. If \(T=\varnothing\), the embeddings are identical. These terms are diagonal: (1.4) contributes the number of addable embeddings, at most \(n^c\), while (1.5) subtracts a nonnegative number of removable embeddings. The resulting diagonal operator is bounded above by \(n^cI\).

It remains to bound the absolute row sums of the terms with \(\varnothing\ne T\subsetneq C\). For (1.4), every \(\psi\)-edge incident to \(T\) differs from the corresponding \(\phi\)-edge. It cannot coincide with any other abstract edge role, by coloring. Hence it belongs to \(\Omega\). Each changed \(\psi\)-label therefore belongs to the support of \(\Omega\), which has at most \(2k\) labels. Connectivity of \(J[C]\) supplies an interior edge from \(T\) to \(C\setminus T\). At its unchanged endpoint \(y\),

\[
 \phi(y)=\psi(y)\in\operatorname{supp}(\Omega).
\]

Thus one of the \(c\) otherwise free \(\phi\)-labels has at most \(2k\) choices. For a fixed \(T\), there are at most

\[
 n^{c-1}(2k)^{|T|+1}
 \le n^{c-1}(1+2k)^{c+1}
\]

possible pairs. Summing over \(T\) costs at most \(2^c\). This is a bound on the row sum including multiplicities, because the target is determined by the embedding pair.

For the terms in (1.5), the removed embedding \(\psi\) has all its interior labels in \(\operatorname{supp}(\Omega)\), hence at most \((2k)^c\) possibilities. Since \(\phi\) shares at least one interior role with \(\psi\), choosing that role leaves at most \(c n^{c-1}\) choices for \(\phi\). Thus these terms have row sum at most

\[
 c n^{c-1}(1+2k)^c.
\]

The remaining commutator is self-adjoint. Its absolute row sums, and hence its norm, are at most \(A_c n^{c-1}(1+2k)^{c+1}\). Together with the diagonal upper bound this proves (1.2). The argument also covers \(c=1\): there are no nonempty proper changed-role sets, and the displayed estimate is a harmless enlargement.

Let \(a_k=\|\mathcal C_k\|^2\). Equation (1.2) gives

\[
 a_k\le a_{k-e_J}+n^c+A_c n^{c-1}(1+2k)^{c+1}.
\]

Iteration in steps of \(e_J\) yields

\[
 a_k\le(\lfloor k/e_J\rfloor+1)
       [n^c+A_c n^{c-1}(1+2k)^{c+1}].
 \tag{1.6}
\]

Different input grades map to different output grades, so the norm on grades at most \(K\) is the maximum of these norms. Taking square roots and using \(\lfloor k/e_J\rfloor+1\le K+1\) proves (1.3). The adjoint bound follows by shifting the grade. \(\square\)

## 2. Full scalar multiplication on arbitrary occupation states

Let \(\mathcal T_J\) be the full Walsh multiplication operator of the connected rooted scalar field. It toggles \(E_\phi\), rather than requiring creation. Its occupied-edge patterns are indexed by \(F\subseteq E(J)\).

For a partial pattern \(\varnothing\ne F\subsetneq E(J)\), let \(z\) be the number of interior roles with no incident edge in \(F\), and let \(a\) be the number with every incident edge in \(F\). These sets are disjoint. If they covered all interior roles, connectivity of \(J[C]\) would force every interior role into the same set; because every edge has an interior endpoint, this would imply \(F=\varnothing\) or \(F=E(J)\). Consequently

\[
 z+a\le c-1.
\]

At input and output grades bounded by \(K\), the same Schur count as report 86 gives pattern norm at most

\[
 n^{(z+a)/2}(1+2K)^c
 \le n^{(c-1)/2}(1+2K)^c.
\]

Combining the two extreme patterns \(\mathcal C,\mathcal C^*\) with Lemma 1 proves

\[
 \boxed{\quad
 \|P_{\le K}\mathcal T_JP_{\le K}\|
 \le 2\sqrt{K+1}\,n^{c/2}
      +C_J(1+2K)^{c+2}n^{(c-1)/2}.
 \quad} \tag{2.1}
\]

This is an operator statement on arbitrary occupied states, not an inference from the Gaussian vacuum moments in report 90.

## 3. Pure creation from a minimum boundary, allowing common roles

We need the following slight extension of the Gram lemma in [report 86](../reports/86_irreducible_separator_occupation.md).

**Lemma 3 (pure creation from a minimum input boundary).**

Let \(L\) be a colored shape with input boundary \(S\) and output boundary \(U\), possibly overlapping. Assume \(S\) is a minimum \(S\)-to-\(U\) separator, and every component of \(L-S\) meets \(U\). Edges internal to \(S\) are omitted. Isolated common boundary roles are harmless fixed block labels. Assume every other role outside the output boundary is incident to an edge. Let \(\ell=|V(L)|-|S|\).

If \(\ell=0\) and \(U=S\), the operator without edges is the identity on the common label register. Otherwise, for \(\ell\ge1\), pure creation \(\mathcal C_L\) satisfies

\[
 \boxed{\quad
 \|\mathcal C_LP_{\le K}\|
 \le n^{\ell/2}
      +C_L(1+2K)^{|V(L)|}n^{(\ell-1)/2}.
 \quad} \tag{3.1}
\]

The same bound applies to its adjoint on bounded grades.

Here is the full reason common roles do not change the Gram proof. In a Gram pair \(\phi,\psi\), their output assignments on \(U\) agree. A changed role therefore lies outside \(U\), and in particular no common role changes. Every changed \(\psi\)-label belongs to the old occupied support. For a nonempty changed-role set \(T\), if there were no unchanged neighbor outside \(S\), then either:

* \(T\cap S=\varnothing\), in which case \(T\) is a union of components of \(L-S\) missing \(U\); or
* \(T\cap S\ne\varnothing\), in which case \(S\setminus T\) is a smaller separator between \(S\) and \(U\).

Both are impossible. Thus an unchanged neighbor outside the input boundary has an old-support label, saving one power of \(n\) in the count of the first embedding. The diagonal Gram count is at most \(n^\ell\); the off-diagonal row sum is at most \(2^{|V(L)|}(1+2K)^{2|V(L)|}n^{\ell-1}\). Taking a square root proves (3.1), after changing the fixed constant. Output-isolated roles are already fixed in the Gram comparison and cause no ambiguity. This proof uses only minimality of the input boundary and the no-floating condition there; other minimum separators of the side shape are unrestricted.

## 4. A critical pattern factors through its separator

Let \(H\) be a fixed simple colored shape with ordered boundaries \(U,V\), which may overlap or be empty. Assume that there are no isolated interior roles and no edges internal to \(U\) or \(V\). Boundary isolates are allowed. Put \(h=|V(H)|\), \(e=|E(H)|\), let \(s\) be the minimum separator size, and set \(f=(h-s)/2\). Write \(B=U\cap V\) and \(I=V(H)\setminus(U\cup V)\). Every separator contains \(B\), because the common roles give zero-length boundary-to-boundary paths.

We retain the graph-matrix convention that rows are indexed by \(U\) assignments and columns by \(V\) assignments. The forward occupation operators below run from the \(U\)-register to the \(V\)-register, so they represent the \(M^*\) direction of the self-adjoint dilation. The vacuum trace on the \(U\)-register is therefore \(\operatorname{Tr}((MM^*)^q)\), with the prefactor \(n^{|U|}\) used in Section 6.

Fix an occupied abstract pattern \(F\subseteq E(H)\) that is critical in the terminology of report 90. Thus

\[
 R_F=\{x\in (U\setminus B)\cup I:\delta(x)\subseteq F\},\qquad
 Z_F=\{x\in (V\setminus B)\cup I:\delta(x)\cap F=\varnothing\},
\]

have total size \(h-s\), and \(S=V(H)\setminus(R_F\cup Z_F)\) is a minimum separator. These sets are disjoint: only an isolated interior role could belong to both, and such roles are excluded. There is no edge between them, and \(B\subseteq S\) by definition. Thus the signature is a separator even when boundaries overlap. Common boundary roles have no incident-edge signature requirement; they remain in \(S\) regardless of \(F\).

For completeness, the noncritical Schur count extends directly as well. Forward free labels are exactly the roles in \(Z_F\), all of which lie outside the input \(U\); every other unfixed role has an occupied incident edge and hence an old-support label. Reverse free labels are exactly \(R_F\). Common roles are fixed register labels in both directions. At grades bounded by \(K\), the forward and reverse degrees are at most

\[
 n^{|Z_F|}(1+2K)^{h-|U|-|Z_F|},\qquad
 n^{|R_F|}(1+2K)^{h-|V|-|R_F|}.
 \tag{4.0}
\]

Every noncritical pattern therefore has norm at most \(n^{f-1/2}(1+2K)^h\), exactly as in the disjoint-boundary case. Exclusive boundary isolates belong vacuously to \(R_F\) or \(Z_F\), as appropriate, and are correctly counted as free labels in the corresponding direction.

Let \(\mathscr L\) be the components of \(H-S\) meeting \(U\), let \(\mathscr R\) be those meeting \(V\), and let \(C_1,\ldots,C_b\) be the floating components, which meet neither boundary. No component meets both boundary sets. Each left component is entirely in \(R_F\), each right component is entirely in \(Z_F\), and each floating component lies entirely on one of those sides.

Form a left shape \(L\) on \(S\) and all the left components, with boundaries \((S,U)\), and a right shape \(R\) on \(S\) and all the right components, with boundaries \((S,V)\). Include all edges incident to their nonseparator vertices, and leave edges internal to \(S\) out of both shapes. Write

\[
 \ell=|V(L)\setminus S|,
 \qquad r=|V(R)\setminus S|,
 \qquad c_j=|C_j|.
\]

Then

\[
 \ell+r+\sum_jc_j=h-s. \tag{4.1}
\]

**The side hypotheses.** The set \(S\) is a minimum separator for both side shapes. Indeed, a smaller separator between \(U\) and \(S\) in the left side would separate \(U\) and \(V\) in the original graph: trim any original path at its first visit to \(S\); the prefix lies wholly in the left shape. Zero-length paths enforce the common boundary roles. The right-side argument is the same. Each component remaining after deleting \(S\) in either side meets its other boundary by construction. A role in \(S\setminus U\) cannot be isolated in the left side, since that would contradict this minimum-separator property; the only harmless input isolates are common roles. Thus Lemma 3 applies to both sides. A side with no vertices outside \(S\) necessarily has its other boundary equal to \(S\), by minimality, and contributes an identity register.

For each floating component, take its interior to be \(C_j\) and its roots to be the full fixed separator register \(S\). Its induced interior graph is connected. Every interior role has positive degree because the original shape has no isolated interior roles. It therefore satisfies Lemma 1, even if it has no actual attachment to \(S\).

For \(F_S=F\cap E(H[S])\), let \(\mathcal D_{S,F_S}\) be the following operator on the separator label register and occupation space. For each fixed separator assignment, project onto the specified occupied/unoccupied pattern of its internal edges and toggle all of those edges. It is a permutation times an orthogonal projection, separately in every separator-assignment block, so

\[
 \|\mathcal D_{S,F_S}\|\le1. \tag{4.2}
\]

Let \(\mathcal B_j=\mathcal C_{C_j}^*\) if \(C_j\subseteq R_F\), and \(\mathcal B_j=\mathcal C_{C_j}\) if \(C_j\subseteq Z_F\). They preserve the separator label register. The forward Walsh operator for the fixed pattern \(F\), from the \(U\)-register to the \(V\)-register, factors **exactly** as

\[
 \boxed{\quad
 \mathcal A_F=
 \mathcal C_R\,
 \mathcal D_{S,F_S}\,
 \left(\prod_{j=1}^b\mathcal B_j\right)
 \mathcal C_L^*.
 \quad} \tag{4.3}
\]

The product order among the floating factors is arbitrary. This equality includes multiplicities, not merely supports. A left annihilation chooses exactly the left labels and the separator labels extending the input boundary, each floating factor chooses its own component labels, and the right creation chooses the right labels extending the final boundary. The shared separator labels agree because they are stored in the intermediate register. Global role coloring makes every such collection an injective embedding of the full shape. The primitive edge-role families of all the factors are disjoint, so a prior factor cannot alter another factor's occupancy test. Hence the local creation/annihilation tests are exactly the original pattern test \(E_\phi\cap\Omega=\phi(F)\). Edges internal to \(S\) supply the remaining test and toggle. This proves (4.3).

When the input and output grades are at most \(K\), every intermediate grade in (4.3) is at most \(K+e\). Grade projections at this larger cutoff can be inserted without changing the product. Thus all factors in (4.3) are controlled at \(K+e\). Isolated common roles simply give common-label blocks throughout. An isolated exclusive boundary role cannot belong to a minimum separator; it lies in a side piece as an isolated output role and its factor \(\sqrt{\#\mathcal L_x}\) is already included in the side Gram estimate. No conditioning on common-root edges or erasure of unary signs is needed.

## 5. The critical-operator bound

**Proposition 4.** Under the hypotheses of Section 4, let \(b_S\) be the number of floating components after the critical pattern's separator \(S\). There are constants \(C_H,D_H<\infty\) such that, for every \(K\ge0\),

\[
 \boxed{\quad
 \|P_{\le K}\mathcal A_FP_{\le K}\|
 \le C_H n^f(K+1)^{b_S/2}
      +C_H n^{f-1/2}(K+1)^{D_H}.
 \quad} \tag{5.1}
\]

All constants depend only on the fixed abstract shape, not on the root or boundary label assignments, the occupation states, or \(n,K\). One may take \(D_H=4h+2\). The estimate is valid on arbitrary occupation states.

**Proof.** Apply (3.1) to the side factors, (1.3) to each floating factor, and (4.2) to the middle factor. The leading product is at most a fixed constant times

\[
 n^{\ell/2}n^{r/2}
 \prod_{j=1}^{b_S}\left[n^{c_j/2}\sqrt{K+e+1}\right]
 \le C_Hn^f(K+1)^{b_S/2}.
\]

Every other term in the finite product uses at least one power-saving error, so it gains at least \(n^{-1/2}\) relative to \(n^f\). Its remaining factors are bounded by a fixed polynomial in \(K+1\). There are only finitely many factors and terms. Enlarging \(D_H\) and \(C_H\) proves (5.1). \(\square\)

The sum \(\mathcal K_S\) of all critical patterns with a fixed separator, including the reverse blocks in the self-adjoint dilation, satisfies the same estimate after another fixed change in \(C_H\). There are at most \(2^{e+1}\) oriented patterns in total.

## 6. Consequence for vacuum moments and the precise scope

Put

\[
 b_* = \max_{S\text{ minimum}} b_S.
\]

Every noncritical pattern has the \(n^{-1/2}\) saving from report 86, without any no-floating assumption. A vacuum trace of length \(2q\) stays within grade \(eq\). Applying Proposition 4 and the exact Walsh representation therefore gives

\[
 \boxed{\quad
 \mathbb E\operatorname{Tr}((MM^*)^q)
 \le n^{|U|}
 \left[
 C_H n^f(q+1)^{b_*/2}
 +C_H n^{f-1/2}(q+1)^{D_H}
 \right]^{2q}.
 \quad} \tag{6.1}
\]

This conclusion uses the operator estimate, rather than inferring an operator estimate from vacuum moments. For logarithmic \(q\), it implies

\[
 \big\|\,\|M\|\,\big\|_{L^p}
 \le C_{H,A}n^{(h-s)/2}(\log(2n))^{b_*/2},
 \qquad 1\le p\le A\log(2n),
 \tag{6.2}
\]

for the colored model in the stated reduced class. Exact averaging over global role colors transfers this upper bound to its uncolored injective matrix. Finite even moments transfer under enough sign independence, namely the degree of the chosen trace polynomial, which is \(2eq\).

## 7. Boundary-internal edges and the uncolored conclusion

For an arbitrary fixed simple shape with no isolated interior roles, first remove edges internal to \(U\) or \(V\). For the ordinary graph matrix these edges multiply by diagonal sign matrices on the row and column spaces. Assign an edge internal to both boundaries to either factor once. The matrix norm is unchanged pointwise.

This removal preserves the entire separator family. Any surviving boundary-to-boundary path can be trimmed to start at its last input-boundary visit and end at its first subsequent output-boundary visit; its interior avoids both boundary sets and it uses no removed edge. Common boundary roles are handled by their zero-length paths. Conversely every path in the reduced graph was already a path in the original graph.

It also preserves every floating component after every separator. Removing edges whose endpoints are boundary roles cannot split a component in such a way that a new boundary-free part appears: a path from an interior vertex to its first boundary vertex uses no boundary-internal edge. A component already missing all surviving boundary roles has no boundary-internal edge to remove. Hence both \(s\) and \(b_*\) are unchanged.

Boundary isolates produced by this reduction are permitted by Section 4. Interior isolates cannot be produced by deleting boundary-internal edges. If no edges remain, all remaining roles are boundary roles. The colored matrix is a common-label identity block tensored with ones vectors; its bound holds directly with exponent \((h-s)/2\). The same upper bound for the uncolored injective matrix follows from its row and column degree bounds in each common-label block.

Consequently the upper estimate (6.2), exact color averaging, and the corresponding polynomial tails hold for **every fixed simple shape with no isolated interior roles**, allowing overlapping, unequal, empty, or disconnected boundaries. The exponent is one half the maximum number of floating components after a minimum separator. A globally boundary-free connected component is counted in this upper bound; the bound need not be sharp for that component, which has no varying root assignment.

This report establishes no matching general logarithmic lower bound, no assertion about simultaneous component maxima, and no sharp leading norm constant. Truly isolated interior roles are excluded because each gives a deterministic summation factor of order \(n\), rather than the square-root scale used here. No publication-priority claim is made.

