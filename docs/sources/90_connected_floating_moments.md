# Connected floating fields and the critical occupation operators

**Subsequent general classification (report 96):** [The full expected-norm theorem](96_graph_matrix_logarithmic_classification.md) now proves the attached-component floating-count formula for every fixed simple dense sign shape, including the global-component and isolated-interior corrections. Open-formula statements below record this report's earlier research stage. See [the current summary](100_general_classification_research_summary.md) for scope and remaining problems.

**Subsequent maximum theorem:** [Report 95](95_connected_component_maximum_classification.md) proves the matching maximum order for every attached connected component and the sharp maximum constant with one root. The scalar moments and operator reduction below remain the inputs to that theorem.

Date: 8 September 2026. Technical report 90.

This report proves asymptotically exact Gaussian even moments for every connected floating interior component, including the uncolored injective model, throughout every fixed polylogarithmic moment range. It then gives an explicit logarithmic upper bound for shapes whose only minimum separators are their boundaries, and identifies the remaining critical operators for a general shape. It does not assert the full conjectured logarithmic exponent or a matching maximum lower bound for every attachment pattern.

## 1. A connected interior field

Let \(J\) be a fixed simple graph with an ordered set of root roles \(R\) and an interior set \(C\), where \(c=|C|\ge1\). Assume that \(J[C]\) is connected and every interior vertex is incident to an edge of \(J\). A one-vertex interior is allowed if that vertex has a root neighbor. Edges with both endpoints in \(R\) can be omitted: at fixed root labels their product is a common sign and does not affect absolute moments.

Fix distinct root labels \(A\) in \([n]\), and set

\[
 F_A=\sum_{\phi:C\hookrightarrow[n]\setminus A}
       \prod_{xy\in E(J)}\varepsilon_{\phi(x)\phi(y)},
\]

where \(\phi\) agrees with the prescribed root labels. Primitive unordered edges carry independent uniform signs. Let

\[
a=|\operatorname{Aut}(J;R)|,
\qquad B_c=6c+8,
\]

where the automorphisms fix each root role pointwise. Removing root-internal edges does not change this automorphism group.

**Proposition 1 (finite scalar moment bounds).** For every integer \(q\ge1\) such that

\[
 \rho=\frac{(2cq)^{B_c}}n<1,
\]

one has, uniformly over the fixed root labels,

\[
 \boxed{\quad
 a^q(2q-1)!!(n-|R|)_{cq}
 \le \mathbb E F_A^{2q}
 \le \frac{a^q(2q-1)!!}{1-\rho}\,n^{cq}.
 \quad} \tag{1.1}
\]

Here the falling factorial is zero if there are fewer than \(cq\) available labels. The same upper bound holds if each interior role is restricted to its own prescribed, disjoint label class. For the ordinary uncolored field, for every fixed \(B>0\), the two bounds imply the stronger conclusion

\[
 \boxed{\quad
 \mathbb E F_A^{2q}
 =(1+o(1))a^q(2q-1)!!n^{cq},
 \qquad 1\le q\le(\log n)^B,
 \quad} \tag{1.2}
\]

uniformly over the root labels and the indicated integers \(q\). Thus the fixed-label even moments are asymptotically Gaussian throughout this range, including arbitrary numbers of attachment edges and root roles. In particular,

\[
 \|F_A\|_{L^{2q}}
 \le (1+o(1))\sqrt{2aq}\,n^{c/2},
 \qquad 1\le q\le(\log n)^B,
 \tag{1.3}
\]

where the displayed constant is only a convenient upper bound, not a sharp asymptotic at fixed \(q\).

### Proof of Proposition 1

Expand the \(2q\)-th moment into ordered lists of \(2q\) injective embeddings. A surviving list has every primitive edge appearing an even number of times. The following argument needs only that every such edge appears at least twice.

Every interior image label appears in at least two copies: otherwise an edge incident to its unique occurrence would be a singleton primitive edge. Interior labels cannot equal root labels. If \(V\) is the number of distinct interior image labels, put

\[
 d=cq-V\ge0.
\]

For a label of multiplicity \(k\), multiplicity means the number of copies containing it; injectivity permits at most one occurrence per copy. The total excess above multiplicity two is

\[
 \sum_{\text{interior labels}}(k-2)=2d.
 \tag{1.4}
\]

Mark every copy containing a label of multiplicity at least three. Since \(k\le3(k-2)\) for \(k\ge3\), the number \(s\) of marked copies satisfies

\[
 s\le\sum_{k\ge3}k\le6d. \tag{1.5}
\]

Consider an unmarked copy \(i\). Pick an interior image label \(x\). Its only other occurrence lies in one copy \(j\). Each primitive edge of copy \(i\) incident to \(x\) must occur in copy \(j\), because no third copy contains \(x\). If the other endpoint is an interior label, this identifies its second occurrence with copy \(j\) as well. Connectivity of \(J[C]\) propagates this statement to every interior label of copy \(i\). Copy \(j\), having exactly \(c\) interior labels, has the same complete interior image set. It is itself unmarked. Every edge of the two copies has an interior endpoint, so their full primitive edge supports coincide. The two ordered embeddings differ by precisely a root-fixing automorphism of \(J\).

Consequently, all unmarked copies form isolated pairs. Different such pairs have disjoint interior image sets, and no marked copy uses any label from an unmarked pair. The number \(s\) is even.

We now count canonical equality patterns of interior labels; canonical labels are assigned by their first occurrence when copy positions and then the fixed interior-role order are scanned. At defect zero every copy is paired, giving exactly

\[
 N_{q,0}=a^q(2q-1)!!.
 \tag{1.6}
\]

For \(d\ge1\), a pattern is encoded by its marked positions, a pairing of the other positions, a rooted automorphism for each paired return, and an arbitrary equality partition of the \(cs\) marked role occurrences. This is a genuine reconstruction: each first unmarked copy introduces \(c\) new canonical labels, its partner is determined by the stored automorphism, and marked labels are disjoint from all these labels. The marked partition is read in the same canonical scan order. Thus

\[
 N_{q,d}\le
 a^q(2q-1)!!
 \sum_{0\le s\le\min(2q,6d)}
       {2q\choose s}(cs)^{cs},
 \tag{1.7}
\]

using \(0^0=1\). We have enlarged the set of possible marked partitions and need not demand that the encoded pattern has exactly defect \(d\). Also \((2q-s-1)!!\le(2q-1)!!\), with the empty pairing counted as one.

For \(s\le2q\), each summand in (1.7) is at most

\[
 (2cq)^{(c+1)s}\le(2cq)^{6(c+1)d}.
\]

There are at most \(2q+1\le(2cq)^2\) summands. Since \(d\ge1\),

\[
 N_{q,d}\le a^q(2q-1)!!(2cq)^{(6c+8)d}.
 \tag{1.8}
\]

An equality pattern with \(V=cq-d\) labels has at most \(n^V\) actual labelings. Summing (1.6) and (1.8) over \(d\ge0\) proves the upper bound in (1.1). Every defect-zero pattern has exactly \((n-|R|)_{cq}\) actual labelings, and all of them survive, proving the lower bound. For \(q\le(\log n)^B\), this falling factorial divided by \(n^{cq}\) tends uniformly to one, while \(\rho\to0\), proving (1.2). A colored moment expands over a subset of the uncolored embeddings, and every surviving expectation is nonnegative, so the same upper bound applies. Finally \((2q-1)!!\le(2q)^q\) gives (1.3). \(\square\)

**Important scope checks.** Root roles may have no neighbors; they merely exclude finitely many label choices. A rootless connected interior with at least two vertices is allowed. An edge-free singleton interior is excluded: its field is deterministic of order \(n\), rather than \(\sqrt n\). The proof does not require a bound on the number of edges beyond the fixed-shape assumption.

## 2. Maximum over root labels and products of components

Let \(r=|R|\), and maximize over any collection \(\mathcal A\) of at most \(n^r\) distinct root assignments. For \(2q\ge p\),

\[
 \left\|\max_{A\in\mathcal A}|F_A|\right\|_{L^p}
 \le \left(\sum_{A\in\mathcal A}\mathbb E|F_A|^{2q}\right)^{1/(2q)}.
 \tag{2.1}
\]

Choose \(q\ge(r+1)\log(2n)\) and \(2q\ge p\). Proposition 1 then gives, for every fixed \(A_0>0\),

\[
 \boxed{\quad
 \left\|\max_A|F_A|\right\|_{L^p}
 \le C_{J,A_0}n^{c/2}\sqrt{\log(2n)},
 \qquad 1\le p\le A_0\log(2n).
 \quad} \tag{2.2}
\]

The finitely many smaller \(n\), before the geometric bound applies, can be absorbed into the constant. There is no independence assumption between different root assignments. Thus one connected floating component costs **at most one half-power of the logarithm** in this upper bound, regardless of its internal edge count or number of attachment edges. This does not prove that the half-power is necessary.

For finitely many component fields \(F^{(1)},\ldots,F^{(b)}\), Hölder gives

\[
 \left\|\prod_{j=1}^b\max_A|F_A^{(j)}|\right\|_{L^p}
 \le C n^{(c_1+\cdots+c_b)/2}
         (\log(2n))^{b/2}
 \tag{2.3}
\]

through the same logarithmic range, with a changed fixed constant. Independence between the component fields is not needed.

Every finite even-moment assertion transfers exactly to \(k\)-wise independent signs whenever \(k\ge2q|E(J)|\). Bounds using maxima and Hölder therefore require only \(k\ge C_{J,A_0}\log(2n)\), with the constant chosen large enough for all the used even moments.

## 3. Exact classification of critical occupation patterns

Take a fixed graph shape \(H\) with disjoint boundaries \(U,V\), interior \(I\), no isolated roles, and no edges internal to either boundary. Set \(h=|V(H)|\), let \(s\) be the minimum separator size, and \(f=(h-s)/2\). The graph need not satisfy C0′ or have only boundary minimum separators.

For an occupied abstract edge set \(F\subseteq E(H)\), define exactly as in report 86

\[
 R_F=\{x\in U\cup I:\delta_H(x)\subseteq F\},
 \qquad
 Z_F=\{x\in V\cup I:\delta_H(x)\cap F=\varnothing\},
\]

and \(S_F=V(H)\setminus(R_F\cup Z_F)\). Nonisolated roles make \(R_F\) and \(Z_F\) disjoint. There is no edge between them; hence \(S_F\) is a separator and

\[
 |R_F|+|Z_F|\le h-s.
\]

Call \(F\) critical when equality holds. The following description is exact.

**Proposition 2 (critical-pattern description).** Every critical pattern is obtained from a minimum separator \(S\) as follows. Each component of \(H-S\) meeting \(U\) lies in \(R_F\), each component meeting \(V\) lies in \(Z_F\), and each component meeting neither boundary may be assigned wholly to either side. All edges incident to \(R_F\) belong to \(F\), all edges incident to \(Z_F\) lie outside \(F\), and only the edge choices inside \(S\) remain to be specified. Retain exactly those choices for which each role in \(S\) has the required signature: an input role has an unoccupied incident edge, an output role has an occupied incident edge, and an interior role has both kinds.

**Proof.** No \(R_F\)-to-\(Z_F\) edge implies that each component of \(H-S_F\) is monochromatic. A component meeting \(U\) cannot lie in \(Z_F\), and the opposite statement holds for \(V\). All incident-edge statements follow from the definitions. Conversely, a construction with the stated signatures has \(S_F=S\), so it is critical. \(\square\)

The Schur estimate in report 86 did not use C0′. At occupation grades bounded by \(K\), every noncritical pattern operator has norm at most

\[
 (1+2K)^h n^{f-1/2}.
 \tag{3.1}
\]

Consequently, if \(\mathcal K_S^{(K)}\) denotes the sum, in both directions of the self-adjoint dilation, of the compressed critical-pattern operators with signature separator \(S\), then the same exact Walsh lift gives

\[
 \mathbb E\operatorname{Tr}((MM^*)^q)
 \le n^{|U|}
 \left[
   \sum_{S\text{ minimum}}\|\mathcal K_S^{(eq)}\|
    +2^{e+1}(1+2eq)^h n^{f-1/2}
 \right]^{2q}.
 \tag{3.2}
\]

Here \(e=|E(H)|\), and the matrices are colored. Thus all possible loss of the principal power of \(n\) is localized to the explicitly classified critical operators. Proposition 1 by itself does not estimate their norm simultaneously: floating allocations at different separators need not be compatible, and the occupied support couples the component factors.

If the only minimum separators are \(U\) and/or \(V\), this description simplifies. For \(S_F=U\), the set \(R_F\) is a union of components of \(H-U\) missing \(V\), and \(F\) consists exactly of all their incident edges. The dual statement holds for \(S_F=V\). In particular, floating components are precisely the additional critical choices that C0′ eliminated in report 86.

## 4. An irreducible logarithmic bound

The following bounded consequence uses the scalar theorem and the completed C0′ theorem rather than asserting an unproved norm bound for every operator in (3.2).

**Theorem 3.** Let \(H\) be a fixed connected simple graph with nonempty disjoint ordered boundaries \(U,V\). Assume every minimum separator equals \(U\) or \(V\). Let \(s=\min(|U|,|V|)\), and let \(\mathcal B\) consist of the components floating after each boundary that is a minimum separator. More explicitly, include the components of \(H-U\) missing \(V\) if \(|U|=s\), and include the components of \(H-V\) missing \(U\) if \(|V|=s\). Let \(b=|\mathcal B|\).

For the ordinary uncolored injective graph matrix and independent signs, for every fixed \(A_0>0\),

\[
 \boxed{\quad
 \big\|\,\|M_H\|\,\big\|_{L^p}
 \le C_{H,A_0}
 n^{(h-s)/2}(\log(2n))^{b/2},
 \qquad 1\le p\le A_0\log(2n).
 \quad} \tag{4.1}
\]

The result transfers to \(k\)-wise independent signs when \(k\ge C_{H,A_0}\log(2n)\). Choosing a sufficiently high logarithmic moment gives an arbitrary prescribed polynomial upper tail after changing the fixed threshold constant, and therefore an eventual almost-sure upper bound under any coupling across \(n\).

### Proof

First work with one fixed global role coloring, assigning disjoint label classes to all roles. Edges internal to a boundary multiply by a diagonal sign matrix and may be removed for the norm estimate. Their removal does not change the separator family or any floating interior component.

A component \(C\) of \(H-U\) missing \(V\) has all its external neighbors in \(U\). Connectivity of \(H\) implies that it has at least one such neighbor. The analogous statement holds on the other side. A component floating at \(U\) cannot intersect one floating at \(V\): it remains connected to a vertex of \(U\) after deleting \(V\). Thus the listed components are pairwise disjoint, including across the two families.

Delete their interior vertices to obtain a core \(H_0\), retaining all boundary roles. The following path observation is useful: every surviving \(U\)-to-\(V\) path can be shortened to start at its last visit to \(U\) and end at its first subsequent visit to \(V\). Its interior then avoids both boundary sets. Such a path cannot enter a component attached only through \(U\), or one attached only through \(V\). Therefore, for every vertex set \(T\),

\[
 T\text{ separates }U,V\text{ in }H
 \quad\Longleftrightarrow\quad
 T\cap V(H_0)\text{ separates }U,V\text{ in }H_0.
 \tag{4.2}
\]

The minimum separator size and family are unchanged. In particular no minimum separator can contain a deleted role.

The core satisfies C0′. To see this at \(U\), components originally floating at \(U\) have been removed. Every remaining interior vertex originally had a path to \(V\) in \(H-U\). Trim this path at its first \(V\)-vertex; it cannot pass through a removed component attached only through \(V\), and it could not have entered another component of \(H-U\). Hence it still reaches \(V\) after all deletions. The statement at \(V\) is symmetric. Only boundaries that are minimum separators need to be considered. Isolated boundary roles in the core are allowed by the full theorem in report 85.

Global role coloring makes the factorization exact:

\[
 M_H^{\mathrm{col}}=D_U M_{H_0}^{\mathrm{col}}D_V,
 \tag{4.3}
\]

where a diagonal entry of \(D_U\) is the product of the scalar fields corresponding to the removed \(U\)-attached components, evaluated at the input root labels, and similarly for \(D_V\). A missing family gives the identity. There are no collision corrections because different roles have disjoint label classes. Each component's interior is connected, so Proposition 1 applies. Hölder, (2.3), and the C0′ logarithmic-moment bound for the core give

\[
 \big\|\,\|M_H^{\mathrm{col}}\|\,\big\|_{L^p}
 \le C n^{(h_0-s)/2}
       n^{(h-h_0)/2}(\log(2n))^{b/2}.
\]

Finally, the exact averaging identity over independent uniform role colors is

\[
 M_H=h^h\,\mathbb E_{\mathrm{colors}} M_H^{\mathrm{col}}.
\]

Minkowski transfers the estimate to the ordinary injective matrix. This proves (4.1). All uses of expectation are bounded by even polynomial moments of order \(O_H(\log n)\), so matching those moments gives the stated limited-independence transfer. Markov's inequality with \(p\) a sufficiently large multiple of \(\log n\) gives the tail and Borel–Cantelli consequences. \(\square\)

**Scope of the exponent.** If the boundaries have different sizes, only the smaller is a minimum separator, so \(b\) is exactly the floating-component count at the unique minimum separator. If they have equal sizes, (4.1) uses the **sum** of the two floating-component counts. It does not replace that sum by their maximum. Proving such an improvement, or the general conjectured separator formula, requires a further argument.

## 5. What remains beyond this note

The main new input is the connected-interior moment pairing theorem: excess label multiplicity controls all failures of isolated whole-copy pairing, even without role coloring. It proves exact asymptotically Gaussian even moments through every fixed polylogarithmic range, so the fixed-label moment exponent of every such component is one. It also shows that edge count is not the correct upper cost for an individual connected floating field. Matching maximum lower bounds with several root attachments, and the way several critical minimum separators combine, remain separate issues. Equation (3.2) and Proposition 2 isolate the latter without silently multiplying or maximizing incompatible separator contributions.

No publication-priority claim is made. The proofs here are internal continuations of reports 85–88. The scalar pairing argument, its canonical reconstruction, and the critical-pattern and irreducible consequences have passed two independent internal reviews; external review remains outstanding.

