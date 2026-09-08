# Maximum exponents of all connected floating components

**Subsequent general classification (report 96):** [The full expected-norm theorem](96_graph_matrix_logarithmic_classification.md) now proves the attached-component floating-count formula for every fixed simple dense sign shape, including the global-component and isolated-interior corrections. Open-formula statements below record this report's earlier research stage. See [the current summary](100_general_classification_research_summary.md) for scope and remaining problems.

8 September 2026. Technical report 95. Mathematical proof with an independent internal audit of the conditional moments, polynomial tilt, attached-component maximum theorem, unattached-component comparison, and final scope. Publication priority and external review remain unverified.

This report determines the scalar maximum exponent of every connected
interior component. Attachment to a root gives one half-power of the
logarithm; no attachment gives none. For a single attached root it also
gives the sharp constant, with arbitrary attachment degree. These are
component theorems, not the full graph-matrix separator formula.

## 1. Model and conclusions

Let \(J\) be a fixed simple graph with \(r\) ordered root roles \(R\) and
\(c\ge1\) interior roles \(C\). Assume \(J[C]\) is connected and every
interior role has an incident edge. Primitive variables are independent
uniform signs on unordered pairs, used symmetrically with zero diagonal.
For distinct root labels \(A\), let
\[
 F_A=\sum_{\phi:C\hookrightarrow[n]\setminus A}
       \prod_{xy\in E(J)}W_{\phi(x)\phi(y)},\qquad
 L_n=\max_A|F_A|,\qquad a=|\operatorname{Aut}(J;R)|.
 \tag{1.1}
\]
The root labels are held fixed in each summand. Root-internal edges may
be omitted: their product has modulus one at every root assignment and
does not change any conclusion about absolute values. All interior roles
are distinguished; there is no division by \(a\).

**Attached component theorem.** If some edge joins \(C\) to \(R\), then
\[
 \boxed{\mathbb E L_n=\Theta_J(n^{c/2}\sqrt{\log n}).}
 \tag{1.2}
\]
More precisely, for every fixed \(\eta>0\),
\[
 \Pr\!\left\{
  (\sqrt{2a}-\eta)n^{c/2}\sqrt{\log n}
       \le L_n
       \le(\sqrt{2ar}+\eta)n^{c/2}\sqrt{\log n}
 \right\}\longrightarrow1.
 \tag{1.3}
\]
Every fixed positive moment has the corresponding two-sided order.
The bounds on constants in (1.3) are not claimed to be sharp when \(r>1\).

If \(r=1\), they coincide and give
\[
 \boxed{\frac{L_n}{\sqrt{2a}\,n^{c/2}\sqrt{\log n}}
        \longrightarrow1}
 \tag{1.4}
\]
in probability and every fixed \(L^p\), \(p>0\).
This includes every connected interior attached to the single root by
any positive number of edges. No arbitrary-coupling almost-sure sharp
limit is asserted. The stronger almost-sure lower bound in
[report 91](91_connected_rooted_maxima.md) remains available
when the root has exactly one attaching edge.

**Unattached component theorem.** If no edge joins \(C\) to \(R\), then
\(c\ge2\) under the nonisolation assumption, and
\[
 \boxed{\mathbb E L_n=
       \left(\sqrt{2a/\pi}+o(1)\right)n^{c/2}.}
 \tag{1.5}
\]
Indeed \(L_n/n^{c/2}\) converges in distribution and in every fixed
absolute moment to \(\sqrt a\,|G|\), where \(G\) is standard normal.
This is a distributional statement, not convergence to a constant.
Rootless components are included by taking \(r=0\).

By report 90, the fixed-label moment exponent is one in both cases:
\[
 \mathbb E F_A^{2q}
   =(1+o(1))a^q(2q-1)!!n^{cq}
 \tag{1.6}
\]
uniformly through every fixed polylogarithmic range of integer \(q\).
Thus the maximum definition of the earlier component parameter
\(\kappa\) is exactly one for attached components and zero for unattached
components. It is not universally interchangeable with the fixed-label
moment definition.

An edge-free isolated interior vertex is outside these theorems. It
contributes its deterministic label multiplicity, of order \(n\),
rather than the variance normalization \(n^{1/2}\).

## 2. Conditional moments and two root replicas

Choose one root \(r_*\) that has an interior neighbor. Fix all other root
labels, and choose a deterministic set \(B\) of \(N\) allowable interior
labels disjoint from the roots. Write \(F(x;\omega)\) for the field
restricted to \(B\), where \(x=(W_{r_*,j})_{j\in B}\) is the row of the
chosen root and \(\omega\) contains the internal signs of \(B\) and the
signs from every other fixed root to \(B\). The \(x_j\) are independent
uniform signs independent of \(\omega\). Set
\[
 Z_q(\omega)=\mathbb E_x F(x;\omega)^{2q},\qquad
 m_q=a^q(2q-1)!!,\qquad B_c=6c+8.
 \tag{2.1}
\]

Apply report 90's counting proof using the \(N\) available interior
labels in every labeling bound (rather than the larger ambient set).
It gives
\[
 m_q(N)_{cq}\le \mathbb E Z_q
      \le\frac{m_qN^{cq}}{1-(2cq)^{B_c}/N}.
 \tag{2.2}
\]
Unlike the exact second moment at \(q=1\), the mean in (2.2) need not be
exactly its defect-zero contribution. We will retain this distinction.

The key additional bound is
\[
 \boxed{\mathbb E Z_q^2
   \le\frac{m_q^2 N^{2cq}}{1-(4cq)^{B_c}/N}}
 \tag{2.3}
\]
whenever the denominator is positive.

To prove it, expand \(Z_q^2\) using two independent copies of the chosen
root row while sharing \(\omega\). Equivalently, the \(4q\) graph copies
fall into two groups of \(2q\), with a different formal chosen-root
label in each group. All other root labels are shared. Interior labels
come from \(B\), so they equal none of the formal root labels.

Every surviving interior label appears in at least two copies. If
\(V\) is the number of distinct such labels, the deficit is
\(d=2cq-V\). Mark every copy containing a label of multiplicity at least
three. Exactly as in report 90, there are at most \(6d\) marked copies.
An unmarked copy has a unique matching copy, propagated along the
connected interior, with identical interior image set and primitive
support.

That mate must lie in the same replica group. At least one edge goes
from the chosen root to an interior vertex. If the mate were in the
other group, this primitive edge would occur only once: its formal root
label is different there. This contradicts the surviving even-edge
condition. The mate is related by one of \(a\) root-fixing
automorphisms.

Consequently all clean pairs stay within their groups. At defect zero
their canonical count is exactly
\[
 a^{2q}((2q-1)!!)^2=m_q^2.
 \tag{2.4}
\]
At positive deficit, choose the at most \(6d\) marked positions among
\(4q\), record arbitrary partitions of their \(c\) role occurrences per
position, and pair the remaining positions within their own groups.
The count of groupwise pairings is at most \(((2q-1)!!)^2\), even if
the numbers of marked copies in the groups differ. The automorphism
count is at most \(a^{2q}\). The same estimate as report 90 therefore
bounds the number of canonical patterns by
\[
 m_q^2(4cq)^{B_c d}.
 \tag{2.5}
\]
This uses groupwise pairings, not the larger unrestricted
\((4q-1)!!\), which would lose an exponential factor in \(q\).
Multiplying by \(N^{2cq-d}\) labelings and summing proves (2.3).

Let \(\mu_q=\mathbb E Z_q\). Equations (2.2)--(2.3) imply, for
polylogarithmic \(q\) and all sufficiently large \(N\),
\[
 \frac{\operatorname{Var}Z_q}{\mu_q^2}
 \le C_c\frac{(4cq)^{B_c}}N,\qquad
 \frac{\mu_q}{m_qN^{cq}}
 =1+O_c\!\left(\frac{(4cq)^{B_c}}N\right).
 \tag{2.6}
\]
The lower falling factorial differs from \(N^{cq}\) by relative
\(O_c(q^2/N)\), which is covered by the displayed bound.

For any \(q\) proportional to \(\log n\), with \(N/n\to1\), Chebyshev's
inequality and a union bound at \(q,q+1,q+2\) show that, with probability
\(1-O_J((\log n)^{B_c+4}/n)\),
\[
 Z_j=m_jN^{cj}(1+\epsilon_j),\qquad
 |\epsilon_j|\le C q^{-2},\qquad j=q,q+1,q+2.
 \tag{2.7}
\]
The constant in the precision bound can be fixed; the resulting
polynomial in \(\log n\) may be enlarged harmlessly.

## 3. Polynomial tilting gives the Gaussian tail exponent

On the event (2.7), define a conditional probability on the chosen-root
row with density \(F^{2q}/Z_q\). Under this probability the nonnegative
quantity
\[
 Y=\frac{F^2}{aN^c}
\]
has mean and second moment
\[
 \mathbb E_{\mathrm{tilt}}Y=2q+1+O(q^{-1}),\qquad
 \mathbb E_{\mathrm{tilt}}Y^2=(2q+1)(2q+3)+O(1).
 \tag{3.1}
\]
The \(O(q^{-2})\) relative precision is sufficient: the second moment is
of order \(q^2\), so its absolute error is bounded. It follows that
\(\operatorname{Var}_{\mathrm{tilt}}Y=O(q)\).
For a fixed sufficiently large \(D\), Chebyshev's inequality puts
tilted mass at least \(3/4\) on
\[
 2q-D\sqrt q\le Y\le2q+D\sqrt q.
 \tag{3.2}
\]
Returning to the original conditional law,
\[
 \Pr_x\{Y\text{ satisfies (3.2)}\mid\omega\}
 \ge \frac{3Z_q}{4[aN^c(2q+D\sqrt q)]^q}
 \ge \exp(-q-O(\sqrt q)-O(1)).
 \tag{3.3}
\]
The final estimate follows from the factorial formula for
\((2q-1)!!\) and Stirling's bounds. Thus the conditional field has a
tail at magnitude \((1-o(1))\sqrt{2aq}\,N^{c/2}\) with probability
\(\exp(-q-o(q))\).

This step uses only three nearby conditional even moments. It does not
assume a conditional central limit theorem or an exponential
moment-generating function bound for a higher-degree chaos.

## 4. Root reservoir, collision remainder, and lower maximum

Keep the other \(r-1\) root labels fixed. From the remaining labels take
\(A_*\) of size \(M=\lfloor n^\epsilon\rfloor\), \(0<\epsilon<1\), as
candidate labels for \(r_*\). Let \(B\) consist of the labels outside
\(A_*\) and the fixed roots. For each \(i\in A_*\), restrict all interiors
to \(B\), obtaining \(F_i^B\). Conditional on the same \(\omega\), these
are independent copies of the chosen-root polynomial in Section 2.
The conditional independence holds even for several attaching edges:
different candidates use disjoint root-to-\(B\) sign arrays.

Choose
\[
 q=\lfloor(1-\delta)\log M\rfloor,\qquad 0<\delta<1.
 \tag{4.1}
\]
On (2.7), each candidate has conditional probability at least
\(M^{-(1-\delta)-o(1)}\) of the event (3.2). The probability that all
candidates fail is at most \(\exp(-M^{\delta/2})\) eventually.
The coefficient event itself has probability tending to one by (2.6).

The remainder \(R_i=F_i-F_i^B\) consists of embeddings using at least one
interior label from \(A_*\). There are at most \(C_J M n^{c-1}\) such
embeddings. Edge-support equality permits at most \(a\) partners in the
second moment, since every interior vertex has an incident edge and all
root labels are fixed. Hence
\[
 \mathbb E R_i^2\le C_J M n^{c-1}.
 \tag{4.2}
\]
The polynomial degree is at most \(e=|E(J)|\) after root-internal edges
are removed. At \(p=2\lceil\log n\rceil\), hypercontractivity and the
maximum inequality give
\[
 \left\|\max_{i\in A_*}|R_i|\right\|_{L^p}
 \le C_J n^{c/2-(1-\epsilon)/2}(\log n)^{e/2}.
 \tag{4.3}
\]
In particular this maximum is \(o(n^{c/2})\) with probability tending
to one (indeed with superpolynomially small failure at any fixed
normalized tolerance). No independence between the remainders and
retained fields is required.

Combining (3.2), (4.1), and (4.3), then taking \(\epsilon\) arbitrarily
close to one and \(\delta\) arbitrarily close to zero, proves for every
\(\eta>0\)
\[
 \Pr\{L_n\ge(\sqrt{2a}-\eta)n^{c/2}\sqrt{\log n}\}\to1.
 \tag{4.4}
\]
The probability bound on the conditional-moment event is not summable
as stated. This proof therefore asserts convergence in probability,
not an arbitrary-coupling almost-sure lower bound.

## 5. Sharp upper bound for one root and moment convergence

For any fixed root assignment, report 90 supplies
\[
 \mathbb E F_A^{2q}=(1+o(1))a^q(2q-1)!!n^{cq}
\]
uniformly for \(q\) proportional to \(\log n\).
For \(x=\lambda n^{c/2}\sqrt{\log n}\), take
\(q=\lfloor\lambda^2\log n/(2a)\rfloor\).
Stirling's formula and Markov's inequality give
\[
 \Pr\{|F_A|>x\}\le n^{-\lambda^2/(2a)+o(1)}.
 \tag{5.1}
\]
There are at most \(n^r\) root assignments, so a union bound proves the
upper half of (1.3). For \(r=1\), (4.4) and (5.1) prove (1.4) in
probability.

The maximum moment upper bound in report 90 gives uniformly bounded
moments of every fixed positive order after normalization by
\(n^{c/2}\sqrt{\log n}\). At a higher fixed exponent it gives uniform
integrability, proving (1.4) in every fixed \(L^p\). For general \(r\),
the same upper bound and (4.4) give the two-sided order of every fixed
positive moment and (1.2).

## 6. Components with no root attachment

Let \(Z_n\) be the completely unrestricted rootless graph factor of the
connected graph \(J[C]\), summing over all \(c\) distinct labels.
By the rootless case of report 90,
\[
 Z_n/n^{c/2}\ \Longrightarrow\ \sqrt a\,G.
 \tag{6.1}
\]
For completeness, its even moments converge to the Gaussian ones by
that theorem. At every fixed odd order, the same clean-pair argument
forces at least one label of multiplicity at least three, since an odd
number of copies cannot be entirely paired. The number of labels is
strictly below \(c\) times half the number of copies. The finitely many
canonical patterns therefore contribute \(o(1)\) to the normalized odd
moment of order \(\ell\). Gaussian moment determinacy
then gives (6.1). Higher even moment bounds give convergence of every
fixed absolute moment.

The difference \(F_A-Z_n\) consists of embeddings using at least one of
the \(r\) excluded root labels. For fixed \(A\) there are \(O_J(n^{c-1})\)
such embeddings, and rootless edge-support orthogonality gives
\[
 \|F_A-Z_n\|_{L^2}\le C_J n^{(c-1)/2}.
 \tag{6.2}
\]
If root-internal edges were retained, first strip their common sign
from \(F_A\), which leaves its absolute value unchanged.
At a moment proportional to \(\log n\), hypercontractivity and a union
bound over at most \(n^r\) assignments yield, for every fixed \(p>0\),
\[
 \left\|\max_A|F_A-Z_n|\right\|_{L^p}
 \le C_{J,p}n^{(c-1)/2}(\log(2n))^{|E(J[C])|/2}.
 \tag{6.3}
\]
For \(r=0\) the difference is zero. The right side is \(o(n^{c/2})\).
Since
\[
 \big|\max_A|F_A|-|Z_n|\big|\le\max_A|F_A-Z_n|,
\]
equation (6.1) and convergence of absolute moments prove (1.5) and
its distributional strengthening.

## 7. Consequences for the separator conjecture

For a connected component \(C\) floating after deletion of a separator
\(S\), take its root set to be \(S\) and retain its internal and
attachment edges. Except for an isolated edge-free vertex, the maximum
component exponent is now explicit:
\[
 \boxed{\kappa_{\max}(C,S)
       =\mathbf1_{\{N_H(C)\cap S\ne\varnothing\}}.}
 \tag{7.1}
\]
The moment exponent equals one in either nonisolated case.
Globally floating components therefore retain the exact distinction
identified in report 62.

If every original connected component meets a boundary, every
separator-floating component has an attachment to that separator.
For this class, after separately removing isolated interior roles,
the proposed matrix formula reduces to the concrete conjecture
\[
 \mathbb E\|M_H\|\stackrel{?}{=}
 \Theta_H\!\left(
 n^{(h-s)/2}(\log n)^{b_*(H)/2}\right),\qquad
 b_*(H)=\max_{S\ {\rm minimum}}
 \#\{C\text{ component of }H-S:C\cap(U\cup V)=\varnothing\}.
 \tag{7.2}
\]
Equation (7.2) is not proved here. The zero-count case is report 85.
Report 92 verifies it sharply for all crossed-parallel shapes;
report 94 resolves simultaneous attainment and injectivity for a broad
rooted branch family. In general, component maxima may depend on
incompatible separator labels, and the matrix factors and occupation
operators still require joint control.

The component exponent no longer needs to be defined by assuming the
existence of an unknown polylogarithmic asymptotic. Its existence and
value are proved above. This removes one issue from C', while leaving
the general matrix composition question open.

## 8. Independence and provenance

The conditional maximum lower proof uses full independence of a
polynomial number of candidate-root arrays. It is not transferred here
to merely logarithmic-wise independent primitives. Scalar polynomial
moment identities still transfer under sufficient finite independence,
as specified in report 90, but that does not automatically preserve this
conditional argument.

The finite connected-component moment theorem and the root-reservoir
method are internal inputs in reports 90 and 91. Fixed-degree Boolean
hypercontractivity is the published inequality referenced there.
Connected unrooted Gaussian graph factors have classical prior art;
the [bounded source comparison](../work/floating_continuation_sources.md)
records that context. No publication-priority or external-review claim
is made.
