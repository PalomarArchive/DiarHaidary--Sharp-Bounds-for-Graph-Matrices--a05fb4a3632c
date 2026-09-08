# Separator extremes survive in the graph-matrix norm

Date: 8 September 2026. Technical report 98.

This report proves the general logarithmic lower bound in the dense
independent sign model. It combines a norm contraction onto a fixed
coloring, a gauge identity for normalized separator columns, and
simultaneous excursions of colored floating components.
The full assembled argument received independent internal audits,
including the all-root conditional moments and the global-component
and isolated-interior extensions. External review and publication
priority remain unverified.

## 1. Model and the core lower bound

Let \(H\) be a fixed finite simple graph with \(h\) distinguished roles
and ordered boundaries \(U,V\). Roles are distinct within each boundary
list; the lists may overlap or be empty. Every embedding is globally
injective, and every edge uses the same symmetric zero-diagonal
Rademacher matrix, with independent uniform signs above the diagonal.
Let \(M_{H,n}\) be its graph matrix.

First assume every connected component of \(H\) meets \(U\cup V\).
In particular, there is no isolated interior role. Boundary isolates
are allowed. Let \(s\) be the minimum size of a vertex separator, with
zero-length paths at common boundary roles included. Define
\[
 b_S=\#\{C\text{ component of }H-S:C\cap(U\cup V)=\varnothing\},
 \qquad b_*=\max_{S\ {\rm minimum}}b_S.
 \tag{1.1}
\]
Then
\[
 \boxed{\mathbb E\|M_{H,n}\|
 \ge c_H n^{(h-s)/2}(\log(2n))^{b_*/2}}
 \tag{1.2}
\]
for all sufficiently large \(n\).

Together with [report 97](97_critical_separator_occupation_upper.md),
this gives the two-sided expected order and the two-sided order of
every fixed positive moment. The lower proof here is for full
independence. It does not claim a lower bound with probability tending
to one for the uncolored matrix, or a general almost-sure logarithmic
lower bound.

## 2. A Fourier projection from the uncolored matrix to one coloring

Multipartite restriction for lower bounds has an explicit precedent in [BLNV, Remark 4.9](https://arxiv.org/html/2412.18468v2). The parity-projection implementation is proved below; its separate method priority is unverified.

This section only requires that \(H\) have no isolated interior roles;
globally floating components are allowed.
Choose disjoint deterministic pools \(P_x\), one for each role \(x\).
Let \(M^{\rm col}\) retain exactly the embeddings with \(\phi(x)\in P_x\).
Write
\[
 a_H=|\operatorname{Aut}(H;U\cup V)|,
\]
where every boundary role is fixed pointwise.
For every \(p\ge1\),
\[
 \boxed{\big\|\,\|M_{H,n}\|\,\big\|_{L^p}
       \ge a_H\big\|\,\|M^{\rm col}\|\,\big\|_{L^p}.}
 \tag{2.1}
\]

Compress the original row and column spaces to their prescribed boundary
pools. This cannot increase the matrix norm. Average the compressed
matrix over every primitive sign outside the allowed edge blocks
\[
 \mathcal B_{xy}=\{\{i,j\}:i\in P_x,\ j\in P_y\},
 \qquad xy\in E(H).
 \tag{2.2}
\]
A graph monomial has distinct primitive edges, so it survives this
conditional expectation only if all its edges belong to allowed blocks.

There are \(e=|E(H)|\) disjoint blocks. Independently flip all signs in
each block by a sign \(\sigma_{xy}\), and apply the Fourier projection
\[
 \mathcal Q X
 =2^{-e}\sum_{\sigma\in\{\pm1\}^e}
       \left(\prod_{xy\in E(H)}\sigma_{xy}\right)X(W^\sigma).
 \tag{2.3}
\]
This retains exactly the monomials using an odd number of edges from
every block. A surviving monomial has only \(e\) edges in total.
Consequently it uses each allowed block exactly once.

Every nonisolated target pool is therefore occupied. Boundary
compression occupies the pools of all isolated boundary roles as well.
There are \(h\) source vertices and \(h\) occupied pools, so each source
vertex occupies a different pool. The induced map from roles to pools
is a bijection carrying the shape edge set onto itself and fixing every
boundary role. It is precisely a boundary-fixing automorphism.
Conversely, every such automorphism gives a surviving colored embedding.
Thus the resulting random matrix is exactly
\[
 \mathcal Q\,\mathbb E_{\rm outside}
          [\text{boundary compression of }M_{H,n}]
   =a_H M^{\rm col}.
 \tag{2.4}
\]

Conditional expectation is a contraction in the \(L^p\) norm of a
matrix norm, by Jensen. The signed average (2.3) is a contraction by
Minkowski and invariance of the independent sign law under block flips.
Equation (2.1) follows. If \(e=0\), every role is a boundary role under
the no-isolated-interior assumption, the averaging is empty, and the
same conclusion holds.

This is an expectation and moment comparison, not a pointwise
comparison between the two matrices for a fixed \(W\).

## 3. Factorization at a minimum separator

Return to the core assumption of Section 1. Fix a minimum separator
\(S\), and give every role a pool of the same size
\(m=\lfloor n/h\rfloor\), discarding unused labels.
Let \(\mathscr L\) be the components of \(H-S\) meeting \(U\), and
\(\mathscr R\) those meeting \(V\). A component cannot meet both.
The remaining components \(C_1,\ldots,C_b\) are floating.

Form \(L\) from \(S\) and \(\mathscr L\), with rows indexed by \(U\) and
columns by \(S\); form \(R\) from \(S\) and \(\mathscr R\), with rows
indexed by \(S\) and columns by \(V\). Edges internal to \(S\) are
excluded from both. Common boundary roles impose their usual equality
constraints. Then the colored matrix factors exactly:
\[
 M^{\rm col}=L D R.
 \tag{3.1}
\]
The separator-diagonal entry is
\[
 D_A=\chi_{H[S]}(A)\prod_{j=1}^b F_{j,A},
 \tag{3.2}
\]
where \(\chi_{H[S]}(A)\) is a sign and \(F_{j,A}\) is the colored
scalar field of component \(C_j\) at separator labels \(A\).
Distinct role pools enforce injectivity across every factor.

The primitive edge-role blocks of \(L,R,D\) are disjoint.
These three random objects are therefore independent, even though
their matrix indices share separator labels.
Let
\[
 \ell=|V(L)\setminus S|,\quad r'=|V(R)\setminus S|,\quad
 c_j=|C_j|.
\]
Then \(\ell+r'+\sum_jc_j=h-s\).

## 4. Normalized columns preserve a chosen diagonal extreme in expectation

Fix a separator tuple \(A\), and define
\[
 u_A=\frac{Le_A}{\|Le_A\|},\qquad
 v_A=\frac{R^{\mathsf T}e_A}{\|R^{\mathsf T}e_A\|},
 \tag{4.1}
\]
taking either vector to be zero when its denominator is zero.
The exact gauge identities are
\[
 \boxed{\mathbb E_L[L^{\mathsf T}u_A]
       =e_A\,\mathbb E_L\|Le_A\|,\qquad
       \mathbb E_R[Rv_A]
       =e_A\,\mathbb E_R\|R^{\mathsf T}e_A\|.}
 \tag{4.2}
\]

For the first identity consider a tuple \(B\ne A\). Pick a separator
role \(z\) on which they differ. If \(z\in U\), the columns \(Le_A,Le_B\)
have disjoint row support, because that common boundary coordinate is
fixed by the separator tuple.

Otherwise \(z\notin U\). Minimality of \(S\) implies that \(z\) has an
edge to a left component. Indeed \(S\setminus\{z\}\) fails to separate
\(U,V\); truncate a witnessing path at its first separator vertex,
which is \(z\). Its preceding vertex lies in a component meeting \(U\)
and avoiding \(S\). Fix one such abstract edge \(zx\).

Flip every sign in its edge block whose \(z\)-label equals \(B_z\).
Each monomial in column \(Le_B\) contains exactly one such edge and
changes sign. Column \(Le_A\) and its normalization remain unchanged,
since \(A_z\ne B_z\). This sign-law symmetry makes
\(\mathbb E\langle Le_B,u_A\rangle=0\).
The \(A\)-coordinate is \(\mathbb E\|Le_A\|\), proving the identity.
The right-side proof is identical. Zero-length common-boundary paths
cause no exception.

Now choose \(A\) as a measurable maximizer of \(|D_A|\), with deterministic
tie breaking, depending only on \(D\). Conditional on \(D\), independence
and (4.2) give
\[
 \mathbb E_{L,R}[u_A^{\mathsf T}LDRv_A\mid D]
 =D_A\,\alpha_L\alpha_R,\quad
 \alpha_L=\mathbb E\|Le_A\|,\quad
 \alpha_R=\mathbb E\|R^{\mathsf T}e_A\|.
 \tag{4.3}
\]
The two expectations are uniform in \(A\), by within-pool relabeling.
Multiplying the test form by the sign of \(D_A\) and using
\(\|u_A\|,\|v_A\|\le1\) proves
\[
 \boxed{\mathbb E\|LDR\|\ge
       \alpha_L\alpha_R\,\mathbb E\max_A|D_A|.}
 \tag{4.4}
\]
No condition number, inverse, or pointwise near-isometry estimate for
the side matrices is required.

## 5. The side columns have the full polynomial scale

Colored edge-support orthogonality gives exactly
\[
 \mathbb E\|Le_A\|^2=m^\ell,\qquad
 \mathbb E\|R^{\mathsf T}e_A\|^2=m^{r'}.
 \tag{5.1}
\]
Every interior role in either side has an incident edge. Isolated
output boundary roles only duplicate entries over their free label
coordinates. Thus two summands with the same output labels pair only
when all summed colored labels agree; every complete free assignment
contributes one.

For a vector \(X\) whose entries are sign polynomials of degree at most
\(d\), scalar Boolean hypercontractivity and Minkowski give
\[
 \left(\mathbb E\|X\|_2^4\right)^{1/2}
 \le\sum_i\left(\mathbb E X_i^4\right)^{1/2}
 \le3^d\sum_i\mathbb E X_i^2
 =3^d\mathbb E\|X\|_2^2.
 \tag{5.2}
\]
Paley--Zygmund applied to \(\|X\|_2^2\) implies
\(\mathbb E\|X\|_2\ge c_d(\mathbb E\|X\|_2^2)^{1/2}\).
Hence
\[
 \alpha_L\ge c_Hm^{\ell/2},\qquad
 \alpha_R\ge c_Hm^{r'/2}.
 \tag{5.3}
\]
An empty side contributes the identity register and \(\alpha=1\).

## 6. All colored floating components become large at one separator tuple

Every \(C_j\) has an edge to \(S\): otherwise it would be an original
connected component missing both boundaries, contrary to Section 1.
If \(b=0\), \(\max|D_A|=1\), and no maximum argument is needed.
Suppose \(b\ge1\); then \(S\ne\varnothing\).

Enumerate the labels in every separator-role pool as
\(\lambda_z(1),\ldots,\lambda_z(m)\), and use the \(m\) synchronous tuples
\[
 A^{(i)}=(\lambda_z(i))_{z\in S},\qquad 1\le i\le m.
 \tag{6.1}
\]
Condition on the internal primitive signs of every floating component.
Different components use disjoint edge-role blocks, and different
tuples in (6.1) use disjoint separator-to-interior sign arrays.
Consequently the fields \(F_{j,A^{(i)}}\) are conditionally independent
over both \(j\) and \(i\).

For one component of size \(c\), let
\(Z_q=\mathbb E_{\rm root\ arrays}F^{2q}\), conditional on its interior.
The colored, all-root-replica version of report 95 gives
\[
 \mathbb E Z_q=(1+o(1))(2q-1)!!m^{cq},\qquad
 \frac{\operatorname{Var}Z_q}{(\mathbb E Z_q)^2}
       \le C_c\frac{(4cq)^{6c+8}}m
 \tag{6.2}
\]
through every fixed polylogarithmic range.

Here are the changes to the stated scalar proof. At defect zero a
whole-copy pair respects every role color, so its automorphism factor
is one. Its exact labeling contribution is \((m)_q^c\), rather than a
single falling factorial for an uncolored interior. For the second
moment of \(Z_q\), clone all separator-to-interior arrays between the
two groups of copies. At least one attachment edge forces every clean
pair into its own replica group, just as when only one root was cloned.
The second-moment defect-zero contribution is
\(((2q-1)!!)^2(m)_{2q}^c\). Marked-copy counts and the geometric
positive-defect bound are unchanged. Comparing the upper second moment
with the squared lower first moment proves (6.2).

Take \(q=\lfloor\delta\log m\rfloor\) for a sufficiently small fixed
\(\delta>0\). With probability tending to one over all the finitely many
component interiors, every component satisfies
\[
 Z_q\ge\tfrac12(2q-1)!!m^{cq},\qquad
 Z_{2q}\le2(4q-1)!!m^{2cq}.
 \tag{6.3}
\]
Conditional Paley--Zygmund for \(F^{2q}\) then yields
\[
 \Pr\{|F|\ge c\,m^{c/2}\sqrt q\mid\text{interior}\}
 \ge\frac{((2q-1)!!)^2}{32(4q-1)!!}
 \ge \exp(-Cq).
 \tag{6.4}
\]
The last inequality and the magnitude follow from elementary factorial
bounds; constants can absorb finitely many small \(q\).

At one tuple, the probability of all \(b\) component excursions is at
least \(\exp(-Cbq)\). Choose \(\delta\) with \(Cb\delta<1/2\).
The \(m\) independent conditional tuples make the chance of no joint
success at most \(\exp(-m^{1/2})\) eventually. Including the event (6.3)
therefore gives
\[
 \Pr\!\left\{
 \max_A\prod_j|F_{j,A}|
       \ge c_Hm^{(\sum_jc_j)/2}(\log m)^{b/2}
 \right\}\longrightarrow1.
 \tag{6.5}
\]
This is simultaneous attainment at a single separator tuple.
The internal sign \(\chi_{H[S]}\) has no effect on its absolute value.

## 7. Finishing the core lower bound and fixed moments

Choose a minimum separator attaining \(b_*\). Equations (4.4), (5.3),
and (6.5) imply
\[
 \mathbb E\|M^{\rm col}\|
       \ge c_Hm^{(h-s)/2}(\log m)^{b_*/2}.
 \tag{7.1}
\]
The Fourier contraction (2.1) and \(m\asymp_H n\) prove (1.2).

Let \(T_n=n^{(h-s)/2}(\log(2n))^{b_*/2}\).
The upper theorem gives \(\mathbb E\|M\|^2\le C_HT_n^2\), while
(1.2) gives \(\mathbb E\|M\|\ge c_HT_n\).
Paley--Zygmund for \(\|M\|\) yields a positive fixed probability of
\(\|M\|\ge(c_H/2)T_n\). Thus every fixed positive \(L^p\) norm has lower
order \(T_n\); the upper follows from report 97 and monotonicity.
No high-probability uncolored lower statement is inferred from the
Fourier contraction.

## 8. Globally floating components and isolated interiors

Suppose first that \(H\) has no isolated interior roles, but allow
original components \(G_1,\ldots,G_t\) missing both boundaries.
Remove them to obtain the boundary-containing core \(H_0\).
A minimum separator never uses a vertex of a removed component:
such a vertex is irrelevant to separation and would violate
cardinality minimality. Thus the separator size and family remain
those of \(H_0\). The removed components have no attachment to any
minimum separator.

Under a fixed coloring there is an exact factorization
\[
 M_H^{\rm col}
   =M_{H_0}^{\rm col}\prod_{\nu=1}^t X_{G_\nu}^{\rm col},
 \tag{8.1}
\]
where all factors use disjoint primitive edge blocks and are independent.
For each nonisolated connected \(G_\nu\), colored orthogonality and
fixed-degree hypercontractivity give
\[
 \mathbb E|X_{G_\nu}^{\rm col}|
       \asymp_{G_\nu}m^{|V(G_\nu)|/2}.
 \tag{8.2}
\]
Indeed its second moment is exactly \(m^{|V(G_\nu)|}\) and its fourth
moment is at most a fixed multiple of its squared second moment.
Combining (8.1), (8.2), the core lower bound, and the projection
contraction proves the lower bound with polynomial exponent
\((h-s)/2\), and with a logarithmic contribution only from floating
components attached to the separator.

If there are \(i_0\) isolated interior roles, let \(H'\) be the shape
obtained by deleting them. The exact uncolored identity is
\[
 M_H=(n-|V(H')|)_{i_0}M_{H'}.
 \tag{8.3}
\]
They add \(i_0\) to the polynomial exponent of \(H'\).
Thus for every fixed simple shape, including empty boundaries, the
general lower scale is
\[
 \boxed{
 n^{(h+i_0-s)/2}(\log(2n))^{b_{\rm att,*}/2},}
 \tag{8.4}
\]
where \(b_{\rm att,*}\) is the maximum over minimum separators of the
number of components of \(H-S\) that miss the boundaries but have an
edge to \(S\). The empty shape is the scalar one.

The matching upper extension uses the colored factorization (8.1),
the core upper theorem, and the fixed-moment scalar bounds in report
90, then averages over colors. Rootless global components have no
logarithmic cost in fixed moments; they need not have bounded
normalized tails at a fixed threshold. Full statements and this
distinction are assembled in [report 96](96_graph_matrix_logarithmic_classification.md).

## 9. Review status

The Fourier projection and normalized-column gauge were independently
audited, including common boundaries, boundary isolates, zero columns,
and diagonal choices depending on the floating fields.
The simultaneous excursion proof explicitly checks the colored
all-root modification of the two-replica count.
These are internal mathematical arguments. External review, formal
certification of the full theorem, and publication priority are not
established.
