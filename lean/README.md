# Subspace Clique

A Lean 4 and mathlib formalization of [A Subspace Conjecture and Polynomial Inapproximability of Parameterized k-Clique](../ref/subspace-clique-inapproximability-v3.pdf).

## Build

From the `lean/` folder, run `lake exe cache get` to fetch the mathlib build cache, then run `lake build`. The project pins Lean and mathlib to v4.35.0. Import `SubspaceClique` to use the development.

## Generalized subspace theorem

For every finite base field, every finite coordinate type, and every $d\ge 2$, there
are arbitrarily large finite extensions and site families whose subspaces have
dimension at most $d$. Every surviving set of at least $K^a$ sites recovers each
coordinate from two distinct surviving sites whenever $a\ge 1/d$.
See [`exists_subspace_system_over`](SubspaceClique/Conjecture.lean).
The [target-vector version](SubspaceClique/Conjecture.lean) allows any finite family
of prescribed vectors, including dependent vectors, in an arbitrary vector space
over the chosen extension.

The construction uses [projective sites](SubspaceClique/Projective.lean) over a
common fixed field of order $b\ge 3$. If the extension field has order $q$, the
number of sites is $K=(q^d-1)/(b-1)$ and the number of evaluation classes is
$B=1+(q-1)/(b-1)$. The proof establishes $B^d<K$, which makes the threshold
inclusive even when $a=1/d$. A quadratic extension supplies a suitable common
field over any finite base.

For the paper's integer parameters $p\ge 2$,
[`subspaceProperty_iff_two_le`](SubspaceClique/Scalar.lean) proves that the
property holds exactly when $d\ge 2$. In particular, $(d,p)=(2,2)$ suffices.

## Checked results

| Paper | Lean |
| --- | --- |
| Lemma 3.1 | [`exists_coordinateAutomorphisms_with_order`](SubspaceClique/FiniteField.lean) constructs the characteristic-two field of the specified order. It proves the exact subfield sizes and orbit periods and shows that each automorphism fixes the other coordinates' subfields. |
| Theorem 1.2 and the subspace conjecture | [`two_site_coordinate_recovery` and `subspace_conjecture`](SubspaceClique/Conjecture.lean) prove affine recovery above the field-size threshold and the conjecture. The paper’s parameter pair $(2,3)$ is still available. The conjecture uses the paper's real exponent, and `threshold_iff_pow_le` proves the equivalent integer inequality. |
| Proposition 3.2 | [`one_dimensional_sites`](SubspaceClique/Scalar.lean) proves the one-dimensional obstruction, and [`not_subspaceProperty_one`](SubspaceClique/Scalar.lean) rules out $d=1$ for every fixed $p\ge 2$. It uses finite partitions and the arithmetic–geometric mean inequality to obtain a stronger survivor bound of $(K/2)^{1-1/\lfloor m/2\rfloor}$. |
| Lemma 4.1 | [`exists_endpoint_system`](SubspaceClique/Reduction.lean) and the [endpoint projections](SubspaceClique/Endpoints.lean) prove that one pair of sites recovers both endpoints and that each projected site has dimension at most $2R$. |
| Definition 4.2 and Lemma 4.3 | [`evaluationTest_iff_basis` and `agreement`](SubspaceClique/Agreement.lean) prove that the local tests can be checked on a basis and that passing all ordered tests on at least $r$ tagged sites gives a common linear extension. |
| Theorem 5.1, graph and size guarantees | [`gap_reduction`](SubspaceClique/Reduction.lean) proves that the output is $K$-partite for $K=q^R$, with clique number $K$ in the yes case and at most $q$ in the no case. It proves the vertex bound $K(K^r)^{2R+1} n^{2R+1}$, using the [least admissible extension degree](SubspaceClique/Parameters.lean). The [graph definition](SubspaceClique/Graph.lean) encodes the self-tests and all three adjacency conditions. |
| Theorem 1.1, combinatorial gap | [`polynomial_gap_all_inputs`](SubspaceClique/Main.lean) starts from ordinary clique and proves the strict no-case bound $\omega(H)<K^\varepsilon$, including small clique parameters and empty input graphs. |

## Deterministic FPT reduction

The executable reduction uses a parameter-only finite protocol. It searches for
the first encoded table that passes a primitive-recursive verifier. The finite-field
and interpolation proofs establish that the search terminates. The online program
packs vertex IDs into words over the fixed polynomial alphabet, so the extension
used to prove the protocol exists only depends on the parameters.
[EffectiveSetup.lean](SubspaceClique/EffectiveSetup.lean)

The program reads a numbered adjacency matrix and writes every bit of a new adjacency
matrix in row-major order. Lean proves that its output is the packed graph and
bounds the time by a computable function of the input parameter times a power of
the input length. The exponent is linear in $R$ with an absolute coefficient.
The total bound includes a mathlib bounded-evaluator trace for preprocessing and
the online cost of a deterministic natural-number RAM with charges for its arithmetic
and output writes. [FPT.lean](SubspaceClique/FPT.lean)

In the Clique-closure characterization of W[1], the certified FPT reduction proves
W[1]-hardness of distinguishing $\omega(H)=K$ from $\omega(H)<K^\varepsilon$ on
$K$-partite graphs for every fixed $0<\varepsilon\le 1$. Lean also proves that an FPT
solver for the promise problem would give $\mathrm{FPT}=\mathrm{W[1]}$ on total
decision problems in this model. [FPT.lean](SubspaceClique/FPT.lean)
