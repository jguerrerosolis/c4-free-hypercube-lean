# Biased directions in C4-free subgraphs of Q_n with low-complexity edge rules

Status: machine-checked in Lean v4.36.0 (`lean/Cubic86`, Mathlib commit fc4f59e577), with no `sorry` and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Unconditional: `TheoremA`, `TheoremA_edges`, `theoremA_on`, `theoremA_fails_at_half`, `H₀_witness`, and the equivalence of `DegLE` with polynomial degree (`DegreeBridge.lean`). Conditional: `CorollaryB` and `cubic_erdos_86` take `KaufmanLovett3`, which is (S) for F_2 and d = 3, as an explicit hypothesis; it is not proved in Lean. Still open: Erdős #86 for general graphs (`Bounty.target`), a port to the Lean v4.35.0-rc2 and Mathlib versions pinned by the bounty, and review by a human referee.

Prior work: the case C = 1 of Theorem A (one polynomial of degree at most 2 per direction) is not new. It is in pull request #293 of `derekblair/math-proofs` (https://github.com/derekblair/math-proofs/pull/293), opened on 4 December 2026, with an explicit rate. See "Relation to earlier work" at the end.

## Notation

H is a subgraph of Q_n with vertex set F_2^n. For a direction i, g_i(x) = 1 if the edge {x, x+e_i} is in H, so g_i(x+e_i) = g_i(x). Put mu_i = E g_i. For a polynomial f, D_h f(x) = f(x+h) + f(x).

H contains a C4 exactly when there are i != j and z with

    g_i(z) = g_j(z) = g_i(z+e_j) = g_j(z+e_i) = 1.      (*)

**Definition.** g_i has quadratic complexity at most C if g_i = G(f_1,...,f_C) for some G: F_2^C -> {0,1} and polynomials f_k of degree at most 2.

## Statements

**Theorem A.** For all C and eps > 0 there is K = K(C, eps), independent of n, such that in every C4-free H in Q_n at most K directions i satisfy both: g_i has quadratic complexity at most C, and mu_i >= 1/2 + eps.

**Corollary B (cubic rules).** If every g_i has F_2-degree at most 3, then at most K'(eps) directions have mu_i >= 1/2 + eps. Hence the density is at most 1/2 + eps + K'(eps)/(2n), and the maximum density for cubic rules tends to 1/2 (H_0, with g_i(x) = 1 + sum_{k != i} x_k, has degree 1 and gives the lower bound).

(S) *Bias implies low rank* (Kaufman-Lovett, arXiv:0806.4535, Theorem 2, stated for every prime finite field, with no restriction d < |F|): if p has degree d and bias(p) = E (-1)^p >= delta > 0, then p = F(q_1, ..., q_c) exactly, at every point, with deg q_k <= d-1 and c <= c(d, delta) independent of n.

If mu_i >= 1/2 + eps then E (-1)^{g_i} = 1 - 2 mu_i <= -2 eps, so the polynomial g_i + 1 has bias at least 2 eps. Apply (S) with d = 3 to g_i + 1 (for degree below 3 the claim is trivial) and add 1 to F: the rule g_i has quadratic complexity at most C(eps) = c(3, 2 eps). Corollary B follows from Theorem A with K'(eps) = K(C(eps), eps). (Haramaty-Shpilka, arXiv:0908.2853, Theorem 1, gives the explicit form sum l_k q_k + g(l'_1, ..., l'_c) with polylogarithmic bounds in 1/delta.)

## Proof of Theorem A

Suppose a set M of directions, as large as we please, satisfies both conditions. We repeatedly pass to a large subset of M, using only pigeonhole and Ramsey's theorem for pairs and triples with a number of colours bounded in terms of C and eps. The final M only needs at least 5 elements. M is ordered by the usual order on indices.

The rank of a quadratic q is the rank of its alternating bilinear form D_h D_k q. A quadratic of rank r is a function of at most r+1 polynomials of degree at most 1. If q has rank r, then |E (-1)^q| <= 2^{-r/2}, and restricting q to an affine subspace of codimension L gives rank at least r - 2L.

### Step 1. A common form

By pigeonhole all i in M use the same G. We claim that, after passing to a large subset, for all i in M

    g_i = Gam(W, Q, l_i, p_i),      W in F_2^s, Q in F_2^t shared;  l_i in F_2^a, p_i in F_2^b private to i,

where W, l_i are vectors of polynomials of degree <= 1, Q, p_i are vectors of quadratics, Gam does not depend on i, and:

1. for i < j in M the polynomials 1, W, l_i, l_j are linearly independent;
2. for i in M, D_{e_i} Q = E0 + E1 W + E2 l_i with E0, E1, E2 independent of i;
3. for i < j in M every nonzero F_2-combination of the entries of Q, p_i, p_j has rank at least R, where R(s, t, a, b, eps) = 2(s + 2a + 2b) + 2(t + 2b) + 2 ceil(log2(1/eps)) + 2.

*Procedure.* Start with s = t = 0.

(L) Append the t polynomials D_{e_i} Q (degree <= 1) to l_i. Then remove linear dependencies. A combination of W that is constant removes a shared form. If phi.l_i + psi.W is constant for many i (phi != 0; pigeonhole phi, psi and the constant), remove one private coordinate. Otherwise colour pairs; if for all i < j, phi.l_i + phi'.l_j + psi.W = const with phi, phi' != 0, let i0 = min M, add phi.l_{i0} to W, remove i0 from M, and remove one private coordinate. The pair (a, s) decreases lexicographically and s + a never increases after the append, so (L) stops with s + a bounded, and 1 and 2 hold.

(Q) Compute R for the current parameters. If a nonzero combination psi.Q has rank < R, replace one entry of Q by at most R new shared linear forms: t drops by 1. If phi.p_i + psi.Q has rank < R for many i with fixed phi != 0, psi and fixed expression of the low-rank quadratic in its linear forms (normal form; finitely many), replace one entry of p_i by at most R private linear forms: b drops by 1. Otherwise colour pairs; if for all i < j, phi.p_i + phi'.p_j + psi.Q has rank < R with phi, phi' != 0 (the normal form again being part of the colour), let i0 = min M, add phi.p_{i0} to Q, remove i0 from M, and replace one entry of p_j by at most R private linear forms: b drops by 1 and t rises by 1. If anything changed, return to (L).

(b, t) decreases lexicographically, and t rises only when b drops, so the procedure stops after a bounded number of rounds with bounded s, t, a, b. It stops only after a pass of (Q) that changes nothing, so 1, 2 and 3 then hold together, with R computed from the final parameters.

### Step 2. Homogeneous derivatives

For a quadratic q let B_q(h, k) = D_h D_k q be its bilinear form. Passing to a subset again (pigeonhole for single indices, Ramsey for pairs and for triples) we may assume, for distinct indices in M:

- D_{e_j} W = delta, independent of j;
- D_{e_j} l_i = eta^+ if j > i and eta^- if j < i;
- B_Q(e_x, e_y) is the same vector for all x < y in M;
- B_{p_i}(e_x, e_y) depends only on the order type of (i, x, y).

Fix a < i < b < j < d in M. Only these five indices are used from here on.

**The fibre Z.** Let Z be the space of u in F_2^a such that

- E2 u = 0;
- some h in F_2^n has W'h = 0, l_j'h = 0, B_{p_j}(e_i, h) = 0 and l_i'h = u;
- some h in F_2^n has W'h = 0, l_i'h = 0, B_{p_i}(e_j, h) = 0 and l_j'h = u,

where ' is the linear part. So l_i can move by u without changing W, l_j or D_{e_i} p_j, and l_j can move by u without changing W, l_i or D_{e_j} p_i.

**Lemma 1 (symmetry).** eta^+ + eta^- is in Z.

*Proof.* Evaluate D_{e_i} Q = E0 + E1 W + E2 l_i at e_a and e_b. The left sides differ by B_Q(e_i, e_a) + B_Q(e_i, e_b) = 0 and W takes the same value, so E2 (eta^+ + eta^-) = 0. For the second condition take h = e_a + e_b: W'h = 2 delta = 0, l_i'h = eta^- + eta^+, l_j'h = 2 eta^- = 0, and B_{p_j}(e_i, h) = 0 since (j; a, i) and (j; i, b) have the same order type. For the third take h = e_b + e_d: W'h = 0, l_i'h = 2 eta^+ = 0, l_j'h = eta^- + eta^+, and B_{p_i}(e_j, h) = 0 since b, j, d are all greater than i. QED

### Step 3. The state map

A state is x = (W, Q, l) in F_2^s x F_2^t x F_2^a. Define

    T(W, Q, l) = (W + delta, Q + E0 + E1 W + E2 l, l + eta^+).

T is a bijection (recover W and l, then Q), and T(W, Q, l + u) = T(W, Q, l) + (0, 0, u) for u in Z, so T acts on states modulo Z. Let

    A(x) = number of (u, p) in Z x F_2^b with Gam(W, Q, l + u, p) = 1.

**Lemma 2.** A(x) + A(Tx) <= |Z| 2^b for every state x.

*Proof.* Fix x = (W, Q, l). By property 1 choose z0 with W(z0) = W and l_i(z0) = l_j(z0) = l. For u in Z let h_u and h'_u be the vectors in the second and third conditions. Put m(u) = D_{e_j} p_i(z0 + h_u) and m'(u) = D_{e_i} p_j(z0 + h'_u).

Claim: for all u, u' in Z and p, p' in F_2^b there is z with W(z) = W, Q(z) = Q, l_i(z) = l + u, l_j(z) = l + u', p_i(z) = p, p_j(z) = p', D_{e_j} p_i(z) = m(u), D_{e_i} p_j(z) = m'(u'). The point z1 = z0 + h_u + h'_{u'} satisfies all the degree-1 conditions, because h'_{u'} does not change D_{e_j} p_i and h_u does not change D_{e_i} p_j. So the system of s + 2a + 2b linear conditions is consistent, whatever dependencies its left sides have. On its solution set, which has codimension at most s + 2a + 2b, the quadratics Q, p_i, p_j take every value, by property 3 (see "The constant R").

At such z the four values in (*) are

    g_i(z) = Gam(x; l + u, p),        g_i(z + e_j) = Gam(Tx; l + eta^+ + u, p + m(u)),
    g_j(z) = Gam(x; l + u', p'),      g_j(z + e_i) = Gam(Tx; l + eta^+ + (u' + eta^+ + eta^-), p' + m'(u')),

since D_{e_j} Q(z) = E0 + E1 W + E2 (l + u') and D_{e_i} Q(z) = E0 + E1 W + E2 (l + u) both equal E0 + E1 W + E2 l.

The maps sigma(u, p) = (u, p + m(u)) and sigma'(u, p) = (u + eta^+ + eta^-, p + m'(u)) are bijections of Z x F_2^b, the second by Lemma 1. The data (u, p) and (u', p') are arbitrary and independent and H has no C4, so one of the following holds: no (u, p) has g_i(z) = g_i(z + e_j) = 1, or no (u', p') has g_j(z) = g_j(z + e_i) = 1. In either case two sets of sizes A(x) and A(Tx) become disjoint subsets of Z x F_2^b after applying the inverse of sigma or sigma'. QED

Sum Lemma 2 over all states. T is a bijection, and sum_x A(x) = |Z| #{Gam = 1}, so the average of Gam over F_2^{s+t+a+b} is at most 1/2. By 1, (W, l_i) is exactly uniform. Conditioned on it, each value of (Q, p_i) has probability within beta of 2^{-(t+b)}, where beta <= 2^{-(t+2b)} eps / 2 by the choice of R. Summing over 2^{t+b} values, |mu_i - E Gam| <= eps/2, so mu_i <= 1/2 + eps/2, contradicting mu_i >= 1/2 + eps. QED

## The constant R

Let L = s + 2a + 2b be the number of linear conditions in Lemma 2, and q = t + 2b the number of quadratics. Rank is always measured on F_2^n.

- Bias on a fibre. Let X be a nonempty set {x : Lambda x = y} with Lambda given by L linear forms. Expanding the indicator of X in characters gives |sum_{x in X} (-1)^{f(x)}| <= max over linear l of |sum_{x in F_2^n} (-1)^{f(x) + l(x)}| <= 2^n 2^{-R/2}, because adding l does not change the rank. Also |X| >= 2^{n-L}. No independence of the forms is used; dependent forms only make X larger.
- Full support needs (2^q - 1) 2^{L - R/2} < 1, so R >= 2L + 2q is enough.
- The final density bound needs 2^{s+a+t+b} 2^{-R/2} <= eps, so R >= 2(s+a+t+b) + 2 ceil(log2(1/eps)) is enough.

R = 2L + 2q + 2 ceil(log2(1/eps)) + 2 satisfies both. Nothing has to be added for (i) fixing x_i and x_j: the proof never fixes them, and if x_i is one of the entries of l_i it is already counted in a; (ii) D_{e_i} Q and D_{e_j} Q: by property 2 they are functions of W, l_i, l_j, so they add no condition; (iii) dependencies such as m_ji = 1 + m_ij: covered by the first item, with consistency supplied by the explicit point z1.

## Order of the quantifiers

eps and C are given. The procedure fixes bounds on (s, t, a, b), with R computed from the current parameters at each pass; these bounds depend only on C and eps. The number of colours in every pigeonhole and Ramsey step is then bounded in terms of C and eps, and K(C, eps) is chosen last. n never enters, and K is never used to choose R.

## No restriction to subcubes

The proof never fixes coordinates. All polynomials stay on F_2^n and z is uniform on F_2^n. Ramsey acts only on the index set M. A cross-term such as sum_{a in M} (sum_{b not in M} B_ab z_b) x_a appears in D_{e_a} p_i as the linear form sum_{b not in M} B_ab z_b, which is part of D_{e_a} p_i. Whether it depends on W, l_i, l_a or not only affects the size of Z, and Lemma 2 covers every case.

## Example: all 8 order patterns at once

For i let L_i, R_i be the sums of x_k over k < i and k > i, and let e_2 be the second elementary symmetric polynomial. The patterns (alpha, beta, gamma) are realised by P_i = alpha e_2(R_i) + beta L_i R_i + gamma e_2(L_i). Put

    W = sum x_k,  Q = e_2(x),  l_i = (L_i, x_i),  p_i = e_2(L_i).

Then R_i = W + L_i + x_i and e_2(R_i) = Q + p_i + L_i R_i + x_i (L_i + R_i), so every P_i, and every function of several of them, is a function of (W, Q, l_i, p_i). For i < j:

    D_j W = 1,  D_j Q = W + x_j,  D_j L_i = 0,  D_j p_i = 0,
    D_i W = 1,  D_i Q = W + x_i,  D_i L_j = 1,  D_i p_j = L_j + x_i.

Here Z = {(u, 0)}: the coordinate L_i is free and x_i is not. So a state modulo Z is (W, Q, kappa) with kappa the common value of x_i and x_j, and T(W, Q, kappa) = (W + 1, Q + W + kappa, kappa). The private maps differ: sigma(L, p) = (L, p), sigma'(L, p) = (L + 1, p + L + kappa). Lemma 2 does not need sigma = sigma'; it needs only that both land over the same state modulo Z.

## What is not proved

- K(C, eps) comes from Ramsey's theorem and is astronomically large. No rate is claimed.
- For rules of degree d >= 4, a biased g_i is a function of boundedly many polynomials of degree <= d-1, which may be cubic. The derivatives D_{e_j} p_i then need not be linear, and the definition of Z does not carry over as written.
- Nothing here applies to arbitrary C4-free H, whose rules can have degree n-1.

## Relation to earlier work

Theorem 7 of PR #293 of `derekblair/math-proofs` (opened on 4 December 2026, Lean 4 formalization added on 10 December) bounds the density by 1/2 + C_r/n when every rule is a function of at most r linear forms, and by 1/2 + 2(ln n)^(-1/10) when every rule is one polynomial of degree at most 2. Theorem A gives no explicit rate. The same pull request also covers rules of bounded Fourier algebra norm and rules that depend on membership in boundedly many affine subspaces, which Theorem A does not. We read its Lean statements and the written proof of Theorem 7, and did not compile it.

We did not find there, or elsewhere in our search, the case of an arbitrary function of C >= 2 quadratics (Theorem A) or rules of degree 3 (Corollary B, which assumes (S)). The plan "bias gives low rank, then Ramsey" is common to both works, and Theorem A may be seen as a natural extension of the single-quadratic case.

The classes of rules do differ. If q_1 and q_2 are quadratics of high rank in disjoint sets of variables, then q_1 OR q_2 = q_1 + q_2 + q_1 q_2 has quadratic complexity at most 2, degree 4 and density close to 3/4. It is not a single quadratic, and as the ranks grow it leaves every class of bounded algebra norm or of membership in boundedly many affine subspaces (proof in Remark 1.1 of the paper). This compares the rules that are allowed as hypotheses. It does not produce a dense C4-free graph: by Theorem A, only boundedly many directions of a C4-free H can have such rules.

The search was done on 17 December 2026. It did not cover MathSciNet, zbMATH or the papers that cite Baber's 2012 preprint, several citing papers were checked only by title, and it has to be repeated before the paper is posted.
