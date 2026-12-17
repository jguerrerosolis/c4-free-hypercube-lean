# Lean status of the cubic theorem

Machine-checked with Lean v4.36.0 and the Mathlib commit fc4f59e577 pinned in `lake-manifest.json`: no `sorry`, no `axiom` declaration. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Erdős #86 (`Bounty.target`) remains open.** Nothing here addresses C4-free subgraphs whose rules have unbounded degree.

Build: `lake exe cache get`, then `bash check.sh`, both inside `lean/`. The bounty repository pins Lean v4.35.0-rc2 and Mathlib 065356127b1d; nothing has been compiled there.

| Module | Content | State | Needs `KaufmanLovett3` |
|---|---|---|---|
| Quad | `D`, `DegLE`, polar form, rank, `abs_bias_le` | checked | no |
| FullSupport | `full_support`, `equidistribution` | checked | no |
| Core | `HomogPair`, `lemma1`, `T_bijective`, `lemma2`, `density_le` | checked | no |
| Example | `HomogPair` is inhabited (parity rule, no quadratics) | checked | no |
| Audit | axiom audit of modules 1-3 | checked | no |
| Ramsey | finite Ramsey for pairs and triples, k colours | checked | no |
| LowRank | normal form and peeling of low-rank quadratics | checked | no |
| LinearPass | the linear pass (L) | checked | no |
| Step1 | the quadratic pass (Q), homogeneous choice, `step1` | checked | no |
| Statements | `bias`, `QuadComplexity`, `KaufmanLovett3`, `EdgeRule`, `SquareFree`; `D` and `DegLE` come from Quad | checked | defines it |
| DegreeBridge | `DegLE d` iff polynomial of total degree at most d iff ANF degree at most d, for every d; `kaufmanLovett3_iff_poly` | checked | no (restates it) |
| CubicTheorem | `TheoremA`, `TheoremA_edges`, graph bridge, `H₀_witness`, `theoremA_fails_at_half` | checked | no |
| CubicTheorem | `CorollaryB`, `cubic_erdos_86` | checked | **yes, as an explicit hypothesis** |

## What is still open

- `KaufmanLovett3` is imported from the literature and is not proved in Lean. `CorollaryB` and `cubic_erdos_86` are conditional on it.
- Erdős #86 for general graphs, and rules of degree 4 or more.
- `K` is only shown to exist; no rate is given.
- No human referee has read the argument.

## Kaufman-Lovett, verbatim (arXiv:0806.4535v2, Theorem 2)

> Let p(X) be a degree d polynomial over F^n, s.t. bias(p) >= delta > 0. Then rank_{d-1}(p) <= c(d, delta). That is, there exist degree-(d-1) polynomials q_1(X), ..., q_c(X), and a function F : F^c -> F, s.t. p(X) = F(q_1(X), ..., q_c(X)), and c = c(d, delta).

Definition 1 there: bias(f) = E_{X in F^n}[omega^{f(X)}], without absolute value. F is a prime finite field; Theorem 1 (Green-Tao) has d < |F|, Theorem 2 does not. Haramaty-Shpilka (arXiv:0908.2853, Definition 1.1) define bias with an absolute value.

`KaufmanLovett3` assumes `delta <= bias p` with the signed bias, so it is not stronger than Theorem 2. It allows degree at most 3; for degree at most 2 its conclusion is trivial (take q_1 = p).
