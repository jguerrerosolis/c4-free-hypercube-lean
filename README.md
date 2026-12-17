# C4-free subgraphs of the hypercube with low-complexity edge rules

A subgraph H of the hypercube Q_n is described by n functions g_i on F_2^n, where g_i(x) = 1 when the edge {x, x + e_i} is in H. This repository contains a Lean 4 proof that, if H has no 4-cycle, then at most K(C, ε) directions i can have both density at least 1/2 + ε and a rule g_i that is a function of C polynomials of degree at most 2. K does not depend on n. With a theorem of Kaufman and Lovett as a hypothesis, the same holds when every g_i has F_2-degree at most 3. The preprint is in `paper/` and on [Zenodo](https://doi.org/10.5281/zenodo.25345267).

This is a result about a restricted class of subgraphs. It does not solve [Erdős Problem #86](https://www.erdosproblems.com/86), which asks about all C4-free subgraphs of Q_n.

## Status

| Status | Results |
| --- | --- |
| Unconditional, machine-checked in Lean | `TheoremA`, `TheoremA_edges`, `theoremA_on`, `theoremA_fails_at_half`, `H₀_witness`, `cycleFree_iff_squareFree`, `sum_dirInd_eq`, and in `DegreeBridge`: `degLE_iff_poly`, `degLE_iff_anf`, `kaufmanLovett3_iff_poly` |
| Conditional on Kaufman-Lovett Theorem 2 (arXiv:0806.4535), taken as the explicit hypothesis `KaufmanLovett3` and not proved in Lean | `CorollaryB`, `cubic_erdos_86` |
| Open or not done | Erdős #86 for general graphs (`Bounty.target`), effective bounds on K(ε), rules of degree 4, a port to Lean v4.35.0-rc2 if it is needed, and independent human review |

`Bounty.target` is the formal statement of the general problem in an external repository. It is not part of this one, and nothing here proves it.

## Related work

The case of a single polynomial of degree at most 2 per direction is not new. [Pull request #293 of `derekblair/math-proofs`](https://github.com/derekblair/math-proofs/pull/293), opened on 4 December 2026, proves it with an explicit rate, and its Theorem 7 has been formalized in Lean 4 since 10 December. We read the Lean statements and the written proof of that theorem, but we did not compile that repository.

| Edge rules | PR #293 | This repository |
| --- | --- | --- |
| Function of at most r linear forms | Density at most 1/2 + C_r/n | Special case of `TheoremA_edges`, a weaker bound |
| One polynomial of degree at most 2 | Density at most 1/2 + 2(ln n)^(-1/10) | Case C = 1 of `TheoremA_edges`, no explicit rate |
| Bounded Fourier algebra norm, or membership in boundedly many affine subspaces | Covered | Not covered |
| Function of C ≥ 2 polynomials of degree at most 2 | Not found | `TheoremA`, unconditional |
| Degree at most 3 | Not found | `CorollaryB` and `cubic_erdos_86`, assuming Kaufman-Lovett |

`TheoremA` extends the single-quadratic case to arbitrary functions of C quadratics, and `cubic_erdos_86` is its consequence for degree 3 under the Kaufman-Lovett theorem. The general plan of the proof (bias gives low rank, then Ramsey's theorem) is close to that of PR #293, and `TheoremA` may be seen as a natural extension of it. No priority is claimed for the single-quadratic case or for that plan.

"Not found" refers to a search done on 17 December 2026. It did not cover MathSciNet, zbMATH or the papers that cite Baber's 2012 preprint, and it checked several citing papers only by title. It has to be repeated before the paper is posted. Section 1.3 of the paper has the details and other sources.

## Modules

The files are in `lean/Cubic86/`, listed in build order.

| File | Role |
| --- | --- |
| `Quad.lean` | Derivatives, `DegLE`, polar form, rank, and the bound 2^(-rank/2) on the bias of a quadratic |
| `FullSupport.lean` | `HighRank`, full support and equidistribution of quadratics on fibres of a linear map |
| `Core.lean` | `HomogPair`, Lemma 1, the state map T, Lemma 2, `density_le` |
| `Example.lean` | An explicit `HomogPair`: the parity rule on five coordinates |
| `Audit.lean` | Axiom reports for the first three modules |
| `Ramsey.lean` | Ramsey's theorem for pairs and triples, with explicit bounds |
| `LowRank.lean` | Normal form of a quadratic, peeling of low-rank combinations |
| `LinearPass.lean` | Removal of linear relations, by induction on (a, s) |
| `Step1.lean` | Removal of low-rank combinations, by induction on (b, t), and the choice of five homogeneous directions |
| `Statements.lean` | Definitions used in the final statements, including `KaufmanLovett3` |
| `DegreeBridge.lean` | `DegLE` agrees with polynomial degree and with algebraic normal form degree |
| `CubicTheorem.lean` | All the final theorems |

`Ramsey.lean:143` has one `#eval`, which prints five small Ramsey bounds during compilation. No theorem uses it.

## Versions

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`)

## Reproducing the check

You need [elan](https://github.com/leanprover/elan) and bash. The second command downloads the compiled Mathlib, which takes several gigabytes.

```bash
cd lean
lake exe cache get
bash check.sh
```

The script rejects `sorry`, `admit`, `native_decide` and `axiom` in the sources, compiles the 12 modules, and fails if any axiom report differs from `[propext, Classical.choice, Quot.sound]`. The last line should be:

```
PASS: 37 axiom reports, all [propext, Classical.choice, Quot.sound]
```

`lake build` also compiles the 12 modules, without those checks.

## Building the paper

```bash
cd paper
latexmk -pdf main.tex
```

Three points in `refs.bib` are still marked `% TODO: verify`: the 1983 paper of Bialostocki was not read, the Lean code behind one online comment was not located, and the search for a posted version of Blair's preprint has to be repeated before submission. `main.bbl` is ignored by Git.

## Other documents

- `docs/cubic_theorem.md` is the informal proof written before the formalization. Some steps are organized differently in Lean, and its parity rule is 1 plus the one used in Lean. Sections 3 to 7 of the paper follow the Lean proof.
- `lean/PLAN.md` relates the parts of the informal proof to the modules.

## AI assistance

AI assistants, including Claude (Anthropic), were used extensively in the exploration, the Lean code and the text. No independent human expert has reviewed the work yet.

## License

Copyright 2026 Javier Guerrero Solís.

- The code in `lean/` is licensed under the Apache License 2.0 (see `LICENSE`).
- The paper in `paper/`, the documents in `docs/` and this README are licensed under the Creative Commons Attribution 4.0 International License (see `LICENSE-CC-BY-4.0.txt`).

## Archive and citation

- Preprint: [10.5281/zenodo.25345267](https://doi.org/10.5281/zenodo.25345267)
- Code, version 1.0.0: [10.5281/zenodo.25345063](https://doi.org/10.5281/zenodo.25345063). The DOI [10.5281/zenodo.25345062](https://doi.org/10.5281/zenodo.25345062) covers all versions.

To refer to the results, please cite the preprint:

> Javier Guerrero Solís, *Biased directions in C4-free subgraphs of the hypercube with edge rules of bounded quadratic complexity*, preprint, 2026. https://doi.org/10.5281/zenodo.25345267

## Contact

Javier Guerrero Solís, independent researcher, j.guerrerosolis.research@gmail.com
