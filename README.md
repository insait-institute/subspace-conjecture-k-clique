# Subspace Conjecture & Polynomial Inapproximability of Parameterized k-Clique

LaTeX manuscript and Lean 4 formalization for the paper **"A Subspace Conjecture and Polynomial Inapproximability of Parameterized k-Clique."**

## Overview

We resolve a finite-geometric subspace conjecture via Frobenius-twisted polynomial subspaces over characteristic-two extension fields and apply it within a network-coding framework to prove polynomial-factor fixed-parameter inapproximability for parameterized $k$-Clique under $\mathrm{FPT} \neq \mathrm{W}[1]$:

- **Subspace Theorem:** For every $m \ge 1$ and $R \ge 2$, constructs a finite field $\mathbb{F}_q$ ($\mathrm{char}(\mathbb{F}_q) = 2$) and $q^R$ subspaces of $\mathbb{F}_q^m$ of dimension at most $R$ such that any $q+1$ subspaces recover every standard basis vector $e_i$ inside some pairwise sum $U_x + U_y$ (settling the conjecture for $d = 2, p = 3$, and proving impossibility for $d = 1$).
- **Hardness of Approximation:** For every fixed $0 < \varepsilon < 1$, distinguishing graphs of clique number $K$ from those of clique number less than $K^\varepsilon$ is $\mathrm{W}[1]$-hard under deterministic $\mathrm{FPT}$ reductions.
- **Formal Verification:** Machine-checked Lean 4 proofs verifying the core algebraic and combinatorial results.

## Repository Structure

- `paper/` (or `main.tex`) — LaTeX source for the manuscript.
- `lean/` — Lean 4 formalization and verification scripts.

## Building

### LaTeX Manuscript
Compile twice with `pdflatex` or run `latexmk`:
```bash
latexmk -pdf subspace-k-clique-v3.tex
