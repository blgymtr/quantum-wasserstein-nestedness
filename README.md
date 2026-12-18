# Nestedness of quantum p-Wasserstein cost operators

[Türkçe](README.tr.md)

A proof of **Conjecture 9** of Bunth, Pitrik, Titkos and Virosztek, *Wasserstein distances and divergences of order p by quantum channels* ([arXiv:2501.08066](https://arxiv.org/abs/2501.08066)). This is entry [C14](https://openquantumproblems.com/p/C14) of the Open Quantum Problems catalogue.

**Theorem.** For every separable Hilbert space $\mathcal H$ and all $0<p\le p'\le\infty$, $\mathbf C_p(\mathcal H)\subseteq\mathbf C_{p'}(\mathcal H)$, where $\mathbf C_p(\mathcal H)$ is the set of $p$-cost operators $\sum_{A}|A\otimes I^T-I\otimes A^T|^p$.

The original paper proves the cases $\dim\mathcal H\le3$ and $p'=\infty$. This note covers every dimension. Combined with Proposition 13 of the paper, it gives, for $\dim\mathcal H\ge3$:
- $\mathbf C_p=\mathbf C_1$ for all $p\in(0,1]$;
- the sets are strictly increasing on $[1,\infty)$.

## Prior proof

An earlier unrefereed preprint, *Quantum transport cost cones: exponent monotonicity, sharp operator-norm approximation and the sign of the centred cost* (Anonymous, Zenodo, 15 Nov 2026, [doi:10.5281/zenodo.24261889](https://doi.org/10.5281/zenodo.24261889)), already proves Conjecture 9 in full, including the bound of at most $n(n-1)/2$ terms. It uses the Mendel–Naor snowflake embedding of the line and Ball's compression. The proof below was found independently and takes a different, elementary route, but it is not the first proof.

## Idea

1. By Lemma 7 of the paper, the question reduces to cones of powers of line semimetrics on finitely many points.
2. **$p<1$:** an interval-cut identity, $\iint|\chi_{[c,c+w)}(y)-\chi_{[c,c+w)}(x)|\,w^{p-2}\,dc\,dw=\tfrac{2}{p(1-p)}|x-y|^p$.
3. **$1<p<p'$:** ramp functions $\rho((x-c)/w)$ with the same weight reproduce $|x-y|^p$ up to an explicit constant.
4. The cone is closed. Carathéodory's theorem then turns the integral into a finite sum.

## Contents

| Path | What it is |
|---|---|
| `paper/nestedness.pdf`, `paper/nestedness.tex` | The note (4 pages) |
| `scripts/c14_ramp.py` | Ramp identity checked by quadrature |
| `scripts/c14_cut_and_exact.py` | Interval-cut identity; exact rational decomposition for `diag(0,1,2,3)` |
| `scripts/c14_lp.py` | Cone-membership LP for n = 3, 4, 5 |
| `scripts/c14_operator_check.py` | Operator-level identities on C^3 and C^4 in random bases |
| `scripts/c14_exact.py` | Symbolic check of the three-term qutrit formula |

Requirements: Python 3 with `numpy`, `scipy` and `sympy`. Example: `python scripts/c14_lp.py 4 2 3 41`.

The [Lean companion](lean/README.md) documents the checked finite statements and remaining scope.

## Status

Not peer reviewed. The argument was found with the help of an AI system (Claude, Anthropic) and was checked step by step and numerically. Corrections are welcome via issues.

## License

Code: MIT. Paper text: CC BY 4.0.
