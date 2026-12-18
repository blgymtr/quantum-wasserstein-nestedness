# Nestedness of quantum p-Wasserstein cost operators

[Türkçe](README.tr.md)

A proof of **Conjecture 9** of Bunth, Pitrik, Titkos and Virosztek, *Wasserstein distances and divergences of order p by quantum channels* ([arXiv:2501.08066](https://arxiv.org/abs/2501.08066)). This is entry [C14](https://openquantumproblems.com/p/C14) of the Open Quantum Problems catalogue.

**Theorem.** For every separable Hilbert space $\mathcal H$ and all $0<p\le p'\le\infty$, $\mathbf C_p(\mathcal H)\subseteq\mathbf C_{p'}(\mathcal H)$, where $\mathbf C_p(\mathcal H)$ is the set of $p$-cost operators $\sum_{A}|A\otimes I^T-I\otimes A^T|^p$.

The original paper proves the cases $\dim\mathcal H\le3$ and $p'=\infty$. This note covers every dimension. Combined with Proposition 13 of the paper, it gives, for $\dim\mathcal H\ge3$:
- $\mathbf C_p=\mathbf C_1$ for all $p\in(0,1]$;
- the sets are strictly increasing on $[1,\infty)$.

## Prior proofs

Two earlier proofs exist. Both date from 15 Nov 2026 and neither is refereed.

1. **Earliest claim:** pull request [#30875](https://github.com/the-omega-institute/trureturing/pull/30875) in `the-omega-institute/trureturing`, merged on 15 Nov 2026 at 15:08 UTC. It is a Lean 4 proof of the inclusion for finite exponents $0<p\le q<\infty$, through a sine-integral representation of $|x-y|^p$ and a finite moment decomposition. Its cost lives in the algebraic tensor product without the transpose, and the link to the paper's operators is argued in prose. The case $p'=\infty$ follows from Proposition 15 of the paper. A write-up of this proof with generator counts followed later (H. Ma and W. Zhang, Zenodo, 3 Dec 2026, [doi:10.5281/zenodo.24768016](https://doi.org/10.5281/zenodo.24768016)).
2. A preprint posted later the same day, *Quantum transport cost cones: exponent monotonicity, sharp operator-norm approximation and the sign of the centred cost* (Anonymous, Zenodo, 15 Nov 2026, [doi:10.5281/zenodo.24261889](https://doi.org/10.5281/zenodo.24261889)). It proves Conjecture 9 in full, including the bound of at most $n(n-1)/2$ terms, using the Mendel–Naor snowflake embedding of the line and Ball's compression.

The proof below was found independently and takes a different, elementary route, but it is not the first proof. The [C14](https://openquantumproblems.com/p/C14) entry lists the three proofs in this order. Its Lean verified badge rests on the formalization in `lean/` (see below), which states the inclusion for the paper's operators on the completed tensor product.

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

## Lean formalization

The `lean/` folder holds a Lean 4 formalization of the main theorem, contributed by [@kimihiro64](https://github.com/kimihiro64) in [#1](https://github.com/blgymtr/quantum-wasserstein-nestedness/pull/1). It pins Lean and Mathlib v4.34.0.

Main checked statements, in namespace `QuantumWasserstein`:

| Declaration | Statement |
|---|---|
| `classicalNestedness` | Classical line-cone nestedness for every finite label family and all real $0<p\le q$, with an exact finite witness |
| `costClass_nested` | $\mathbf C_p(\mathcal H)\subseteq\mathbf C_q(\mathcal H)$ for real $0<p\le q$ |
| `costClass_eq_one` | $\mathbf C_p(\mathcal H)=\mathbf C_1(\mathcal H)$ for $0<p\le1$ |
| `costClass_le_infinity` | $\mathbf C_p(\mathcal H)$ lies in the operator-norm limit class, equation (28) of the paper |
| `fourLabel_exact` | The exact rational decomposition for `diag(0,1,2,3)` |

In Lean, $\mathcal H$ is any complex Hilbert space, and $\mathbf C_p$ is built from finitely many bounded self-adjoint observables with finite spectrum. In finite dimension these are all observables.

To check it:

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The build finishes with no errors and no `sorry`. Every `#print axioms` line in `Audit.lean` lists only `propext`, `Classical.choice` and `Quot.sound`. This was checked on 18 Dec 2026 at commit `5a2c21b`.

Not formalized: the numerical Carathéodory bound on the number of terms, the strict-inclusion and divergence corollaries, and the alternative three-term qutrit formula. None of them is used by the checked proofs. See the [Lean companion](lean/README.md) for the section-by-section map.

## Status

Not peer reviewed. The main theorem is machine-checked in Lean (see above). The argument was found with the help of an AI system (Claude, Anthropic) and was checked step by step and numerically. Corrections are welcome via issues.

## License

Code: MIT. Paper text: CC BY 4.0.
