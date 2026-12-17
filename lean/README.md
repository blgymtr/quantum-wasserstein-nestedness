# Lean formalization companion

This starter formalization follows [the note](../paper/nestedness.tex) at
upstream revision 33c7b0d0eb43f39d27637d36b19491c19b8ffcb7.
Run from this directory with the pinned Lean toolchain:

    lake exe cache get
    lake build

| Source | Declaration | Coverage |
| --- | --- | --- |
| Section 2, finite spectral reduction | InLineCone.exists_unweighted, finiteSpectralReduction | Absorbs finite cone weights into line labels and lifts the equality through a family of spectral coefficients. The spectral projectors are inputs. |
| Section 3, interval-cut lemma | intervalCut_center_length, intervalCut_center_integral, intervalCut_identity | Both integrations over the centers and positive widths. |
| Section 3, ramp lemma | rampMellin, rampConstant_pos | Evaluation and positivity of I(p,q), starting from the specified piecewise profile. The inner ramp-profile identity is not yet checked. |
| Section 3, classical theorem | subunit_mem_lineCone, one_mem_lineCone, nonunit_mem_lineCone | Full finite classical range 0 < p ≤ 1, for every q > 0. For p < 1 intervals are grouped into finitely many binary cut patterns instead of invoking closure of the cone. |
| Section 3, full finite classical statement | ClassicalNestedness | A proposition definition, not a proof in the remaining range 1 < p < q. |
| Section 4, four-label example | fourLabel_exact, fourLabel_mem_lineCone | Checks the exact rational coefficients on all ordered pairs, including the six distinct pairs in the paper. |

Declarations are in namespace QuantumWasserstein. The representation keeps
both orientations and the zero diagonal. Since the generators are symmetric
with zero diagonal for positive powers, equality on the upper triangular
pairs is equivalent to equality of the full kernels.

Still outside this PR: closedness and the Carathéodory bound for the full
line cone, use of the ramp identity to settle 1 < p < q, Hilbert-space
operator functional calculus and the infinity endpoint, and the strictness
and divergence corollaries. No placeholder axioms or unfinished proof
terms are used for those statements.

The finite witness is attributed to the upstream paper. The Lean source is
contributed under MIT; the paper license is unchanged. OpenAI assistance
was used to develop and check the Lean contributions.
