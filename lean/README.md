# Lean formalization companion

This formalization follows [the note](../paper/nestedness.tex) at upstream
revision `33c7b0d0eb43f39d27637d36b19491c19b8ffcb7`. Run from this directory
with the pinned Lean and Mathlib:

    lake exe cache get
    lake build
    lake env lean Audit.lean

| Source | Lean declarations | Coverage |
| --- | --- | --- |
| Section 2, finite-dimensional line cone | `isClosed_lineCone` | Exact finite nonnegative combinations form a closed convex cone. The proof uses a compact normalized base and Carathéodory compactness. |
| Section 3, interval cuts | `intervalCut_identity`, `subunit_mem_lineCone`, `one_mem_lineCone` | Evaluates both integrals, realizes the measure as a finite combination of cut patterns, and covers the exponent-one threshold cuts. |
| Section 3, ramps | `rampDiff_integral`, `rampMellin`, `rampKernel_integral` | The inner clipped-ramp profile, both substitutions, integrability, and evaluation of the complete integral. |
| Section 3, classical theorem | `classicalNestedness` | Every finite label family and all finite real exponents `0 < p ≤ q`, with an exact finite witness. |
| Sections 2–3, operator theorem | `finiteSpectrum_resolution`, `opTranspose`, `quantumCost_decompose`, `costClass_nested`, `costClass_le_infinity` | Spectral projections, the completed Hilbert tensor product and transpose on the continuous dual, the operator functional calculus, finite sets of observables, and the operator-norm endpoint. |
| Section 4 | `costClass_eq_one`, `fourLabel_exact`, `fourLabel_mem_lineCone` | Subunit cost-class equality and the exact rational four-label example. |

The formal statements retain both orientations and the zero diagonal. Since the
generators are symmetric with zero diagonal for positive powers, this is
equivalent to equality on the upper triangular pairs in the note.

The numerical Carathéodory witness bound, the imported converse of spectral
reduction, the strict-inclusion and divergence corollaries, and the alternative
three-label formula are not formalized here. They are not assumed by the
checked proofs. The infinity definition follows [Bunth–Pitrik–Titkos–Virosztek,
equation (28)](https://arxiv.org/html/2501.08066v3).

Declarations are in namespace `QuantumWasserstein` except for the isolated
[Mathlib candidate](MATHLIB_PORTING.md). The Lean contribution is MIT;
the paper license is unchanged. OpenAI assistance was used to develop and
check the Lean contributions.
