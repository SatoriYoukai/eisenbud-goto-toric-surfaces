# The Eisenbud–Goto inequality for simplicial toric surfaces and partial bounds in arbitrary dimension

Siyuan Li

[Read the paper](main.pdf) · [LaTeX source](main.tex)

For a projective toric surface defined by a lattice configuration with triangular convex hull, the paper proves $\operatorname{reg} R_A\le e-c$ over any field. Here $e$ is the normalized area in the difference lattice and $c$ is the codimension. The configuration may omit lattice points, and the singular locus is unrestricted. The general toric Eisenbud–Goto question remains open.

## Guide to the paper

| Section | Result |
| --- | --- |
| 2 | For a simplex, the zeroth and first Koszul homology on the vertex variables satisfy the required degree bounds in every dimension. |
| 3 | For a triangle, exchanging congruent subwords in three factorizations bounds the second homology and proves the regularity inequality. |
| 4 | For an arbitrary convex hull, the reduction number with respect to the vertex monomials is at most $e-c$. |
| 5 | If $c>0$, all total shifts for the toric ring and every monomial initial quotient are at most $2c^2e$. At most $2e$ points participate in affine relations, with equality possible. |
| 6 | A family of monomial curves disproves [Nitsche’s Conjecture 2.10](https://doi.org/10.1016/j.jalgebra.2013.08.026). The counterexamples concern overlap of factorizations. The bound for adjacent pairs and the regularity theorem for curves still hold. |

## Scope of the Lean checks

[T3.lean](lean/T3.lean) treats prefix exchanges and integer layers in Section 3. The hypotheses encode a missing interior representative, inequalities for two factorizations, and bounds on subwords. In the application the additive map takes values in the ambient group $\mathbb R^3/\mathbb Z^3$. The finite group $\mathbb ZH/\mathbb Z^3$ in the paper sits inside it, and the finite set `pool` represents the available classes $G_*$.

- `T3.swap_forces` constructs both exchanged words. Theorems `T3.middle_layer` and `T3.mixed_pure` use the resulting inequalities to rule out collisions.
- `T3.first_crossing` and `T3.count_layers` count distinct new classes from crossings of integer levels. Theorems `T3.middle_count` and `T3.mixed_count` apply this count to the two mixed-word arguments, assuming the stated prefix and competitor data.

[D1Box.lean](lean/D1Box.lean) treats the determinant estimate in Section 5. The statements `D1Box.commonBox` and `D1Box.cubicBox` give a real coordinate bound for a finite family and for combinations with bounded coefficients. The proof that the circuit family meets the hypotheses is in the paper.

These checks cover parts of the arguments. The translation from toric configurations, the full combinatorial case analysis, the homological conclusions and the counterexamples are proved in the paper. The complete surface theorem has no Lean formalization here.

## Reproduction

The files use Lean 4.33.1 with [Mathlib pinned](lean/lakefile.toml) to `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following commands from the directory containing this README with elan and a network connection for the dependencies.

```sh
sha256sum -c SHA256SUMS
cd lean
lake exe cache get
lake env lean D1Box.lean
lake env lean T3.lean
```

The last two commands print the axiom dependencies of the checked theorems. Only `propext`, `Classical.choice` and `Quot.sound` are expected. The module checks used Lean directly with a preconfigured Mathlib installation. The Lake files provide the matching dependency versions for reproduction.

The LaTeX source includes the bibliography and has no external figures. The included PDF was built with Tectonic. The source also compiled in two passes with pdfLaTeX. From the directory containing this README, run `tectonic main.tex` to typeset it. A fresh build may change the PDF creation time and checksum.

Siyuan Li set the research goals and acceptance criteria. OpenAI’s Codex, using GPT models, developed the arguments, drafted the text, implemented the formalization and carried out internal checks. No independent human peer review is claimed.
