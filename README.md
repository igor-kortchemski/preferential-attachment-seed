# Scaling limits and influence of the seed graph in preferential attachment trees

[![CI](https://github.com/igor-kortchemski/preferential-attachment-seed/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/preferential-attachment-seed/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Lean 4 formalization of *Scaling limits and influence of the seed graph in preferential attachment
trees* by Nicolas Curien, Thomas Duquesne, Igor Kortchemski and Ioan Manolescu
([arXiv:1406.1758v1](https://arxiv.org/abs/1406.1758v1)), published in *J. Éc. polytech. Math.* 2
(2015), 1–34, [doi:10.5802/jep.15](https://doi.org/10.5802/jep.15). **All 18 numbered results of the
paper (2 theorems, 8 propositions, 6 lemmas, 2 corollaries) are proved. No result of the cited
literature is assumed. The proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements of Section 2](PreferentialAttachmentSeed/Statements.lean) ·
[statements of Sections 3 and 4](PreferentialAttachmentSeed/LooptreeStatements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

Start from a finite tree $S$, the seed, and add vertices one by one, each joined to an existing
vertex chosen with probability proportional to its degree: $T_n^{(S)}$ is the tree with $n$
vertices. The paper shows that the seed keeps an influence as $n\to\infty$, and finds the scaling
limit of the looptrees of these trees, in which each vertex becomes a cycle of length its degree.
Write $d(S_1,S_2)=\lim_n d_{\mathrm{TV}}(T_n^{(S_1)},T_n^{(S_2)})$, and let $\mathcal L$ be the
Brownian looptree, a quotient of the Brownian tree.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](PreferentialAttachmentSeed/Statements.lean#L38) | $d$ is a metric on trees with at least three vertices, up to isomorphism |
| Theorem 2 | [`theorem2`](PreferentialAttachmentSeed/LooptreeStatements.lean#L38) | for the planted plane tree, $n^{-1/2}\,\mathrm{Loop}(T_n^{\multimap})$ converges almost surely, for the Gromov–Hausdorff topology, to a space with the law of $2\sqrt2\,\mathcal L$ |
| Corollary 3 | [`corollary3`](PreferentialAttachmentSeed/LooptreeStatements.lean#L48) | for a plane seed $S$, $n^{-1/2}\,\mathrm{Loop}(T_n^{(S)})$ converges almost surely to $2\sqrt2\,\mathcal L^{(S)}$: Brownian looptrees cut at their root, one for each corner of $S$, with Dirichlet masses, glued along the edges of $S$ |
| Proposition 4 | [`proposition4`](PreferentialAttachmentSeed/LooptreeStatements.lean#L58) | almost surely, $\dim_H\mathcal L=2$ |
| Proposition 5 | [`proposition5`](PreferentialAttachmentSeed/Statements.lean#L57) | for every decorated tree $\tau$, a combination of the numbers $D_\sigma(T_n^{(S)})$ of decorated embeddings, $\sigma\preceq\tau$, with coefficients that do not depend on $S$, is a martingale bounded in $L^2$ |
| Proposition 10 | [`proposition10`](PreferentialAttachmentSeed/LooptreeStatements.lean#L68) | the looptrees of the planted trees have the law, as a sequence, of the trees of Rémy’s algorithm glued along their labelled leaves |
| Proposition 14 | [`proposition14`](PreferentialAttachmentSeed/LooptreeStatements.lean#L118) | $T_n^{(S)}$ is obtained by gluing independent planted trees in the corners of $S$, with sizes given by a Pólya urn |
| Proposition 16 | [`proposition16`](PreferentialAttachmentSeed/LooptreeStatements.lean#L141) | the nested subtrees around a uniform point $Y$ of the Brownian tree are rescaled Brownian trees, and the logarithms of their masses form a random walk with exponential steps of mean $2$ |
| Proposition 17 | [`proposition17`](PreferentialAttachmentSeed/LooptreeStatements.lean#L158) | for $i\ge2$, in the looptree, a point outside the $i$-th subtree is at distance at least $\mathcal X_i$ from $Y$, where $\mathcal X_i$ is the length of the shorter side of the $i$-th loop to cross |
| Proposition 18 | [`proposition18`](PreferentialAttachmentSeed/LooptreeStatements.lean#L167) | for a layered Markov chain, the limit of the total variation distances is the distance between the harmonic measures on the Poisson boundary |

Results are numbered as in arXiv v1. In the published version, results 1 to 11 keep their numbers and
results 12 to 18 become 13 to 19. The results not in the table are Lemmas 6, 8, 9, 11, 13 and 15,
Corollary 7 and Proposition 12.

Some statements are made precise or stronger than in print. Theorem 1 also asserts that the limit
defining $d$ exists. Proposition 5 and Lemma 6 hold for the filtration of the trees up to
isomorphism and for that of the labelled trees. Proposition 10 is proved for multigraphs and for
simple graphs. Looptrees in Theorem 2 and Corollary 3 are simple graphs: loops and multiple edges do
not change the graph distance. Corollary 3 and Proposition 14 assume that the seed has at least two
vertices, and Proposition 14 is proved for each fixed $n$, as printed, and for the whole process,
which Corollary 3 uses. In Proposition 18, a Poisson boundary is given by harmonic measures such that
every bounded harmonic function is the integral of a function with the same bound. No numbered statement had to be
weakened, but several printed proofs need repairs: see the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). The unnumbered remarks
are not formalized.

## Where to start

- [Challenge.lean](Challenge.lean): Theorem 1 with every definition it uses, importing only Mathlib,
  in about 120 lines. Its `sorry` is a deliberate hole: the proved theorem is
  exported by [Solution.lean](Solution.lean), and the two are compared.
- [Statements.lean](PreferentialAttachmentSeed/Statements.lean): Theorem 1 and the results on the
  number of embeddings of decorated trees (Section 2).
- [LooptreeStatements.lean](PreferentialAttachmentSeed/LooptreeStatements.lean): looptrees, their
  scaling limits, the dimension and the Poisson boundary (Sections 3 and 4).
- [Model.lean](PreferentialAttachmentSeed/Model.lean), [Defs.lean](PreferentialAttachmentSeed/Defs.lean)
  and [LooptreeDefs.lean](PreferentialAttachmentSeed/LooptreeDefs.lean): the definitions.
- [Proofs/](PreferentialAttachmentSeed/Proofs): the proofs.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.0, a Lake
  dependency): plane trees, looptrees, real trees, the Brownian excursion, Rémy's algorithm.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.1.0` (commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`); all dependencies
are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/preferential-attachment-seed.git
cd preferential-attachment-seed
lake exe cache get
lake build --wfail PreferentialAttachmentSeed Solution
```

Do not run `lake update`. To print the axioms of the main results:

```bash
{ echo 'import PreferentialAttachmentSeed'
  printf '#print axioms PreferentialAttachmentSeed.%s\n' theorem1 theorem2 corollary3 \
    proposition4 proposition5; } > ../axioms.lean
lake env lean ../axioms.lean
```

Each should list only `propext`, `Classical.choice` and `Quot.sound`. To compare the Challenge with
the Solution, run `python3 -I scripts/local_compare.py ../compare-out` from the clone, with a new or
empty output folder outside it. The script checks that the declaration of
[comparator.json](comparator.json) matches and uses only the permitted axioms, and replays the
Solution in `leanchecker` and NanoDa. It runs without the Linux sandbox of `lake comparator` and is
not an official Palomar report. The [CI workflow](.github/workflows/lean_action_ci.yml) runs the
build above, elaborates the Challenge and checks the axioms of the 18 results.

On 17 December 2026, on commit `8edd9b8`, the
[CI](https://github.com/igor-kortchemski/preferential-attachment-seed/actions/runs/49991358307) and
the submitter's [Palomar full mechanical
preflight](https://github.com/igor-kortchemski/preferential-attachment-seed/actions/runs/49991365407)
(profile `palomar-standard-v1`, request `yrllznit8b1b`) passed. The preflight compares Theorem 1
with the Challenge, checks its axioms and replays its proof in Lean's kernel, NanoDa and con-ron.
Later commits change documentation only. Before publication, a clean local build with warnings
treated as errors and a local run of the Comparator tools (`leanchecker` and NanoDa replay) had
passed on the same Lean files. The preflight is distinct from Palomar's own verification of a
submitted commit.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code coordinated, and workers from several model families (Claude,
GPT, Kimi) wrote and audited the proofs. Before proof work, the statements were audited and then
provisionally approved by two AI reviewers (GPT and Gemini families), and fixed; the author ratified
them on 17 December 2026, after the proofs. Every result was audited again by an independent agent
after its proof. The Lean kernel checks the proofs; no human line-by-line review of the proofs is
claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper, which
is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the paper; to
cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used. Report problems
or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/preferential-attachment-seed/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
