# Formalization report

Lean 4 formalization of *Scaling limits and influence of the seed graph in preferential attachment
trees* by Nicolas Curien, Thomas Duquesne, Igor Kortchemski and Ioan Manolescu.

## Scope

- **Paper and version.** arXiv:1406.1758v1, the only arXiv version (e-print SHA-256
  `0563b52395b1cf35b0c73ebeff3ad4c97d8504869efb7502638ccab4199f949b`, PDF SHA-256
  `c5b3d104c0fbeef5a5f0509b9f7d1daa2030941151a7b3d315069f6c7fc5f691`). Published in J. Éc. polytech.
  Math. 2 (2015), 1–34, DOI 10.5802/jep.15. Results are cited by their arXiv numbers. In the
  published version, results 1 to 11 have the same numbers and results 12 to 18 are 13 to 19.
- **Declared scope.** The 18 numbered results: Theorems 1, 2; Corollaries 3, 7; Propositions 4, 5, 10,
  12, 14, 16, 17, 18; Lemmas 6, 8, 9, 11, 13, 15. All are proved. The unnumbered remarks are outside
  the scope, among them the line-breaking construction and the comparison with Ford's trees.
- **Self-contained.** No result of the cited literature is taken as a hypothesis. In particular the
  almost sure scaling limit of Rémy's trees (cited by the paper from Curien and Haas), Aldous'
  decomposition of the Brownian tree in three parts, and the limit of Pólya urns are proved, here or
  in the library.
- **Library.** [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) v1.1.0
  (Lake package `bgw`, namespace `BGW`), called "the library" below.

## Result correspondence

Declarations are in the namespace `PreferentialAttachmentSeed`. Section 2 results are stated in
`PreferentialAttachmentSeed/Statements.lean`, the others in
`PreferentialAttachmentSeed/LooptreeStatements.lean`. The proof of `name` is `name_proof`, in the
module of `PreferentialAttachmentSeed/Proofs/` given below (for Theorem 1, `theorem1_of`).

| Paper | Declaration | Proof module | Differences in the statement |
| --- | --- | --- | --- |
| Theorem 1 | `theorem1` | `SeedMetric` | also asserts that the limit exists, for trees with at least two vertices (S1) |
| Theorem 2 | `theorem2` | `ScalingLimit` | simple graphs (S2) |
| Corollary 3 | `corollary3` | `Seed/ScalingLimit` | at least two vertices; simple graphs; limit described as a gluing (S2, S3) |
| Proposition 4 | `proposition4` | `Dimension` | none |
| Proposition 5 | `proposition5` | `Martingales` | two filtrations (S4) |
| Lemma 6 | `lemma6` | `Recurrence` | two filtrations (S4) |
| Corollary 7 | `corollary7` | `Moments` | none |
| Lemma 8 | `lemma8` | `Moments` | none |
| Lemma 9 | `lemma9` | `Moments` | none, with the corrected definition of the observable of a pair |
| Proposition 10 | `proposition10` | `Multigraph` | multigraphs and simple graphs (S2) |
| Lemma 11 | `lemma11` | `Gluing` | none |
| Proposition 12 | `proposition12` | `Gluing` | none |
| Lemma 13 | `lemma13` | `Gluing` | stated for the `k + 1` points `x_0, …, x_k` |
| Proposition 14 | `proposition14` | `Splitting/SeedLaw` | at least two vertices; whole process, and each fixed `n` (S3, S5) |
| Lemma 15 | `lemma15` | `Dimension` | none |
| Proposition 16 | `proposition16` | `Nested/Aldous` | law stated through a coupling (S6) |
| Proposition 17 | `proposition17` | `Nested/Geometry` | none |
| Proposition 18 | `proposition18` | `PoissonBoundary` | definition of the Poisson boundary made precise (S7) |

## Conventions and differences in the statements

- **Graphs and laws.** A finite graph is a simple graph on `Fin n`; trees are compared up to graph
  isomorphism. `lpamLaw S n` is the law of $T_n^{(S)}$, and is meaningful for `n ≥ S.size`.
  `PolylogLe a b` is the paper's $a_n\ll b_n$: $|a_n|\le C(\log n)^\gamma|b_n|$ for $n$ large enough.
- **Random metric spaces.** Compact spaces are points of Mathlib's Gromov–Hausdorff space, with its
  Borel σ-field. Trees and looptrees coded by a function are the library's. The Brownian tree is coded
  by the normalized Brownian excursion, so that $2\sqrt2\,\mathcal L$ is the limit in Theorem 2.
- **S1.** The paper attributes to Bubeck, Mossel and Rácz the fact that $d$ is a pseudo-metric, hence
  that the limit exists. The statement asserts the existence for
  trees with at least two vertices, and the metric property for at least three. The metric is stated
  as a list of properties of representatives: `d(S₁, S₂) = 0` if and only if the trees are isomorphic.
- **S2.** The looptree of a tree can have loops and multiple edges. Proposition 10 is proved for
  multigraphs, then for the simple graphs obtained by forgetting loops and multiplicities. The
  other results use the simple graphs, which have the same graph distance.
- **S3.** Corollary 3 and Proposition 14 assume that the seed has at least two vertices, as the model
  requires. The limit $\mathcal L^{(S)}$ is defined by its gluing: for each corner $c$ of the seed, an
  independent Brownian looptree cut at its root (the points $X_0$ and $X_1$ are not identified), with
  distances multiplied by $\sqrt{\alpha_c}$, where $\alpha$ is a vector of independent Gamma variables
  of parameter $1/2$ divided by their sum (the Dirichlet law). The two ends of a looptree
  correspond to the edges of $S$ before and after the corner, and ends on the same edge are identified.
- **S4.** The martingale property and the recurrence hold for the filtration of the trees up to
  isomorphism and for the larger one of the labelled trees. Decorated trees are trees on `Fin n` with
  positive labels, and the order is the paper's on these representatives: $\sigma\preceq\tau$ means
  $\sigma=\tau$ or $\sigma\prec\tau$. The observables only depend on the isomorphism class.
- **S5.** The paper states Proposition 14 for each fixed $n$, and Corollary 3 uses it for the whole
  process. Both forms are proved.
- **S6.** In Proposition 16 (ii), "the rescaled tree is a Brownian tree with two independent uniform
  points, independent of the mass" is stated by the existence of a coupling with an excursion and two
  uniform times, independent of the mass, such that almost surely the rescaled tree with its mass
  measure and its two points is the coded one.
- **S7.** The paper recalls that a bounded harmonic function is the integral of a bounded function on the
  Poisson boundary. The Lean definition asks for probability measures $\nu_x$ that are harmonic in
  $x$, and for a function on the boundary with the same bound as the harmonic function. Both
  properties are needed for the result. Uniqueness of the function is not required, so that the result
  covers at least the usual boundaries. The statement also asserts that the trajectories with their tail
  σ-field form such a boundary.

## Proof routes

- **Section 2.** The combinatorial identities and the general estimates are in the library, for plane
  trees, and are transferred to graphs here. The order differs from the paper's. The recurrence of
  Lemma 6 gives Corollary 7, and Corollary 7 gives Lemma 8 (ii) directly. The coefficients of
  Proposition 5 solve a triangular system, and its $L^2$ bound follows from Lemma 8 (ii). It gives
  Lemma 8 (i), and then Lemma 9, by $D_{\tau,\tau'}\le D_\tau D_{\tau'}$ and the Cauchy–Schwarz inequality;
  the paper's recurrence for pairs is not used. Theorem 1 follows from Proposition 5 as in the paper.
- **Theorem 2.** As in the paper, the looptree of the planted tree is the gluing of Rémy's tree
  (Proposition 10), gluings are continuous (Lemma 13) and well approximated by finitely many labels
  (Proposition 12). The almost sure convergence of Rémy's trees is proved here: distances between
  labels converge by a submartingale argument, the law of the limit is found with the library's limit
  theorem for conditioned binary trees, and an estimate on inverse factorial moments gives finite
  nets that are uniform in $n$.
- **Proposition 14 and Corollary 3.** The process is followed step by step, and the urn limit comes
  from a mixture representation with Gamma weights. Corollary 3 uses looptrees cut at
  their root, with two distinguished points, and the stability of finite gluings.
- **Proposition 16.** Aldous' decomposition is proved by running Rémy's chain from the tree with three
  leaves and by identifying the limits by their distance matrices.
- **Lemma 15, Propositions 4 and 17.** The nested subtrees are those of the paper. The passage from
  the radii $\mathcal X_i$ to all radii is done on an exponential scale. In Proposition 4, the upper
  bound comes from Hölder estimates for the Brownian excursion and the lower bound from Lemma 15 and a
  mass distribution principle, all proved in Lean.
- **Proposition 18.** Through harmonic functions, as in the paper, with integral estimates instead of
  the extreme points of the set of bounded harmonic functions. That the tail σ-field gives a Poisson
  boundary is proved by martingale convergence.

## Corrections to the paper

Except for item 1, which only concerns the normalization of $\mathcal L^{(S)}$ in its definition, these
do not change a numbered statement. They are also in the published version.

1. **Construction of $\mathcal L^{(S)}$ (Section 3.4).** The glued spaces should be
   $\sqrt{\alpha_i}\,\widetilde{\mathcal L}_i$: the factor $2\sqrt2$ is already in Corollary 3.
2. **Line-breaking construction (remark in Section 3).** The intensity $\frac t2\,dt$ gives
   $2\sqrt2\,\mathcal L$; for $\mathcal L$ it should be $4t\,dt$. Not formalized.
3. **Proof of Proposition 5, (10).** The bound on $\overline a_n$ can fail: for single vertices
   labelled 3 and 2, $\overline a_n\to6$. When the exponent is negative, the sum over $j<n$ should be
   replaced by minus the sum over $j\ge n$.
4. **Proof of Proposition 5, (11).** The sign before the inner sum should be a minus.
5. **Proof of Corollary 7.** The recurrence should start from a time at which the expectation is
   positive, since $D_\tau(S)$ can be zero.
6. **Proof of Lemma 8 (ii).** The bound holds after taking expectations, not conditionally: for a star
   with $n$ vertices and a vertex labelled 2, the conditional second moment is $2(n-1)^2+2$.
7. **Proof of Lemma 9.** The recurrence requires both weights to be larger than 1; the other case
   is immediate.
8. **Proof of Proposition 16.** The proportion $\alpha$ is not independent of the parent tree. What holds,
   and suffices, is the independence of the rescaled tree from the previous proportions.
9. **Proof of Lemma 15.** The bound is obtained along the radii $\mathcal X_i$ only, and has to be
   extended to all radii.

Misprints: in the proof of Lemma 6, $n\ge|S|$ and $\deg\phi(w')$ in the last two products; in (6),
$[\deg\phi(u)]_{\ell(u)}$; in the proof of Lemma 9, $D_{\tau,\tau'}(T_{n+1})$ on the left; several
reversed arguments in the proof of Proposition 5; $(k+1)$-pointed in Lemma 13; $d_{\mathrm{GH}}$ instead
of the printed $d_{\mathrm H}$ in the proof of Theorem 2; $n-|S|$ draws of the urn in the proof of Proposition 14;
$\pi(\widetilde P_{i+1})=\pi(X_{k_{i+1}})$ in the proof of Proposition 17; $h_A(x)-h_A(y)$ and the layer
$V_0$ in the proof of Proposition 18.

## Comparator target

[Challenge.lean](Challenge.lean) states Theorem 1 with all its definitions and imports only Mathlib.
[Solution.lean](Solution.lean) imports the proved library, and [comparator.json](comparator.json) selects
`PreferentialAttachmentSeed.theorem1`. The `sorry` of the Challenge is the only one in the repository.

## Verification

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

The axioms of the 18 declarations are `propext`, `Classical.choice` and `Quot.sound`.

## How the formalization was produced

The code and this report were written with AI assistance under the direction of Igor Kortchemski.
Claude Code coordinated; workers from the Claude, GPT and Kimi families wrote the proofs. Before any
proof, each statement was audited against the paper by an independent agent, then provisionally
approved by two AI reviewers (GPT and Gemini families) working separately; the statements of
Theorems 1 and 2, Corollary 3 and Propositions 4 and 5 were also translated back to mathematics by
an agent that had not seen the paper. The statements were then fixed. Igor Kortchemski ratified them
on 17 December 2026, after the proofs; only a comment of the Challenge was changed then. Every
result was audited again by an independent agent after its proof. Agent audits are not human peer
review, and no human line-by-line review of the proofs is claimed.
