# The Turán number of the cube minus an edge (Erdős #576) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of a
theorem of P. Erdős and M. Simonovits (1970), a solved variant of
[Erdős problem #576](https://www.erdosproblems.com/576): if $Q_3$ is the cube graph and $e$ is one
of its edges, then

$$\mathrm{ex}(n; Q_3 - e) = \Theta(n^{3/2}),$$

where $\mathrm{ex}(n; H)$ is the largest number of edges of a graph on $n$ vertices with no
subgraph isomorphic to $H$. The statement is formal-conjectures'
`Erdos576.erdos_576.variants.missing_edge`, copied verbatim. As far as we know, this is the first
Lean proof of that statement (search of 2026-12-17). The mathematics is classical. Problem #576
itself, the order of growth of $\mathrm{ex}(n; Q_k)$ (for $Q_3$: is it $n^{8/5}$?), remains
open, and this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
namespace SimpleGraph

open scoped Finset

def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

open Asymptotics Filter SimpleGraph

theorem Erdos576CubeMinusEdge.erdos_576_variants_missing_edge :
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))
```

- The type of the theorem is the statement of `Erdos576.erdos_576.variants.missing_edge` in
  google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/576.lean`, added by commit
  [`1a8321c`](https://github.com/google-deepmind/formal-conjectures/commit/1a8321c2d01abccab85b4364e31020b4d684770e)
  (#7131, 2026-12-12), tagged `research solved` and unchanged on `main` as of 2026-12-17.
- `SimpleGraph.hypercube` is formal-conjectures' definition
  (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean` at commit
  `54914c8e4fcb429392af49d784274db329ae9feb`, the same file on `main`), which is not in Mathlib.
  Two vertices of `hypercube n`, maps `Fin n → Bool`, are adjacent when they differ in exactly
  one coordinate. The `Adj` field is verbatim. Upstream the `symm` field is proved by
  `simp [eq_comm]`, which creates a private auxiliary lemma whose name contains the module name.
  The definition elaborated in `Challenge.lean` would then differ from the copy the proof uses,
  and Comparator rejects that. So both copies prove `symm` by the term above. It is a proof of a
  proposition, so the graph is the same.
- `SimpleGraph.extremalNumber n H` (Mathlib) is the largest number of edges of a graph on `Fin n`
  with no copy of `H` as a subgraph, not necessarily induced. `=Θ[atTop]` is
  `Asymptotics.IsTheta` along `atTop`: both $O$ directions, for all large $n$.
- The quantifier ranges over the 12 edges of $Q_3$, so the statement is not vacuous. The 12
  graphs $Q_3 - e$ are isomorphic, but the proof covers each edge directly. `deleteEdges {e}`
  keeps all 8 vertices. `(3 / 2 : ℝ)` is a real exponent.

## Layout

- `Challenge.lean`: `SimpleGraph.hypercube` and the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos576CubeMinusEdge.proof`.
- `Erdos576CubeMinusEdge/Statement.lean`: `SimpleGraph.hypercube` with its `DecidableRel`
  instance and `simp` lemma `hypercube_adj` from the same formal-conjectures file, and
  `Erdos576CubeMinusEdge.statement`.
- `Erdos576CubeMinusEdge/Proof.lean`: the asymptotics (82 lines).
- `Erdos576CubeMinusEdge/Pattern.lean`, `Upper.lean`, `Lower.lean`: the cube minus an edge, the
  upper bound and the lower bound (546 lines in all).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

**Upper bound** (`Upper.lean`, `Pattern.lean`): a graph on $n$ vertices with more than
$5(\lfloor\sqrt n\rfloor + 1)\,n$ edges contains $Q_3 - e$, so
$\mathrm{ex}(n; Q_3 - e) \le 10\,n^{3/2}$. This is a direct form of the Erdős–Simonovits
reduction theorem with $Q_3 - e \subseteq K_{1,1} * P_6$ (Füredi and Simonovits, Theorem 7.2 and
Corollaries 7.3 and 7.4).

1. Delete vertices of small degree until every remaining vertex has at least
   $\delta = 5(\lfloor\sqrt n\rfloor + 1)$ neighbours.
2. Count walks $u - x - y - w$ with $u \ne w$: each edge $xy$ is the middle of at least
   $\delta(\delta - 1) > 14n$ of them, so some $u \ne w$ have more than
   $7(|N(u)| + |N(w)|)$ adjacent pairs $(x, y)$ with $x \in N(u)$, $y \in N(w)$.
3. Prune vertices with at most 7 neighbours on the other side and choose a path
   $x_1 y_1 x_2 y_2 x_3 y_3$ with $x_i \in N(u)$, $y_i \in N(w)$ greedily.
4. $u$, $w$ and the path carry a copy of $Q_3 - e$ for each of the 12 edges $e$, checked by
   `decide` over the Boolean coordinates.

**Lower bound** (`Lower.lean`, `Proof.lean`): $Q_3 - e$ contains a 4-cycle. Join the $p^2$ points
of the affine plane over $\mathbb F_p$ to its $p^2$ nonvertical lines $y = ax + b$ by incidence.
This graph has $2p^2$ vertices, $p^3$ edges and no 4-cycle. Bertrand's postulate gives a prime $p$ with $2p^2 \le n$ and $216\,p^3 \ge n^{3/2}$ for
$n \ge 8$, so $\mathrm{ex}(n; Q_3 - e) \ge n^{3/2}/216$.

This repository is a port of
[erdos576-cube-minus-edge-lean](https://github.com/tunaovul/erdos576-cube-minus-edge-lean) (Lean
v4.33.1, depending on formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` and the module
system. The changes are:

- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`.
- `import FormalConjecturesUtil` is replaced by an import of
  `Erdos576CubeMinusEdge/Statement.lean`, which imports Mathlib and contains the copy of
  `SimpleGraph.hypercube` described above.

The text of the proof is otherwise unchanged, and it builds on Mathlib `v4.35.0` without
further edits.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`lake comparator` accepts the solution with Lean's kernel and the bundled nanoda and con-ron
kernels, and the theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and AI use

The Lean proof was written by Claude (Anthropic) from the statement alone; the human maintainer
chose the target and approved the statement before any proving. No new mathematics is claimed.
See `formalization.yaml` for details.

## References

- P. Erdős and M. Simonovits, *Some extremal problems in graph theory*, in Combinatorial Theory
  and Its Applications I (Proc. Colloq. Balatonfüred, 1969), North-Holland, Amsterdam, 1970,
  377–390.
- Z. Füredi and M. Simonovits, *The history of degenerate (bipartite) extremal graph problems*,
  in Erdős Centennial, Bolyai Soc. Math. Stud. 25, János Bolyai Math. Soc., Budapest, 2013,
  169–264. [arXiv:1306.5167](https://arxiv.org/abs/1306.5167), Theorem 7.2 and Corollaries 7.3
  and 7.4 (where the cube is called $Q_8$).
- [Erdős problem #576](https://www.erdosproblems.com/576)

## Licence

Apache-2.0 (`LICENSE`). The statement and the definition `SimpleGraph.hypercube` are copied from
google-deepmind/formal-conjectures (Apache-2.0, copyright The Formal Conjectures Authors).
