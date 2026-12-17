/-
`SimpleGraph.hypercube` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean` (the same file on `main`),
and the statement of `Erdos576CubeMinusEdge.erdos_576_variants_missing_edge` from the theorem
`Erdos576.erdos_576.variants.missing_edge` in `FormalConjectures/ErdosProblems/576.lean`, added by
commit 1a8321c2d01abccab85b4364e31020b4d684770e
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# The Turán number of the cube minus an edge (Erdős Problem #576, variant): statement

Let `Q₃` be the 3-dimensional cube graph (8 vertices, 12 edges) and, for an edge `e` of `Q₃`,
let `Q₃ − e` be the cube with that edge deleted. The Turán number `ex(n; H)` is the largest number
of edges of a graph on `n` vertices with no subgraph isomorphic to `H`. Erdős Problem #576 asks
for the order of growth of `ex(n; Q_k)`. For the cube `Q₃` it is open (Erdős asked whether it is
`n^{8/5}`). Erdős and Simonovits (1970) showed that `ex(n; Q₃ − e)` has order `n^{3/2}`:

* `Erdos576CubeMinusEdge.erdos_576_variants_missing_edge`: for every edge `e` of `Q₃`,
  `ex(n; Q₃ − e) = Θ(n^{3/2})`.

## Conventions

* The statement is formal-conjectures' `Erdos576.erdos_576.variants.missing_edge` (tagged
  `research solved`), copied verbatim. `SimpleGraph.hypercube` is formal-conjectures' definition:
  the vertices of `hypercube n` are the maps `Fin n → Bool`, and two of them are adjacent when
  they differ in exactly one coordinate. It is not in Mathlib, so it is restated here in the same
  source form. Comparator checks that it is the same term as the copy used by the proof.
  `SimpleGraph.extremalNumber n H` (Mathlib) is the largest number of edges of a graph on
  `Fin n` that does not contain `H` as a subgraph (`H.Free`), and `=Θ[atTop]` is Mathlib's
  `Asymptotics.IsTheta` along `atTop`.
* The quantifier ranges over the 12 edges of `Q₃`, a nonempty set, so the statement is not
  vacuous. All 12 instances are isomorphic, since `Q₃` is edge-transitive, but each one is
  covered. `deleteEdges {e}` keeps all 8 vertices, so `Q₃ − e` has 8 vertices and 11 edges.
* `=Θ[atTop]` asks for both `O` directions and ignores small `n`. `(3 / 2 : ℝ)` is a real
  exponent (`Real.rpow`).
* Written with `∀` exactly as here, the type is the body of the proposition
  `Erdos576CubeMinusEdge.statement` in `Erdos576CubeMinusEdge/Statement.lean`, which the proof
  development proves.
-/

@[expose] public section

namespace SimpleGraph

open scoped Finset

/-- `hypercube n` is the `n`-dimensional hypercube graph `Qₙ`: the vertices are the `n`-bit
vectors, and two vertices are adjacent when they differ in exactly one coordinate. -/
def hypercube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ h := (congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)).trans h
  loopless.irrefl _ := by simp

end SimpleGraph

namespace Erdos576CubeMinusEdge

open Asymptotics Filter SimpleGraph

/-- **Erdős–Simonovits (1970).** For every edge `e` of the cube `Q₃`, the Turán number of
`Q₃ − e` has order `n^{3/2}`. -/
theorem erdos_576_variants_missing_edge :
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  sorry

end Erdos576CubeMinusEdge
