/-
`SimpleGraph.hypercube`, its `DecidableRel` instance and `SimpleGraph.hypercube_adj` below are
copied verbatim from google-deepmind/formal-conjectures, commit
54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean` (the same file on `main`)
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# The Turán number of the cube minus an edge (Erdős #576, variant `missing_edge`): statement

For every edge `e` of the 3-cube `Q₃` (8 vertices, 12 edges), the Turán number of `Q₃ − e`
(the cube with that edge deleted, all 8 vertices kept) is `Θ(n^{3/2})`. This is a theorem of
Erdős and Simonovits (1970).

`statement` is the body of `Erdos576.erdos_576.variants.missing_edge` (tagged `research solved`)
in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/576.lean`, added by
commit `1a8321c2d01abccab85b4364e31020b4d684770e` (#7131, 2026-12-12), copied verbatim.
`SimpleGraph.hypercube` is not in Mathlib, so its file is copied here (definition, instance and
`simp` lemma), and this development imports Mathlib only. `SimpleGraph.extremalNumber` and
`=Θ[atTop]` (`Asymptotics.IsTheta`) are Mathlib.

Edge cases: the quantifier ranges over the 12 edges of `Q₃` (a nonempty set, so the statement is
not vacuous). All 12 instances are isomorphic, since `Q₃` is edge-transitive, but each one is
covered. `=Θ[atTop]` asks for both `O` directions and ignores small `n`. `(3 / 2 : ℝ)` is a real
exponent. `deleteEdges {e}` keeps all 8 vertices, so `Q₃ − e` has 8 vertices and 11 edges.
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

instance (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

@[simp]
theorem hypercube_adj {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ #{i | u i ≠ v i} = 1 := Iff.rfl

end SimpleGraph

namespace Erdos576CubeMinusEdge

open Asymptotics Filter SimpleGraph

/-- Verbatim body of `Erdos576.erdos_576.variants.missing_edge` (formal-conjectures `1a8321c`). -/
def statement : Prop :=
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))

end Erdos576CubeMinusEdge
