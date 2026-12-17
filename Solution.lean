module

public import Erdos576CubeMinusEdge

/-!
# The Turán number of the cube minus an edge (Erdős #576, variant `missing_edge`): proof

The proof development is in `Erdos576CubeMinusEdge/`, and `Erdos576CubeMinusEdge/Proof.lean`
proves `Erdos576CubeMinusEdge.proof : Erdos576CubeMinusEdge.statement`. The type of
`Erdos576CubeMinusEdge.erdos_576_variants_missing_edge` below is the body of
`Erdos576CubeMinusEdge.statement` (`Erdos576CubeMinusEdge/Statement.lean`), so the proof is that
theorem. `SimpleGraph.hypercube`, copied from formal-conjectures, is in
`Erdos576CubeMinusEdge/Statement.lean`.

Comparator checks that `Erdos576CubeMinusEdge.erdos_576_variants_missing_edge` has the same type
here as in `Challenge.lean`, that the definitions it uses agree, and that the proof uses only
`propext`, `Classical.choice` and `Quot.sound`.
-/

public section

namespace Erdos576CubeMinusEdge

open Asymptotics Filter SimpleGraph

/-- **Erdős–Simonovits.** See `Challenge.lean`. -/
theorem erdos_576_variants_missing_edge :
    ∀ e ∈ (hypercube 3).edgeSet,
      (fun n : ℕ => (extremalNumber n ((hypercube 3).deleteEdges {e}) : ℝ)) =Θ[atTop]
        (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :=
  proof

end Erdos576CubeMinusEdge
