module

public import Erdos576CubeMinusEdge.Statement
public import Erdos576CubeMinusEdge.Upper
public import Erdos576CubeMinusEdge.Lower

/-!
# Proof: the Turán number of the cube minus an edge is `Θ(n^{3/2})` (Erdős #576, `missing_edge`)

* Upper bound (`Erdos576CubeMinusEdge/Upper.lean`): a `(Q₃ - e)`-free graph on `n` vertices
  has at most `5 (⌊√n⌋ + 1) n ≤ 10 n^{3/2}` edges.
* Lower bound (`Erdos576CubeMinusEdge/Lower.lean`): for a prime `p` with `2 p² ≤ n`, the
  incidence graph between the points of the affine plane over `𝔽_p` and its nonvertical lines
  `y = a x + b` is `C₄`-free, hence `(Q₃ - e)`-free, and has `2 p²` vertices and `p³` edges;
  Bertrand's postulate gives such a `p` with `216 p³ ≥ n^{3/2}`.
-/

@[expose] public section

namespace Erdos576CubeMinusEdge

open Asymptotics Filter SimpleGraph

theorem proof : statement := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
  rw [mem_edgeSet] at he
  constructor
  · apply Asymptotics.IsBigO.of_bound 10
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : extremalNumber n ((hypercube 3).deleteEdges {s(a, b)}) ≤
        5 * (Nat.sqrt n + 1) * n := by
      have := (extremalNumber_le_iff (V := Fin n) ((hypercube 3).deleteEdges {s(a, b)})
        (5 * (Nat.sqrt n + 1) * n)).2
        (fun G _ hG => by convert card_edgeFinset_le_of_free a b he G hG)
      simpa using this
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    have h4 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn'
    calc (extremalNumber n ((hypercube 3).deleteEdges {s(a, b)}) : ℝ)
        ≤ ((5 * (Nat.sqrt n + 1) * n : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 5 * ((Nat.sqrt n : ℝ) + 1) * n := by push_cast; ring
      _ ≤ 5 * (Real.sqrt n + Real.sqrt n) * n := by gcongr
      _ = 10 * (n * Real.sqrt n) := by ring
      _ = 10 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [h3]
  · apply Asymptotics.IsBigO.of_bound 216
    filter_upwards [eventually_ge_atTop 8] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    set k := Nat.sqrt (n / 8) with hk
    have hk1 : 1 ≤ k := by
      rw [hk, Nat.le_sqrt]
      omega
    have hk2 : k * k ≤ n / 8 := Nat.sqrt_le (n / 8)
    have hk3 : n / 8 < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / 8)
    obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
    haveI : Fact p.Prime := ⟨hp⟩
    have hpn : 2 * p ^ 2 ≤ n := by
      have : p ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hp2 2
      nlinarith [Nat.div_mul_le_self n 8]
    have hlow := le_extremalNumber p a b he n hpn
    have hk3' : k ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hkp.le 3
    have hn36 : n ≤ 36 * k ^ 2 := by
      have : n < 8 * (n / 8) + 8 := by omega
      nlinarith
    have hkR : (k : ℝ) ^ 3 ≤ (extremalNumber n ((hypercube 3).deleteEdges {s(a, b)}) : ℝ) := by
      exact_mod_cast hk3'.trans hlow
    have hnR : (n : ℝ) ≤ ((6 * k : ℝ) ^ (2 : ℝ)) := by
      rw [Real.rpow_two]
      have : (n : ℝ) ≤ ((36 * k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn36
      push_cast at this
      nlinarith
    calc (n : ℝ) ^ (3 / 2 : ℝ) ≤ ((6 * k : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hnR (by norm_num)
      _ = (6 * k : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
      _ = 216 * (k : ℝ) ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ 216 * (extremalNumber n ((hypercube 3).deleteEdges {s(a, b)}) : ℝ) := by gcongr

end Erdos576CubeMinusEdge
