module

public import Erdos576CubeMinusEdge.Pattern

/-!
# Erdős #576 (`missing_edge`): the lower bound `ex(n; Q₃ - e) ≥ p³` when `2 p² ≤ n`

The point-line incidence graph of the affine plane over `ZMod p` (lines `y = a x + b`) has
`2 p²` vertices, `p³` edges and no 4-cycle, while `Q₃ - e` contains a 4-cycle.
-/

@[expose] public section

namespace Erdos576CubeMinusEdge

open SimpleGraph Finset

variable (p : ℕ) [Fact p.Prime]

/-- Points and (non-vertical) lines of the affine plane over `ZMod p`. -/
abbrev PL := (ZMod p × ZMod p) ⊕ (ZMod p × ZMod p)

/-- Incidence of the point `P` with the line `y = L.1 * x + L.2`. -/
def inc : PL p → PL p → Prop
  | Sum.inl P, Sum.inr L => P.2 = L.1 * P.1 + L.2
  | _, _ => False

/-- The point-line incidence graph. -/
def incGraph : SimpleGraph (PL p) := SimpleGraph.fromRel (inc p)

lemma adj_inl_inr (P L : ZMod p × ZMod p) :
    (incGraph p).Adj (Sum.inl P) (Sum.inr L) ↔ P.2 = L.1 * P.1 + L.2 := by
  simp [incGraph, inc]

lemma adj_inr_inl (P L : ZMod p × ZMod p) :
    (incGraph p).Adj (Sum.inr L) (Sum.inl P) ↔ P.2 = L.1 * P.1 + L.2 := by
  rw [adj_comm, adj_inl_inr]

lemma not_adj_inl_inl (P Q : ZMod p × ZMod p) :
    ¬ (incGraph p).Adj (Sum.inl P) (Sum.inl Q) := by
  simp [incGraph, inc]

lemma not_adj_inr_inr (P Q : ZMod p × ZMod p) :
    ¬ (incGraph p).Adj (Sum.inr P) (Sum.inr Q) := by
  simp [incGraph, inc]

lemma no_c4_aux (P1 P3 L2 L4 : ZMod p × ZMod p) (h13 : P1 ≠ P3) (h24 : L2 ≠ L4)
    (e1 : P1.2 = L2.1 * P1.1 + L2.2) (e2 : P3.2 = L2.1 * P3.1 + L2.2)
    (e3 : P3.2 = L4.1 * P3.1 + L4.2) (e4 : P1.2 = L4.1 * P1.1 + L4.2) : False := by
  have h : (L2.1 - L4.1) * (P1.1 - P3.1) = 0 := by linear_combination e4 - e1 - e3 + e2
  rcases mul_eq_zero.1 h with h | h
  · have h' : L2.1 = L4.1 := sub_eq_zero.1 h
    have h'' : L2.2 = L4.2 := by linear_combination e4 - e1 - P1.1 * h'
    exact h24 (Prod.ext h' h'')
  · have h' : P1.1 = P3.1 := sub_eq_zero.1 h
    have h'' : P1.2 = P3.2 := by rw [e1, e2, h']
    exact h13 (Prod.ext h' h'')

lemma incGraph_no_c4 (v1 v2 v3 v4 : PL p) (h13 : v1 ≠ v3) (h24 : v2 ≠ v4)
    (a12 : (incGraph p).Adj v1 v2) (a23 : (incGraph p).Adj v2 v3)
    (a34 : (incGraph p).Adj v3 v4) (a41 : (incGraph p).Adj v4 v1) : False := by
  rcases v1 with P1 | L1 <;> rcases v2 with P2 | L2
  · exact not_adj_inl_inl p _ _ a12
  · rcases v3 with P3 | L3
    swap
    · exact not_adj_inr_inr p _ _ a23
    rcases v4 with P4 | L4
    · exact not_adj_inl_inl p _ _ a34
    rw [adj_inl_inr] at a12 a34
    rw [adj_inr_inl] at a23 a41
    exact no_c4_aux p P1 P3 L2 L4 (fun h => h13 (by rw [h])) (fun h => h24 (by rw [h]))
      a12 a23 a34 a41
  · rcases v3 with P3 | L3
    · exact not_adj_inl_inl p _ _ a23
    rcases v4 with P4 | L4
    swap
    · exact not_adj_inr_inr p _ _ a34
    rw [adj_inl_inr] at a23 a41
    rw [adj_inr_inl] at a12 a34
    exact no_c4_aux p P2 P4 L3 L1 (fun h => h24 (by rw [h])) (fun h => h13 (by rw [h]))
      a23 a34 a41 a12
  · exact not_adj_inr_inr p _ _ a12

theorem le_extremalNumber (a b : Fin 3 → Bool) (hab : (hypercube 3).Adj a b) (n : ℕ)
    (hn : 2 * p ^ 2 ≤ n) :
    p ^ 3 ≤ extremalNumber n ((hypercube 3).deleteEdges {s(a, b)}) := by
  classical
  have hcard : Fintype.card (PL p) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hfree : ((hypercube 3).deleteEdges {s(a, b)}).Free ((incGraph p).map f) := by
    rintro ⟨φ⟩
    obtain ⟨v1, v2, v3, v4, h13, h24, a12, a23, a34, a41⟩ := exists_fourCycle a b hab
    have b12 := φ.toHom.map_adj a12
    have b23 := φ.toHom.map_adj a23
    have b34 := φ.toHom.map_adj a34
    have b41 := φ.toHom.map_adj a41
    obtain ⟨w1, w2, -, e1, e2⟩ := (SimpleGraph.map_adj _ _ _ _).1 b12
    obtain ⟨w3, w4, -, e3, e4⟩ := (SimpleGraph.map_adj _ _ _ _).1 b34
    simp only [← e1, ← e2, ← e3, ← e4, SimpleGraph.map_adj_apply] at b12 b23 b34 b41
    refine incGraph_no_c4 p w1 w2 w3 w4 (fun h => h13 (φ.injective ?_))
      (fun h => h24 (φ.injective ?_)) b12 b23 b34 b41
    · show φ.toHom v1 = φ.toHom v3
      rw [← e1, ← e3, h]
    · show φ.toHom v2 = φ.toHom v4
      rw [← e2, ← e4, h]
  have hedges : p ^ 3 ≤ #((incGraph p).map f).edgeFinset := by
    have h1 : p ^ 3 = #(univ : Finset (ZMod p × ZMod p × ZMod p)) := by
      simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
      ring
    rw [h1]
    apply Finset.card_le_card_of_injOn
      (fun t => s(f (Sum.inl (t.1, t.2.1 * t.1 + t.2.2)), f (Sum.inr (t.2.1, t.2.2))))
    · intro t _
      rw [mem_coe, mem_edgeFinset, mem_edgeSet, SimpleGraph.map_adj_apply, adj_inl_inr]
    · rintro ⟨x, c, d⟩ - ⟨x', c', d'⟩ - h
      simp only [Sym2.eq_iff, f.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        reduceCtorEq, and_false, or_false] at h
      obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := h
      rfl
  have := card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at this
  exact hedges.trans this

end Erdos576CubeMinusEdge
