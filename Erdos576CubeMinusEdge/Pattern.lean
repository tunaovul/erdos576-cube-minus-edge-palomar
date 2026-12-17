module

public import Erdos576CubeMinusEdge.Statement

/-!
# Erdős #576 (`missing_edge`): combinatorics of the cube minus an edge

* `Erdos576CubeMinusEdge.isContained_of_config`: eight distinct vertices of `G` carrying the
  pattern "cube minus one edge" give a copy of `Q₃ - e` for the given edge `e`.
* `Erdos576CubeMinusEdge.exists_fourCycle`: `Q₃ - e` contains a 4-cycle.
-/

@[expose] public section

namespace Erdos576CubeMinusEdge

open SimpleGraph Finset

/-- Boolean form of adjacency in the 3-cube. -/
def cadj (u v : Fin 3 → Bool) : Bool :=
  (u 0 != v 0).toNat + (u 1 != v 1).toNat + (u 2 != v 2).toNat == 1

theorem cube_adj_iff (u v : Fin 3 → Bool) : (hypercube 3).Adj u v ↔ cadj u v = true := by
  rw [hypercube_adj, Finset.card_filter, Fin.sum_univ_three]
  simp only [cadj, beq_iff_eq]
  cases u 0 <;> cases v 0 <;> cases u 1 <;> cases v 1 <;> cases u 2 <;> cases v 2 <;> simp

theorem vec_eta (v : Fin 3 → Bool) : v = ![v 0, v 1, v 2] := by
  funext i; fin_cases i <;> rfl

/-- The coordinate in which `a` and `b` differ (if they are adjacent). -/
def dir (a b : Fin 3 → Bool) : Fin 3 :=
  if a 0 != b 0 then 0 else if a 1 != b 1 then 1 else 2

/-- Coordinates of `v` relative to the edge `ab`: bit 4 is the direction of the edge. -/
def code (a b v : Fin 3 → Bool) : Fin 8 :=
  (if v (dir a b) != a (dir a b) then 4 else 0) +
  (if v (dir a b + 1) != a (dir a b + 1) then 2 else 0) +
  (if v (dir a b + 2) != a (dir a b + 2) then 1 else 0)

/-- The pattern graph: the cube on `Fin 8` (bits) minus the edge `0 — 4`. -/
def padj (p q : Fin 8) : Bool :=
  (p.val ^^^ q.val == 1 || p.val ^^^ q.val == 2 || p.val ^^^ q.val == 4) &&
    !(p.val == 0 && q.val == 4) && !(p.val == 4 && q.val == 0)

theorem code_core : ∀ a0 a1 a2 b0 b1 b2 v0 v1 v2 w0 w1 w2 : Bool,
    cadj ![a0, a1, a2] ![b0, b1, b2] = true →
    (code ![a0, a1, a2] ![b0, b1, b2] ![v0, v1, v2] =
        code ![a0, a1, a2] ![b0, b1, b2] ![w0, w1, w2] →
      (v0 = w0 ∧ v1 = w1 ∧ v2 = w2)) ∧
    (cadj ![v0, v1, v2] ![w0, w1, w2] = true →
      ¬ ((v0 = a0 ∧ v1 = a1 ∧ v2 = a2) ∧ (w0 = b0 ∧ w1 = b1 ∧ w2 = b2)) →
      ¬ ((v0 = b0 ∧ v1 = b1 ∧ v2 = b2) ∧ (w0 = a0 ∧ w1 = a1 ∧ w2 = a2)) →
      padj (code ![a0, a1, a2] ![b0, b1, b2] ![v0, v1, v2])
        (code ![a0, a1, a2] ![b0, b1, b2] ![w0, w1, w2]) = true) := by
  decide


theorem vec_eq_iff (u v : Fin 3 → Bool) : u = v ↔ (u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption

theorem code_spec (a b : Fin 3 → Bool) (hab : (hypercube 3).Adj a b) :
    Function.Injective (code a b) ∧
    ∀ v w, ((hypercube 3).deleteEdges {s(a, b)}).Adj v w → padj (code a b v) (code a b w) = true := by
  rw [cube_adj_iff] at hab
  rw [vec_eta a, vec_eta b] at hab ⊢
  refine ⟨fun v w h => ?_, fun v w h => ?_⟩
  · rw [vec_eta v, vec_eta w] at h
    have := (code_core _ _ _ _ _ _ _ _ _ _ _ _ hab).1 h
    rw [vec_eq_iff]; exact this
  · rw [deleteEdges_adj, cube_adj_iff] at h
    obtain ⟨h1, h2⟩ := h
    rw [Set.mem_singleton_iff, Sym2.eq_iff, not_or] at h2
    rw [vec_eta v, vec_eta w] at h1 ⊢
    refine (code_core _ _ _ _ _ _ _ _ _ _ _ _ hab).2 h1 ?_ ?_
    · intro h; apply h2.1
      rw [vec_eq_iff, vec_eq_iff]; exact h
    · intro h; apply h2.2
      rw [vec_eq_iff, vec_eq_iff]; exact h

variable {V : Type*}

/-- The configuration found in dense graphs: a path `x₁ y₁ x₂ y₂ x₃ y₃`, a vertex `u` joined to
the `xᵢ` and a vertex `w` joined to the `yᵢ`, all eight distinct. -/
def Config (G : SimpleGraph V) (u w x1 y1 x2 y2 x3 y3 : V) : Prop :=
  [y3, x3, y2, x2, y1, x1, u, w].Nodup ∧ G.Adj u x1 ∧ G.Adj u x2 ∧ G.Adj u x3 ∧
    G.Adj w y1 ∧ G.Adj w y2 ∧ G.Adj w y3 ∧
    G.Adj x1 y1 ∧ G.Adj y1 x2 ∧ G.Adj x2 y2 ∧ G.Adj y2 x3 ∧ G.Adj x3 y3

/-- Position in the list `[y3, x3, y2, x2, y1, x1, u, w]` of the image of a code. -/
def perm8 : Fin 8 → Fin 8 := ![5, 6, 4, 3, 0, 1, 7, 2]

theorem perm8_injective : Function.Injective perm8 := by decide

theorem isContained_of_config (G : SimpleGraph V) {u w x1 y1 x2 y2 x3 y3 : V}
    (h : Config G u w x1 y1 x2 y2 x3 y3) (a b : Fin 3 → Bool) (hab : (hypercube 3).Adj a b) :
    ((hypercube 3).deleteEdges {s(a, b)}) ⊑ G := by
  obtain ⟨hnd, a1, a2, a3, b1, b2, b3, c1, c2, c3, c4, c5⟩ := h
  obtain ⟨hinj, hadj⟩ := code_spec a b hab
  let T : Fin 8 → V := fun p => [y3, x3, y2, x2, y1, x1, u, w].get (perm8 p)
  have hT : Function.Injective T := fun p q hpq =>
    perm8_injective (List.nodup_iff_injective_get.1 hnd hpq)
  have hTadj : ∀ p q, padj p q = true → G.Adj (T p) (T q) := by
    intro p q
    fin_cases p <;> fin_cases q <;>
      simp [padj, T, perm8, a1, a2, a3, b1, b2, b3, c1, c2, c3, c4, c5,
        a1.symm, a2.symm, a3.symm, b1.symm, b2.symm, b3.symm, c1.symm, c2.symm, c3.symm,
        c4.symm, c5.symm]
  exact ⟨⟨⟨fun v => T (code a b v), fun {v w} h => hTadj _ _ (hadj v w h)⟩,
    fun v w h => hinj (hT h)⟩⟩

/-- Flip coordinate `j`. -/
def flp (v : Fin 3 → Bool) (j : Fin 3) : Fin 3 → Bool := fun i => if i = j then !v i else v i

def veq (u v : Fin 3 → Bool) : Bool := u 0 == v 0 && u 1 == v 1 && u 2 == v 2

theorem veq_false (u v : Fin 3 → Bool) (h : veq u v = false) : u ≠ v := by
  rintro rfl; simp [veq] at h

theorem cycle_core : ∀ a0 a1 a2 b0 b1 b2 : Bool,
    cadj ![a0, a1, a2] ![b0, b1, b2] = true →
    let a := ![a0, a1, a2]
    let b := ![b0, b1, b2]
    let v1 := flp a (dir a b + 1)
    let v2 := flp v1 (dir a b + 2)
    let v4 := flp b (dir a b + 1)
    let v3 := flp v4 (dir a b + 2)
    cadj v1 v2 = true ∧ cadj v2 v3 = true ∧ cadj v3 v4 = true ∧ cadj v4 v1 = true ∧
      veq v1 v3 = false ∧ veq v2 v4 = false ∧
      veq v1 a = false ∧ veq v2 a = false ∧ veq v3 a = false ∧ veq v4 a = false := by
  decide

/-- `Q₃ - e` contains a 4-cycle. -/
theorem exists_fourCycle (a b : Fin 3 → Bool) (hab : (hypercube 3).Adj a b) :
    ∃ v1 v2 v3 v4 : Fin 3 → Bool, v1 ≠ v3 ∧ v2 ≠ v4 ∧
      ((hypercube 3).deleteEdges {s(a, b)}).Adj v1 v2 ∧
      ((hypercube 3).deleteEdges {s(a, b)}).Adj v2 v3 ∧
      ((hypercube 3).deleteEdges {s(a, b)}).Adj v3 v4 ∧
      ((hypercube 3).deleteEdges {s(a, b)}).Adj v4 v1 := by
  rw [cube_adj_iff] at hab
  rw [vec_eta a, vec_eta b] at hab ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := cycle_core _ _ _ _ _ _ hab
  refine ⟨_, _, _, _, veq_false _ _ h5, veq_false _ _ h6, ?_, ?_, ?_, ?_⟩ <;>
    rw [deleteEdges_adj, cube_adj_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  · exact ⟨h1, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [veq_false _ _ h7 h, veq_false _ _ h8 h]⟩
  · exact ⟨h2, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [veq_false _ _ h8 h, veq_false _ _ h9 h]⟩
  · exact ⟨h3, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [veq_false _ _ h9 h, veq_false _ _ h10 h]⟩
  · exact ⟨h4, by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [veq_false _ _ h10 h, veq_false _ _ h7 h]⟩

end Erdos576CubeMinusEdge
