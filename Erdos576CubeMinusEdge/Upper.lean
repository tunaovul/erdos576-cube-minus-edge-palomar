module

public import Erdos576CubeMinusEdge.Pattern

/-!
# Erdős #576 (`missing_edge`): the upper bound `ex(n; Q₃ - e) ≤ 5 (√n + 1) n`

Dense graphs contain the configuration `Config`: pass to a sub-vertex-set of large minimum
degree, double count walks `u - x - y - w` with `u ≠ w` to find `u ≠ w` with many edges between
`N(u)` and `N(w)`, and greedily find a path `x₁ y₁ x₂ y₂ x₃ y₃` there.
-/

@[expose] public section

namespace Erdos576CubeMinusEdge

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_not_mem_list (A : Finset V) (l : List V) (h : l.length < #A) :
    ∃ a ∈ A, a ∉ l := by
  by_contra hc
  push Not at hc
  have h1 : A ⊆ l.toFinset := fun a ha => List.mem_toFinset.2 (hc a ha)
  have h2 := Finset.card_le_card h1
  have h3 := List.toFinset_card_le l
  omega

/-- Number of pairs `(x, y) ∈ X × Y` with `x ~ y`. -/
def E (X Y : Finset V) : ℕ := ∑ x ∈ X, #(Y.filter (G.Adj x))

lemma E_eq_card (X Y : Finset V) :
    E G X Y = #((X ×ˢ Y).filter (fun q => G.Adj q.1 q.2)) := by
  rw [E, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

lemma E_erase_left (X Y : Finset V) {x : V} (hx : x ∈ X) :
    E G X Y = #(Y.filter (G.Adj x)) + E G (X.erase x) Y :=
  (Finset.add_sum_erase X _ hx).symm

lemma E_erase_right (X Y : Finset V) (y : V) :
    E G X Y ≤ E G X (Y.erase y) + #(X.filter (fun x => G.Adj x y)) := by
  unfold E
  rw [show #(X.filter fun x => G.Adj x y) = ∑ x ∈ X, if G.Adj x y then 1 else 0 from
    Finset.card_filter _ _, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.filter_erase]
  split_ifs with h
  · have := Finset.pred_card_le_card_erase (s := Y.filter (G.Adj x)) (a := y)
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h])]
    simp

lemma path_aux (u w : V) (huw : u ≠ w) : ∀ k, ∀ X Y : Finset V, #X + #Y = k →
    7 * (#X + #Y) < E G X Y →
    ∃ x1 y1 x2 y2 x3 y3, x1 ∈ X ∧ x2 ∈ X ∧ x3 ∈ X ∧ y1 ∈ Y ∧ y2 ∈ Y ∧ y3 ∈ Y ∧
      [y3, x3, y2, x2, y1, x1, u, w].Nodup ∧
      G.Adj x1 y1 ∧ G.Adj y1 x2 ∧ G.Adj x2 y2 ∧ G.Adj y2 x3 ∧ G.Adj x3 y3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X Y hk hE
  by_cases hX : ∃ x ∈ X, #(Y.filter (G.Adj x)) ≤ 7
  · obtain ⟨x, hx, hdx⟩ := hX
    have h1 := E_erase_left G X Y hx
    have h2 : #(X.erase x) = #X - 1 := card_erase_of_mem hx
    have h3 : 0 < #X := card_pos.2 ⟨x, hx⟩
    obtain ⟨x1, y1, x2, y2, x3, y3, m1, m2, m3, rest⟩ :=
      ih (#(X.erase x) + #Y) (by omega) (X.erase x) Y rfl (by omega)
    exact ⟨x1, y1, x2, y2, x3, y3, mem_of_mem_erase m1, mem_of_mem_erase m2,
      mem_of_mem_erase m3, rest⟩
  by_cases hY : ∃ y ∈ Y, #(X.filter (fun x => G.Adj x y)) ≤ 7
  · obtain ⟨y, hy, hdy⟩ := hY
    have h1 := E_erase_right G X Y y
    have h2 : #(Y.erase y) = #Y - 1 := card_erase_of_mem hy
    have h3 : 0 < #Y := card_pos.2 ⟨y, hy⟩
    obtain ⟨x1, y1, x2, y2, x3, y3, m1, m2, m3, n1, n2, n3, rest⟩ :=
      ih (#X + #(Y.erase y)) (by omega) X (Y.erase y) rfl (by omega)
    exact ⟨x1, y1, x2, y2, x3, y3, m1, m2, m3, mem_of_mem_erase n1, mem_of_mem_erase n2,
      mem_of_mem_erase n3, rest⟩
  push Not at hX hY
  have hpos : 0 < E G X Y := by omega
  obtain ⟨x0, hx0, hx0'⟩ : ∃ x ∈ X, 0 < #(Y.filter (G.Adj x)) := by
    by_contra hc
    push Not at hc
    have : E G X Y = 0 := Finset.sum_eq_zero fun x hx => by have := hc x hx; omega
    omega
  obtain ⟨y0, hy0⟩ := card_pos.1 hx0'
  rw [mem_filter] at hy0
  obtain ⟨x1, hx1, n1⟩ := exists_not_mem_list (X.filter (fun x => G.Adj x y0)) [u, w]
    (by have := hY y0 hy0.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hx1
  obtain ⟨y1, hy1, n2⟩ := exists_not_mem_list (Y.filter (G.Adj x1)) [x1, u, w]
    (by have := hX x1 hx1.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hy1
  obtain ⟨x2, hx2, n3⟩ := exists_not_mem_list (X.filter (fun x => G.Adj x y1)) [y1, x1, u, w]
    (by have := hY y1 hy1.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hx2
  obtain ⟨y2, hy2, n4⟩ := exists_not_mem_list (Y.filter (G.Adj x2)) [x2, y1, x1, u, w]
    (by have := hX x2 hx2.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hy2
  obtain ⟨x3, hx3, n5⟩ := exists_not_mem_list (X.filter (fun x => G.Adj x y2))
    [y2, x2, y1, x1, u, w]
    (by have := hY y2 hy2.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hx3
  obtain ⟨y3, hy3, n6⟩ := exists_not_mem_list (Y.filter (G.Adj x3)) [x3, y2, x2, y1, x1, u, w]
    (by have := hX x3 hx3.1; simp only [List.length_cons, List.length_nil]; omega)
  rw [mem_filter] at hy3
  have nd0 : [u, w].Nodup := by simp [huw]
  exact ⟨x1, y1, x2, y2, x3, y3, hx1.1, hx2.1, hx3.1, hy1.1, hy2.1, hy3.1,
    List.nodup_cons.2 ⟨n6, List.nodup_cons.2 ⟨n5, List.nodup_cons.2 ⟨n4,
      List.nodup_cons.2 ⟨n3, List.nodup_cons.2 ⟨n2, List.nodup_cons.2 ⟨n1, nd0⟩⟩⟩⟩⟩⟩,
    hy1.2, hx2.2.symm, hy2.2, hx3.2.symm, hy3.2⟩

/-- Indicator of a walk `p.1 - q.1 - q.2 - p.2` with distinct ends. -/
def phi (p q : V × V) : ℕ :=
  if p.1 ≠ p.2 ∧ G.Adj p.1 q.1 ∧ G.Adj q.1 q.2 ∧ G.Adj p.2 q.2 then 1 else 0

theorem config_of_minDeg (S : Finset V) (δ : ℕ)
    (hδ : ∀ v ∈ S, δ ≤ #(S.filter (G.Adj v))) (hS : S.Nonempty) (hbig : 14 * #S < δ * (δ - 1)) :
    ∃ u w x1 y1 x2 y2 x3 y3, Config G u w x1 y1 x2 y2 x3 y3 := by
  by_contra hno
  set d : V → ℕ := fun v => #(S.filter (G.Adj v)) with hd
  set D : ℕ := ∑ v ∈ S, d v with hD
  -- upper bound on each fibre over the ends
  have hup : ∀ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S, phi G p q ≤ 7 * (d p.1 + d p.2) := by
    rintro ⟨u, w⟩ -
    by_cases huw : u = w
    · have : ∑ q ∈ S ×ˢ S, phi G (u, w) q = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [phi, huw]
      omega
    · by_contra hlt
      push Not at hlt
      have hE : ∑ q ∈ S ×ˢ S, phi G (u, w) q = E G (S.filter (G.Adj u)) (S.filter (G.Adj w)) := by
        rw [E_eq_card]
        simp only [phi]
        rw [← Finset.card_filter]
        congr 1
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product]
        tauto
      rw [hE] at hlt
      obtain ⟨x1, y1, x2, y2, x3, y3, m1, m2, m3, n1, n2, n3, hnd, c1, c2, c3, c4, c5⟩ :=
        path_aux G u w huw _ _ _ rfl hlt
      rw [mem_filter] at m1 m2 m3 n1 n2 n3
      exact hno ⟨u, w, x1, y1, x2, y2, x3, y3, hnd, m1.2, m2.2, m3.2, n1.2, n2.2, n3.2,
        c1, c2, c3, c4, c5⟩
  -- lower bound on each fibre over the middle edge
  have hlow : ∀ q ∈ S ×ˢ S, (if G.Adj q.1 q.2 then δ * (δ - 1) else 0) ≤
      ∑ p ∈ S ×ˢ S, phi G p q := by
    rintro ⟨x, y⟩ hq
    rw [mem_product] at hq
    split_ifs with hxy
    swap
    · exact Nat.zero_le _
    have h1 : ∑ p ∈ S ×ˢ S, phi G p (x, y) =
        #(((S.filter (G.Adj x)) ×ˢ (S.filter (G.Adj y))).filter (fun p => p.1 ≠ p.2)) := by
      simp only [phi]
      rw [← Finset.card_filter]
      congr 1
      ext ⟨u, w⟩
      simp only [mem_filter, mem_product, G.adj_comm u x, G.adj_comm w y]
      tauto
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (S.filter (G.Adj x)) ×ˢ (S.filter (G.Adj y))) (fun p => p.1 ≠ p.2)
    rw [Finset.card_product] at h2
    have h3 : #(((S.filter (G.Adj x)) ×ˢ (S.filter (G.Adj y))).filter (fun p => ¬ p.1 ≠ p.2)) ≤
        #(S.filter (G.Adj x)) := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp
        simpa using hp.1.1
      · rintro ⟨p1, p2⟩ hp ⟨p1', p2'⟩ hp' h
        simp only [coe_filter, mem_product, Set.mem_setOf_eq, not_not] at hp hp'
        simp only at h
        obtain ⟨-, rfl⟩ := hp
        obtain ⟨-, rfl⟩ := hp'
        rw [h]
    have h4 := hδ x hq.1
    have h5 := hδ y hq.2
    have h6 : δ * (δ - 1) ≤ #(S.filter (G.Adj x)) * (#(S.filter (G.Adj y)) - 1) :=
      Nat.mul_le_mul h4 (by omega)
    have h7 : #(S.filter (G.Adj x)) * (#(S.filter (G.Adj y)) - 1) =
        #(S.filter (G.Adj x)) * #(S.filter (G.Adj y)) - #(S.filter (G.Adj x)) := Nat.mul_sub_one _ _
    omega
  have hsum1 : ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S, phi G p q ≤ 14 * #S * D := by
    refine (Finset.sum_le_sum hup).trans (le_of_eq ?_)
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [← hD]
    ring
  have hsum2 : D * (δ * (δ - 1)) ≤ ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S, phi G p q := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hlow)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← E_eq_card]
    rfl
  obtain ⟨v, hv⟩ := hS
  have hδ2 : 2 ≤ δ := by
    by_contra h
    have : δ * (δ - 1) = 0 := by
      have : δ = 0 ∨ δ = 1 := by omega
      rcases this with rfl | rfl <;> simp
    omega
  have hDpos : 0 < D := by
    have h1 : d v ≤ D := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hv
    have h2 := hδ v hv
    simp only [hd] at h1
    omega
  have : D * (δ * (δ - 1)) ≤ D * (14 * #S) := by
    calc D * (δ * (δ - 1)) ≤ 14 * #S * D := hsum2.trans hsum1
      _ = D * (14 * #S) := by ring
  have := Nat.le_of_mul_le_mul_left this hDpos
  omega

theorem exists_minDeg_subset (t : ℕ) (ht : 0 < t) : ∀ k, ∀ S : Finset V, #S = k → S.Nonempty →
    2 * t * #S ≤ E G S S →
    ∃ S' : Finset V, S' ⊆ S ∧ S'.Nonempty ∧ ∀ v ∈ S', t ≤ #(S'.filter (G.Adj v)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS hE
  by_cases hall : ∀ v ∈ S, t ≤ #(S.filter (G.Adj v))
  · exact ⟨S, Subset.rfl, hS, hall⟩
  push Not at hall
  obtain ⟨v, hv, hdv⟩ := hall
  have h1 := E_erase_left G S S hv
  have h2 := E_erase_right G (S.erase v) S v
  have h3 : #((S.erase v).filter (fun x => G.Adj x v)) ≤ #(S.filter (G.Adj v)) := by
    apply Finset.card_le_card
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_of_mem_erase hx.1, hx.2.symm⟩
  have h4 : #(S.erase v) = #S - 1 := card_erase_of_mem hv
  have h5 : 0 < #S := card_pos.2 hS
  obtain ⟨c, hc⟩ : ∃ c, #S = c + 1 := ⟨#S - 1, by omega⟩
  have h6 : 2 * t * #S = 2 * t * c + 2 * t := by rw [hc]; ring
  have h7 : 2 * t * #(S.erase v) = 2 * t * c := by rw [h4, hc]; simp
  have hne : (S.erase v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have h0 : E G (S.erase v) S = 0 := by rw [hem]; simp [E]
    rw [hem] at h4
    simp only [Finset.card_empty] at h4
    have : c = 0 := by omega
    subst this
    simp only [Nat.zero_add] at hc
    rw [hc, mul_one] at hE
    omega
  obtain ⟨S', hS', hne', hdeg⟩ := ih (#(S.erase v)) (by omega) (S.erase v) rfl hne (by omega)
  exact ⟨S', hS'.trans (erase_subset _ _), hne', hdeg⟩

theorem card_edgeFinset_le_of_free (a b : Fin 3 → Bool) (hab : (hypercube 3).Adj a b) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : ((hypercube 3).deleteEdges {s(a, b)}).Free G) :
    #G.edgeFinset ≤ 5 * (Nat.sqrt n + 1) * n := by
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hlt
    exact hlt (Subsingleton.elim _ _)
  have hE : E G univ univ = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have huniv : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨S, -, hSne, hdeg⟩ := exists_minDeg_subset G (5 * (Nat.sqrt n + 1)) (by positivity) _
    univ rfl huniv (by rw [hE, Finset.card_univ, Fintype.card_fin]; nlinarith)
  have hS : #S ≤ n := by simpa using Finset.card_le_univ S
  have hs := Nat.lt_succ_sqrt' n
  obtain ⟨u, w, x1, y1, x2, y2, x3, y3, hc⟩ := config_of_minDeg G S _ hdeg hSne (by
    have : 5 * (Nat.sqrt n + 1) - 1 = 5 * Nat.sqrt n + 4 := by omega
    rw [this]
    rw [Nat.succ_eq_add_one] at hs
    nlinarith)
  exact hfree (isContained_of_config G hc a b hab)

end Erdos576CubeMinusEdge
