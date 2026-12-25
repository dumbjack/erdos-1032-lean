module

public import Erdos1032.Defs
public import Erdos1032.SparseCert
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith


@[expose] public section

/-!
# Disproof of Erdős Problem #1032 (JSP-000858)

We prove `theorem not_erdos_1032 : ¬ erdos_1032_stmt`, formalizing the elementary proof
of Ethan Yang (October 24, 2026) that every 4-critical graph on `n` vertices has
minimum degree `o(n)`.
-/

namespace Erdos1032

open Filter
open scoped Classical

/-- A graph with chromatic number `4` admits no `Fin 3`-coloring. -/
theorem isEmpty_coloring_three_of_chromaticNumber_eq_four {V : Type*}
    {G : SimpleGraph V} (hchi : G.chromaticNumber = 4) :
    IsEmpty (G.Coloring (Fin 3)) := by
  refine ⟨fun col => ?_⟩
  have hcol : G.Colorable 3 := ⟨col⟩
  have hle : G.chromaticNumber ≤ (3 : ℕ) := hcol.chromaticNumber_le
  rw [hchi] at hle
  have : (4 : ℕ) ≤ 3 := Nat.cast_le.mp hle
  omega

/-- In a 4-edge-critical finite graph, every non-3-colorable edge subset must contain
all edges of `G`. -/
theorem edgeFinset_le_of_isKCritical_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcrit : IsKCritical G 4)
    {E : Finset (Sym2 V)} (hEsub : E ⊆ G.edgeFinset)
    (hunsat : ¬ ∃ c : V → Fin 3, ProperOn E c) :
    G.edgeFinset.card ≤ E.card := by
  have hsub : G.edgeFinset ⊆ E := by
    intro e he
    by_contra he_not
    have he_set : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    have hce : G.IsCriticalEdge e := hcrit.2 e he_set
    have hlt : (G.deleteEdges {e}).chromaticNumber < (4 : ℕ) := by
      rw [← hcrit.1.1]
      exact hce
    have hle : (G.deleteEdges {e}).chromaticNumber ≤ (3 : ℕ) := by
      cases hval : (G.deleteEdges {e}).chromaticNumber with
      | top =>
        rw [hval] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
      | coe m =>
        rw [hval] at hlt
        have hm : m < 4 := Nat.cast_lt.mp hlt
        exact Nat.cast_le.mpr (by omega)
    have hcol : (G.deleteEdges {e}).Colorable 3 :=
      (SimpleGraph.chromaticNumber_le_iff_colorable).mp hle
    rcases hcol with ⟨col⟩
    apply hunsat
    refine ⟨col, fun u v huv => ?_⟩
    have hadjG : G.Adj u v := G.mem_edgeFinset.mp (hEsub huv)
    have hne_e : s(u, v) ≠ e := fun heq => he_not (heq ▸ huv)
    have hadjDel : (G.deleteEdges {e}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hadjG, by simpa using hne_e⟩
    exact col.valid hadjDel
  exact Finset.card_le_card hsub

/-- **Main Theorem (Disproof of Erdős Problem #1032 / JSP-000858)**:
No constant `c > 0` admits infinitely many 4-critical graphs `G` on `n` vertices with
`G.minDegree ≥ c * n`. -/
theorem not_erdos_1032 : ¬ erdos_1032_stmt := by
  rintro ⟨c, hc_pos, hfreq⟩
  -- Choose `b : ℕ` with `6 / c < b`, so `6 < b * c`.
  rcases exists_nat_gt (6 / c) with ⟨b, hb⟩
  have h6_lt_bc : (6 : ℝ) < (b : ℝ) * c := by
    have := (div_lt_iff₀ hc_pos).mp hb
    linarith
  -- Choose threshold `N : ℕ` larger than both `2 / c` and `14 * T b / c`.
  rcases exists_nat_gt (max (2 / c) (14 * (T b : ℝ) / c)) with ⟨N, hN⟩
  have hN1 : 2 / c < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 14 * (T b : ℝ) / c < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  -- Extract an `n ≥ max N 1` witnessing a 4-critical graph `G` with `c * n ≤ G.minDegree`.
  rw [Filter.frequently_atTop] at hfreq
  rcases hfreq (max N 1) with ⟨n, hn_ge, G, hcrit, hmindeg_real⟩
  have hn_pos : 1 ≤ n := le_trans (le_max_right N 1) hn_ge
  have hn_ge_N : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hn_ge)
  have hcn_gt2 : (2 : ℝ) < c * (n : ℝ) := by
    have h2 : (2 : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN1
    nlinarith
  have hcn_gt14 : 14 * (T b : ℝ) < c * (n : ℝ) := by
    have h14 : 14 * (T b : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN2
    nlinarith
  -- Show `d = G.minDegree ≥ 2`.
  let d := G.minDegree
  have hd_ge2 : 2 ≤ d := by
    have hlt : (2 : ℝ) < (d : ℝ) := lt_of_lt_of_le hcn_gt2 hmindeg_real
    have hnat : (2 : ℕ) < d := by exact_mod_cast hlt
    omega
  -- Show `2 * n < b * (d / 2)`.
  have h2n_lt : 2 * n < b * (d / 2) := by
    -- Since `d ≥ 2`, `d ≤ 3 * (d / 2)`.
    have hd_le_3k : d ≤ 3 * (d / 2) := by omega
    have h6n_lt_bd : (6 : ℝ) * (n : ℝ) < (b : ℝ) * (d : ℝ) := by
      have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have h1 : (6 : ℝ) * (n : ℝ) < (b : ℝ) * (c * (n : ℝ)) := by nlinarith
      have h2 : (b : ℝ) * (c * (n : ℝ)) ≤ (b : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hmindeg_real hb_nonneg
      linarith
    have h6n_nat : 6 * n < b * d := by exact_mod_cast h6n_lt_bd
    have hbd_le : b * d ≤ b * (3 * (d / 2)) := Nat.mul_le_mul_left b hd_le_3k
    have hassoc : b * (3 * (d / 2)) = 3 * (b * (d / 2)) := by ring
    omega
  -- Apply Theorem 2.1 (`sparse_obstruction_of_non3colorable`) to `G`.
  have hmin : ∀ v : Fin n, d ≤ (G.neighborFinset v).card := by
    intro v
    rw [G.card_neighborFinset_eq_degree]
    exact G.minDegree_le_degree v
  have hno3 : IsEmpty (G.Coloring (Fin 3)) :=
    isEmpty_coloring_three_of_chromaticNumber_eq_four hcrit.1.1
  have h2card : 2 * Fintype.card (Fin n) < b * (d / 2) := by simpa using h2n_lt
  rcases sparse_obstruction_of_non3colorable G d b hd_ge2 hmin hno3 h2card with
    ⟨E, hEsub, hEcard, hEunsat⟩
  -- By 4-edge-criticality, `G.edgeFinset.card ≤ E.card ≤ 7 * n * T b`.
  have hedge_le : G.edgeFinset.card ≤ 7 * n * T b := by
    have h1 := edgeFinset_le_of_isKCritical_four hcrit hEsub hEunsat
    simpa using le_trans h1 hEcard
  -- By the handshake lemma, `n * d ≤ 2 * G.edgeFinset.card ≤ 14 * n * T b`.
  have hhand : n * d ≤ 2 * G.edgeFinset.card := by
    calc n * d = ∑ _v : Fin n, d := by simp [Finset.sum_const]
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum (fun v _ => G.minDegree_le_degree v)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hd_le_14 : d ≤ 14 * T b := by
    have hmul : n * d ≤ n * (14 * T b) := by
      have : 2 * (7 * n * T b) = n * (14 * T b) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hd_real_le : (d : ℝ) ≤ 14 * (T b : ℝ) := by exact_mod_cast hd_le_14
  linarith

#print axioms not_erdos_1032

end Erdos1032
