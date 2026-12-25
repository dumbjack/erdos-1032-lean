module

public import Erdos1032.TwoSat
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring


@[expose] public section

/-!
# Sparse 3-Coloring Obstructions for High Minimum Degree Graphs
(Lemmas 4.1 & 5.1 of Ethan Yang, 2026)

Given a finite non-3-colorable graph `G` with minimum degree `≥ d ≥ 2` and `k = d / 2 ≥ 1`,
we prove that for any `b : ℕ` with `2 * |V| < b * k`, there exists an edge subset
`E ⊆ G.edgeFinset` with `E.card ≤ 7 * |V| * T b` (where `T 0 = 0`, `T (b+1) = 1 + 4 * T b`)
that admits no proper 3-coloring.
-/

namespace Erdos1032

open scoped Classical
open Finset

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A partial 3-coloring of `V`. -/
abbrev State (V : Type*) := V → Option (Fin 3)

/-- Total 3-coloring `c` extends partial coloring `ρ`. -/
def Extends (ρ : State V) (c : V → Fin 3) : Prop :=
  ∀ v a, ρ v = some a → c v = a

/-- Total 3-coloring `c` is proper on edge set `E`. -/
def ProperOn (E : Finset (Sym2 V)) (c : V → Fin 3) : Prop :=
  ∀ u v, s(u, v) ∈ E → c u ≠ c v

/-- Available colors for vertex `v` under partial coloring `ρ` in graph `G`. -/
noncomputable def dom (G : SimpleGraph V) (ρ : State V) (v : V) : Finset (Fin 3) :=
  match ρ v with
  | some a => {a}
  | none => Finset.univ.filter (fun a => ∀ u, G.Adj u v → ρ u ≠ some a)

/-- Potential `r(ρ) = ∑ v, (|dom_ρ(v)| - 1)` (in `ℕ`, `0 - 1 = 0`). -/
noncomputable def pot (G : SimpleGraph V) (ρ : State V) : ℕ :=
  ∑ v : V, ((dom G ρ v).card - 1)

/-- `ρ₂` refines `ρ₁` if every vertex assigned in `ρ₁` keeps the same color in `ρ₂`. -/
def Refines (ρ₁ ρ₂ : State V) : Prop :=
  ∀ v a, ρ₁ v = some a → ρ₂ v = some a

theorem Refines.refl (ρ : State V) : Refines ρ ρ := fun _ _ h => h

theorem Refines.trans {ρ₁ ρ₂ ρ₃ : State V} (h12 : Refines ρ₁ ρ₂) (h23 : Refines ρ₂ ρ₃) :
    Refines ρ₁ ρ₃ := fun v a h => h23 v a (h12 v a h)

theorem dom_subset_of_refines (G : SimpleGraph V) {ρ₁ ρ₂ : State V}
    (h : Refines ρ₁ ρ₂) (v : V)
    (hcons : ∀ u a, G.Adj u v → ρ₁ u = some a → ρ₂ v ≠ some a) :
    dom G ρ₂ v ⊆ dom G ρ₁ v := by
  intro a ha
  unfold dom at ha ⊢
  cases h1 : ρ₁ v with
  | some b =>
    have h2 : ρ₂ v = some b := h v b h1
    rw [h2] at ha
    exact ha
  | none =>
    cases h2 : ρ₂ v with
    | some b =>
      rw [h2] at ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun u hadj hu => hcons u a hadj hu h2⟩
    | none =>
      rw [h2] at ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, fun u hadj hu => ha.2 u hadj (h u a hu)⟩

theorem pot_le_of_dom_subset (G : SimpleGraph V) {ρ₁ ρ₂ : State V}
    (h : ∀ v, dom G ρ₂ v ⊆ dom G ρ₁ v) :
    pot G ρ₂ ≤ pot G ρ₁ := by
  unfold pot
  exact Finset.sum_le_sum (fun v _ => Nat.sub_le_sub_right (Finset.card_le_card (h v)) 1)

/-- Setting an unassigned vertex `v` to color `a` in `ρ`. -/
def setColor (ρ : State V) (v : V) (a : Fin 3) : State V :=
  Function.update ρ v (some a)

theorem refines_setColor {ρ : State V} {v : V} (hv : ρ v = none) (a : Fin 3) :
    Refines ρ (setColor ρ v a) := by
  intro u b hu
  by_cases huv : u = v
  · subst huv; rw [hv] at hu; cases hu
  · simp [setColor, Function.update, huv, hu]

theorem extends_setColor {ρ : State V} {c : V → Fin 3} {v : V} {a : Fin 3}
    (hExt : Extends ρ c) (hcv : c v = a) : Extends (setColor ρ v a) c := by
  intro u b hu
  by_cases huv : u = v
  · subst huv
    simp [setColor, Function.update] at hu
    rw [← hu, hcv]
  · simp [setColor, Function.update, huv] at hu
    exact hExt u b hu

theorem pot_empty (G : SimpleGraph V) :
    pot G (fun _ => none) = 2 * Fintype.card V := by
  unfold pot dom
  simp [Finset.sum_const, Nat.mul_comm]

theorem properOn_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) {c : V → Fin 3}
    (hc : ProperOn E₂ c) : ProperOn E₁ c :=
  fun u v huv => hc u v (h huv)

/-- Number of unassigned vertices in `ρ`. -/
noncomputable def unassignedCount (ρ : State V) : ℕ :=
  (Finset.univ.filter (fun v => ρ v = none)).card

theorem unassignedCount_setColor_lt {ρ : State V} {v : V} (hv : ρ v = none) (a : Fin 3) :
    unassignedCount (setColor ρ v a) < unassignedCount ρ := by
  unfold unassignedCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases huv : u = v
    · subst huv; simp [setColor, Function.update] at hu
    · simpa [setColor, Function.update, huv] using hu.2
  · intro heq
    have hmem : v ∈ Finset.univ.filter (fun u => ρ u = none) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [← heq, Finset.mem_filter] at hmem
    simp [setColor, Function.update] at hmem

/-- **Step 1 (Singleton propagation)**:
Starting from any state `ρ`, greedily force all unassigned vertices with `|dom| ≤ 1`.
Either we find a small contradictory edge set `E` (`|E| ≤ 2n + 1`), or we reach a
refinement `σ` with `pot G σ ≤ pot G ρ`, `E_force.card ≤ 2n`, no monochromatic edge in `σ`,
and every unassigned vertex having `|dom G σ v| ≥ 2`. -/
theorem singleton_propagate (G : SimpleGraph V) (ρ : State V) :
    (∃ E ⊆ G.edgeFinset, E.card ≤ 2 * Fintype.card V + 1 ∧
      ¬ ∃ c, Extends ρ c ∧ ProperOn E c) ∨
    (∃ (σ : State V) (E_force : Finset (Sym2 V)),
      E_force ⊆ G.edgeFinset ∧
      E_force.card ≤ 2 * Fintype.card V ∧
      pot G σ ≤ pot G ρ ∧
      (∀ c, Extends ρ c → ProperOn E_force c → Extends σ c) ∧
      (∀ u v a, G.Adj u v → σ u = some a → σ v ≠ some a) ∧
      (∀ v, σ v = none → 2 ≤ (dom G σ v).card)) := by
  -- Helper: check if a state `σ` already has a monochromatic edge.
  have check_mono : ∀ (σ : State V) (E : Finset (Sym2 V)),
      E ⊆ G.edgeFinset → E.card ≤ 2 * Fintype.card V →
      (∀ c, Extends ρ c → ProperOn E c → Extends σ c) →
      (∃ u v a, G.Adj u v ∧ σ u = some a ∧ σ v = some a) →
      ∃ E' ⊆ G.edgeFinset, E'.card ≤ 2 * Fintype.card V + 1 ∧
        ¬ ∃ c, Extends ρ c ∧ ProperOn E' c := by
    rintro σ E hEsub hEcard hExt ⟨u, v, a, hadj, hu, hv⟩
    refine ⟨insert s(u, v) E, Finset.insert_subset (G.mem_edgeFinset.mpr hadj) hEsub, ?_, ?_⟩
    · have := Finset.card_insert_le s(u, v) E; omega
    · rintro ⟨c, hcρ, hcE⟩
      have hcσ : Extends σ c := hExt c hcρ (properOn_mono (Finset.subset_insert _ _) hcE)
      have hcu : c u = a := hcσ u a hu
      have hcv : c v = a := hcσ v a hv
      exact hcE u v (Finset.mem_insert_self _ _) (by rw [hcu, hcv])
  -- Induction on `k ≥ unassignedCount σ`, maintaining invariant
  -- `E.card + 2 * unassignedCount σ ≤ 2 * Fintype.card V`.
  suffices h : ∀ k (σ : State V) (E : Finset (Sym2 V)),
      unassignedCount σ ≤ k →
      E ⊆ G.edgeFinset →
      E.card + 2 * unassignedCount σ ≤ 2 * Fintype.card V →
      pot G σ ≤ pot G ρ →
      (∀ c, Extends ρ c → ProperOn E c → Extends σ c) →
      (∃ E' ⊆ G.edgeFinset, E'.card ≤ 2 * Fintype.card V + 1 ∧
        ¬ ∃ c, Extends ρ c ∧ ProperOn E' c) ∨
      (∃ (σ' : State V) (E' : Finset (Sym2 V)),
        E' ⊆ G.edgeFinset ∧
        E'.card ≤ 2 * Fintype.card V ∧
        pot G σ' ≤ pot G ρ ∧
        (∀ c, Extends ρ c → ProperOn E' c → Extends σ' c) ∧
        (∀ u v a, G.Adj u v → σ' u = some a → σ' v ≠ some a) ∧
        (∀ v, σ' v = none → 2 ≤ (dom G σ' v).card)) by
    exact h (unassignedCount ρ) ρ ∅ le_rfl (Finset.empty_subset _)
      (by
        have hle : unassignedCount ρ ≤ Fintype.card V := Finset.card_le_univ _
        simp only [Finset.card_empty, zero_add]
        omega)
      le_rfl (fun _ hc _ => hc)
  intro k
  induction k with
  | zero =>
    intro σ E hk hEsub hEcard hpot hExt
    have hnone : ∀ v, σ v ≠ none := by
      intro v hv
      have hpos : 0 < unassignedCount σ :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      omega
    by_cases hmono : ∃ u v a, G.Adj u v ∧ σ u = some a ∧ σ v = some a
    · exact Or.inl (check_mono σ E hEsub (by omega) hExt hmono)
    · push Not at hmono
      exact Or.inr ⟨σ, E, hEsub, by omega, hpot, hExt, hmono, fun v hv => absurd hv (hnone v)⟩
  | succ k ih =>
    intro σ E hk hEsub hEcard hpot hExt
    by_cases hmono : ∃ u v a, G.Adj u v ∧ σ u = some a ∧ σ v = some a
    · exact Or.inl (check_mono σ E hEsub (by omega) hExt hmono)
    push Not at hmono
    by_cases hsmall : ∃ v, σ v = none ∧ (dom G σ v).card ≤ 1
    · rcases hsmall with ⟨v, hv, hcard⟩
      have hv_pos : 1 ≤ unassignedCount σ :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      -- Every color `a ∉ dom G σ v` has a neighbor `u` with `σ u = some a`.
      have hne_dom : ∀ a : Fin 3, a ∉ dom G σ v → ∃ u, G.Adj u v ∧ σ u = some a := by
        intro a ha
        unfold dom at ha
        rw [hv] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at ha
        rcases ha with ⟨u, h1, h2⟩
        exact ⟨u, h1, h2⟩
      by_cases hempty : (dom G σ v).card = 0
      · -- All 3 colors are blocked by neighbors of `v`: add ≤ 3 edges and get a contradiction!
        have hex : ∀ a : Fin 3, ∃ u, G.Adj u v ∧ σ u = some a := by
          intro a
          apply hne_dom a
          rw [Finset.card_eq_zero.mp hempty]
          simp
        choose nbr hnbr_adj hnbr_col using hex
        let E_add : Finset (Sym2 V) := Finset.univ.image (fun a : Fin 3 => s(nbr a, v))
        let E' : Finset (Sym2 V) := E ∪ E_add
        left
        refine ⟨E', Finset.union_subset hEsub ?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨a, _, rfl⟩
          exact G.mem_edgeFinset.mpr (hnbr_adj a)
        · have hadd : E_add.card ≤ 3 := by
            calc E_add.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
              _ = 3 := by decide
          have hunion := Finset.card_union_le E E_add
          dsimp only [E']
          omega
        · rintro ⟨c, hcρ, hcE'⟩
          have hcσ : Extends σ c := hExt c hcρ (properOn_mono Finset.subset_union_left hcE')
          let a := c v
          have hcnbr : c (nbr a) = a := hcσ (nbr a) a (hnbr_col a)
          have hmem : s(nbr a, v) ∈ E' :=
            Finset.mem_union_right E (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
          exact hcE' (nbr a) v hmem hcnbr
      · -- `(dom G σ v).card = 1`: force `v` to its unique available color `a₀` using ≤ 2 edges!
        have hcard1 : (dom G σ v).card = 1 := by omega
        rcases Finset.card_eq_one.mp hcard1 with ⟨a₀, ha₀⟩
        have hex : ∀ a : Fin 3, a ≠ a₀ → ∃ u, G.Adj u v ∧ σ u = some a := by
          intro a hne
          apply hne_dom a
          rw [ha₀, Finset.mem_singleton]
          exact hne
        let others : Finset (Fin 3) := Finset.univ.erase a₀
        have hothers_card : others.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a₀)]
          simp
        let nbr : Fin 3 → V := fun a =>
          if h : a ≠ a₀ then Classical.choose (hex a h) else v
        let E_add : Finset (Sym2 V) := others.image (fun a => s(nbr a, v))
        let E' : Finset (Sym2 V) := E ∪ E_add
        let σ' : State V := setColor σ v a₀
        have hE'sub : E' ⊆ G.edgeFinset := by
          apply Finset.union_subset hEsub
          intro e he
          rcases Finset.mem_image.mp he with ⟨a, ha, rfl⟩
          have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
          have hadj : G.Adj (nbr a) v := by
            dsimp [nbr]
            rw [dif_pos hne]
            exact (Classical.choose_spec (hex a hne)).1
          exact G.mem_edgeFinset.mpr hadj
        have hE'card : E'.card + 2 * unassignedCount σ' ≤ 2 * Fintype.card V := by
          have hadd : E_add.card ≤ 2 := by
            calc E_add.card ≤ others.card := Finset.card_image_le
              _ = 2 := hothers_card
          have hlt := unassignedCount_setColor_lt hv a₀
          have hunion := Finset.card_union_le E E_add
          dsimp only [E', σ']
          omega
        have hpot' : pot G σ' ≤ pot G ρ := by
          refine le_trans (pot_le_of_dom_subset G ?_) hpot
          intro w
          apply dom_subset_of_refines G (refines_setColor hv a₀) w
          intro u b hadj hu hσ'w
          by_cases hwv : w = v
          · subst hwv
            simp only [setColor, Function.update_self, Option.some.injEq] at hσ'w
            subst hσ'w
            have ha₀_mem : a₀ ∈ dom G σ w := by rw [ha₀]; exact Finset.mem_singleton_self a₀
            unfold dom at ha₀_mem
            rw [hv, Finset.mem_filter] at ha₀_mem
            exact ha₀_mem.2 u hadj hu
          · simp only [setColor, Function.update_of_ne hwv] at hσ'w
            exact hmono u w b hadj hu hσ'w
        have hExt' : ∀ c, Extends ρ c → ProperOn E' c → Extends σ' c := by
          intro c hcρ hcE'
          have hcσ : Extends σ c := hExt c hcρ (properOn_mono Finset.subset_union_left hcE')
          apply extends_setColor hcσ
          by_contra hne
          have hmem_others : c v ∈ others := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          have hmem_E' : s(nbr (c v), v) ∈ E' :=
            Finset.mem_union_right E (Finset.mem_image.mpr ⟨c v, hmem_others, rfl⟩)
          have hcol_nbr : σ (nbr (c v)) = some (c v) := by
            dsimp [nbr]
            rw [dif_pos hne]
            exact (Classical.choose_spec (hex (c v) hne)).2
          have hc_nbr : c (nbr (c v)) = c v := hcσ (nbr (c v)) (c v) hcol_nbr
          exact hcE' (nbr (c v)) v hmem_E' hc_nbr
        have hlt : unassignedCount σ' < unassignedCount σ := unassignedCount_setColor_lt hv a₀
        exact ih σ' E' (by omega) hE'sub hE'card hpot' hExt'
    · push Not at hsmall
      exact Or.inr ⟨σ, E, hEsub, by omega, hpot, hExt, hmono, fun v hv => by have := hsmall v hv; omega⟩

/-- Potential drop when assigning a color `a` to a free vertex `v` (`σ v = none`, `dom G σ v = univ`),
given that `σ` is proper and every unassigned vertex has domain size ≥ 2. -/
theorem pot_setColor_le (G : SimpleGraph V) (σ : State V)
    (hmono : ∀ u v a, G.Adj u v → σ u = some a → σ v ≠ some a)
    (hge2 : ∀ w, σ w = none → 2 ≤ (dom G σ w).card)
    {v : V} (hv : σ v = none) (hv_full : dom G σ v = Finset.univ) (a : Fin 3) :
    pot G (setColor σ v a) +
      ((G.neighborFinset v).filter (fun w => σ w = none ∧ a ∈ dom G σ w)).card ≤
    pot G σ := by
  let σ' := setColor σ v a
  let affected := (G.neighborFinset v).filter (fun w => σ w = none ∧ a ∈ dom G σ w)
  have hsub : ∀ w : V, dom G σ' w ⊆ dom G σ w := by
    intro w
    apply dom_subset_of_refines G (refines_setColor hv a) w
    intro u b hadj hu hσ'w
    by_cases hwv : w = v
    · subst hwv
      have hb_mem : b ∈ dom G σ w := by rw [hv_full]; exact Finset.mem_univ b
      unfold dom at hb_mem
      rw [hv, Finset.mem_filter] at hb_mem
      exact hb_mem.2 u hadj hu
    · simp only [setColor, Function.update_of_ne hwv] at hσ'w
      exact hmono u w b hadj hu hσ'w
  have hterm : ∀ w : V,
      ((dom G σ' w).card - 1) + (if w ∈ affected then 1 else 0) ≤ (dom G σ w).card - 1 := by
    intro w
    by_cases hw : w ∈ affected
    · rw [if_pos hw]
      rcases Finset.mem_filter.mp hw with ⟨hadj_mem, hw_none, ha_dom⟩
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hadj_mem
      have hw_ne : w ≠ v := hadj.ne.symm
      have hσ'w : σ' w = none := by simp [σ', setColor, Function.update_of_ne hw_ne, hw_none]
      have ha_not : a ∉ dom G σ' w := by
        unfold dom
        rw [hσ'w, Finset.mem_filter]
        intro h
        exact h.2 v hadj (by simp [σ', setColor])
      have hssub : dom G σ' w ⊂ dom G σ w :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub w, fun heq => ha_not (heq ▸ ha_dom)⟩
      have hlt : (dom G σ' w).card < (dom G σ w).card := Finset.card_lt_card hssub
      have h2 : 2 ≤ (dom G σ w).card := hge2 w hw_none
      omega
    · rw [if_neg hw]
      exact Nat.sub_le_sub_right (Finset.card_le_card (hsub w)) 1
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hterm w)
  rw [Finset.sum_add_distrib] at hsum
  have hind : (∑ w : V, if w ∈ affected then 1 else 0) = affected.card := by
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp
  rw [hind] at hsum
  exact hsum

/-- Every free vertex `v` (`dom G σ v = univ`, degree `≥ d`) has a default color `a₀`
such that every other color `a ≠ a₀` drops potential by at least `d / 2`. -/
theorem exists_default_color (G : SimpleGraph V) (σ : State V) (d : ℕ)
    (hmono : ∀ u v a, G.Adj u v → σ u = some a → σ v ≠ some a)
    (hge2 : ∀ w, σ w = none → 2 ≤ (dom G σ w).card)
    {v : V} (hv : σ v = none) (hv_full : dom G σ v = Finset.univ)
    (hdeg : d ≤ (G.neighborFinset v).card) :
    ∃ a₀ : Fin 3, ∀ a : Fin 3, a ≠ a₀ → pot G (setColor σ v a) + d / 2 ≤ pot G σ := by
  let N := G.neighborFinset v
  -- Every neighbor `w ∈ N` must be unassigned in `σ` (since `dom G σ v = univ`).
  have hN_none : ∀ w ∈ N, σ w = none := by
    intro w hw
    have hadj : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
    cases hσw : σ w with
    | none => rfl
    | some a =>
      have ha : a ∈ dom G σ v := by rw [hv_full]; exact Finset.mem_univ a
      unfold dom at ha
      rw [hv, Finset.mem_filter] at ha
      exact absurd hσw (ha.2 w hadj)
  let cnt : Fin 3 → ℕ := fun a => (N.filter (fun w => σ w = none ∧ a ∈ dom G σ w)).card
  -- Double counting: `∑ a : Fin 3, cnt a ≥ 2 * N.card`.
  have hdouble : 2 * N.card ≤ ∑ a : Fin 3, cnt a := by
    have hrewrite : (∑ a : Fin 3, cnt a) = ∑ w ∈ N, (dom G σ w).card := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      have hwn : σ w = none := hN_none w hw
      simp only [hwn, true_and]
      rw [← Finset.card_filter]
      congr 1
      ext a
      simp
    rw [hrewrite]
    calc 2 * N.card = ∑ _w ∈ N, 2 := by simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ w ∈ N, (dom G σ w).card := Finset.sum_le_sum (fun w hw => hge2 w (hN_none w hw))
  have hcnt_le : ∀ a : Fin 3, cnt a ≤ N.card := fun a => Finset.card_filter_le _ _
  have hN_ge : d ≤ N.card := hdeg
  -- At most one color `a` can satisfy `cnt a < d / 2`.
  have hatmost1 : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → ¬ (cnt a₁ < d / 2 ∧ cnt a₂ < d / 2) := by
    intro a₁ a₂ hne ⟨h1, h2⟩
    have hsum3 : ∑ a : Fin 3, cnt a = cnt 0 + cnt 1 + cnt 2 := Fin.sum_univ_three cnt
    rw [hsum3] at hdouble
    have h0 := hcnt_le 0
    have h1' := hcnt_le 1
    have h2' := hcnt_le 2
    fin_cases a₁ <;> fin_cases a₂ <;> simp at hne h1 h2 ⊢ <;> omega
  by_cases hex : ∃ a₀ : Fin 3, cnt a₀ < d / 2
  · rcases hex with ⟨a₀, ha₀⟩
    refine ⟨a₀, fun a hne => ?_⟩
    have hge : d / 2 ≤ cnt a := by
      by_contra hlt
      exact hatmost1 a a₀ hne ⟨by omega, ha₀⟩
    exact le_trans (Nat.add_le_add_left hge _) (pot_setColor_le G σ hmono hge2 hv hv_full a)
  · push Not at hex
    refine ⟨0, fun a _ => ?_⟩
    exact le_trans (Nat.add_le_add_left (hex a) _) (pot_setColor_le G σ hmono hge2 hv hv_full a)

/-- **Lemma 4.1 (`local_step`)**:
Given a non-3-colorable graph `G` with minimum degree `≥ d ≥ 2` and any state `ρ`,
there exist `E ⊆ G.edgeFinset` with `E.card ≤ 7 * |V|` and a list `children` of at most 4 states
such that every `ρ' ∈ children` satisfies `pot G ρ' + d / 2 ≤ pot G ρ`, and every proper
3-coloring on `E` extending `ρ` extends some `ρ' ∈ children`. -/
theorem local_step (G : SimpleGraph V) (d : ℕ)
    (hd : 2 ≤ d)
    (hmin : ∀ v : V, d ≤ (G.neighborFinset v).card)
    (hno3 : IsEmpty (G.Coloring (Fin 3)))
    (ρ : State V) :
    ∃ (E : Finset (Sym2 V)) (children : List (State V)),
      E ⊆ G.edgeFinset ∧
      E.card ≤ 7 * Fintype.card V ∧
      children.length ≤ 4 ∧
      (∀ ρ' ∈ children, pot G ρ' + d / 2 ≤ pot G ρ) ∧
      (∀ c : V → Fin 3, Extends ρ c → ProperOn E c → ∃ ρ' ∈ children, Extends ρ' c) := by
  -- Note `Fintype.card V ≥ 1` (in fact `≥ 3`, since `G` is non-3-colorable, hence nonempty!).
  have hcardV : 1 ≤ Fintype.card V := by
    by_contra h0
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact hno3.false (SimpleGraph.Coloring.mk (fun v => hemp.elim v) (fun {v} => hemp.elim v))
  rcases singleton_propagate G ρ with
    ⟨E, hEsub, hEcard, hunsat⟩ |
    ⟨σ, E_force, hEf_sub, hEf_card, hpot_σ, hExt_σ, hmono, hge2⟩
  · -- Early contradiction from singleton propagation.
    refine ⟨E, [], hEsub, by omega, by simp, by simp, ?_⟩
    intro c hcρ hcE
    exact absurd ⟨c, hcρ, hcE⟩ hunsat
  -- Partition unassigned vertices into `R` (`|dom| = 2`) and `F_free` (`|dom| = 3`).
  let R : Finset V := Finset.univ.filter (fun v => σ v = none ∧ (dom G σ v).card = 2)
  let F_free : Finset V := Finset.univ.filter (fun v => σ v = none ∧ (dom G σ v).card = 3)
  have hfree_full : ∀ v ∈ F_free, dom G σ v = Finset.univ := by
    intro v hv
    have hcard3 : (dom G σ v).card = 3 := (Finset.mem_filter.mp hv).2.2
    exact Finset.eq_univ_of_card _ (by simpa using hcard3)
  have hfree_none : ∀ v ∈ F_free, σ v = none := fun v hv => (Finset.mem_filter.mp hv).2.1
  -- Choose default color for every `v ∈ F_free`.
  have hdef_ex : ∀ v : V, ∃ a₀ : Fin 3,
      v ∈ F_free → ∀ a : Fin 3, a ≠ a₀ → pot G (setColor σ v a) + d / 2 ≤ pot G σ := by
    intro v
    by_cases hv : v ∈ F_free
    · rcases exists_default_color G σ d hmono hge2 (hfree_none v hv) (hfree_full v hv) (hmin v) with ⟨a₀, ha₀⟩
      exact ⟨a₀, fun _ => ha₀⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose defColor hdefColor using hdef_ex
  -- Helper: list of the 2 heavy children for a free vertex `w ∈ F_free`.
  let heavyChildren : V → List (State V) := fun w =>
    ((Finset.univ.erase (defColor w)).toList).map (fun a => setColor σ w a)
  have hheavy_len : ∀ w : V, (heavyChildren w).length = 2 := by
    intro w
    simp only [heavyChildren, List.length_map, Finset.length_toList]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hheavy_pot : ∀ w ∈ F_free, ∀ ρ' ∈ heavyChildren w, pot G ρ' + d / 2 ≤ pot G ρ := by
    intro w hw ρ' hρ'
    rcases List.mem_map.mp hρ' with ⟨a, ha, rfl⟩
    have hne : a ≠ defColor w := (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1
    exact le_trans (hdefColor w hw a hne) hpot_σ
  have hheavy_ext : ∀ w (c : V → Fin 3), Extends σ c → c w ≠ defColor w →
      ∃ ρ' ∈ heavyChildren w, Extends ρ' c := by
    intro w c hcσ hne
    refine ⟨setColor σ w (c w), ?_, extends_setColor hcσ rfl⟩
    apply List.mem_map.mpr
    exact ⟨c w, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩), rfl⟩
  -- **Case 1**: There is an edge `u ~ v` inside `F_free` with `defColor u = defColor v`.
  by_cases hfree_edge : ∃ u ∈ F_free, ∃ v ∈ F_free, G.Adj u v ∧ defColor u = defColor v
  · rcases hfree_edge with ⟨u, hu, v, hv, hadj, hcol_eq⟩
    let E := insert s(u, v) E_force
    let children := heavyChildren u ++ heavyChildren v
    refine ⟨E, children, Finset.insert_subset (G.mem_edgeFinset.mpr hadj) hEf_sub, ?_, ?_, ?_, ?_⟩
    · have hins := Finset.card_insert_le s(u, v) E_force; dsimp only [E]; omega
    · simp [children, hheavy_len]
    · intro ρ' hρ'
      rcases List.mem_append.mp hρ' with h1 | h2
      · exact hheavy_pot u hu ρ' h1
      · exact hheavy_pot v hv ρ' h2
    · intro c hcρ hcE
      have hcσ : Extends σ c := hExt_σ c hcρ (properOn_mono (Finset.subset_insert _ _) hcE)
      have hne_uv : c u ≠ c v := hcE u v (Finset.mem_insert_self _ _)
      by_cases hcu : c u = defColor u
      · have hcv : c v ≠ defColor v := by rw [← hcol_eq, ← hcu]; exact hne_uv.symm
        rcases hheavy_ext v c hcσ hcv with ⟨ρ', hρ', hext⟩
        exact ⟨ρ', List.mem_append_right _ hρ', hext⟩
      · rcases hheavy_ext u c hcσ hcu with ⟨ρ', hρ', hext⟩
        exact ⟨ρ', List.mem_append_left _ hρ', hext⟩
  -- **Case 2**: `defColor` is a proper coloring on `F_free`! Build the 2-SAT instance on `R`.
  push Not at hfree_edge
  -- Step 2a: For each `v ∈ R`, pick a witness neighbor `listNbr v` blocking its unique excluded color.
  have hR_ex : ∀ v : V, ∃ u : V, v ∈ R → G.Adj u v ∧ ∃ a : Fin 3, σ u = some a ∧ a ∉ dom G σ v := by
    intro v
    by_cases hv : v ∈ R
    · have hcard2 : (dom G σ v).card = 2 := (Finset.mem_filter.mp hv).2.2
      have hne_univ : dom G σ v ≠ Finset.univ := by
        intro heq; rw [heq] at hcard2; simp at hcard2
      have hex_a : ∃ a : Fin 3, a ∉ dom G σ v := by
        by_contra hall
        push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      rcases hex_a with ⟨a, ha⟩
      have hv_none : σ v = none := (Finset.mem_filter.mp hv).2.1
      unfold dom at ha
      rw [hv_none, Finset.mem_filter] at ha
      simp only [Finset.mem_univ, true_and, not_forall, not_not] at ha
      rcases ha with ⟨u, hadj, hσu⟩
      refine ⟨u, fun _ => ⟨hadj, a, hσu, ?_⟩⟩
      unfold dom; rw [hv_none, Finset.mem_filter]
      intro h; exact h.2 u hadj hσu
    · exact ⟨v, fun h => absurd h hv⟩
  choose listNbr hlistNbr using hR_ex
  let E_list : Finset (Sym2 V) := R.image (fun v => s(listNbr v, v))
  have hElist_sub : E_list ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    exact G.mem_edgeFinset.mpr (hlistNbr v hv).1
  have hElist_card : E_list.card ≤ Fintype.card V :=
    le_trans Finset.card_image_le (Finset.card_le_univ R)
  have hElist_dom : ∀ c : V → Fin 3, Extends σ c → ProperOn E_list c →
      ∀ v ∈ R, c v ∈ dom G σ v := by
    intro c hcσ hcEl v hv
    rcases hlistNbr v hv with ⟨_, a, hσu, ha_not⟩
    have hcu : c (listNbr v) = a := hcσ (listNbr v) a hσu
    have hne : c (listNbr v) ≠ c v := hcEl (listNbr v) v (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    have hcv_ne_a : c v ≠ a := by rw [← hcu]; exact hne.symm
    -- Since `dom G σ v` has size 2 and `a ∉ dom G σ v`, `dom G σ v = univ.erase a`!
    have heq : dom G σ v = Finset.univ.erase a := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxa => ha_not (hxa ▸ hx), Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
        have hcard2 : (dom G σ v).card = 2 := (Finset.mem_filter.mp hv).2.2
        simp [hcard2]
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hcv_ne_a, Finset.mem_univ _⟩
  -- Step 2b: Parameterize the 2-element domain of each `x : {v // v ∈ R}` by `Bool`.
  let RSub := {v : V // v ∈ R}
  have hRSub_card : Fintype.card RSub ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ R
  have hpair_ex : ∀ x : RSub, ∃ p : Fin 3 × Fin 3, p.1 ≠ p.2 ∧ dom G σ x.1 = {p.1, p.2} := by
    intro x
    have hcard2 : (dom G σ x.1).card = 2 := (Finset.mem_filter.mp x.2).2.2
    rcases Finset.card_eq_two.mp hcard2 with ⟨c0, c1, hne, heq⟩
    exact ⟨(c0, c1), hne, heq⟩
  choose colPair hcolPair_ne hcolPair_eq using hpair_ex
  let boolToCol : RSub → Bool → Fin 3 := fun x b => if b then (colPair x).2 else (colPair x).1
  have hboolToCol_mem : ∀ (x : RSub) (b : Bool), boolToCol x b ∈ dom G σ x.1 := by
    intro x b
    rw [hcolPair_eq x]
    cases b <;> simp [boolToCol]
  have hboolToCol_inj : ∀ (x : RSub) {b₁ b₂ : Bool}, boolToCol x b₁ = boolToCol x b₂ → b₁ = b₂ := by
    intro x b₁ b₂ h
    cases b₁ <;> cases b₂ <;> simp [boolToCol] at h ⊢
    · exact absurd h (hcolPair_ne x)
    · exact absurd h.symm (hcolPair_ne x)
  have hcol_to_bool : ∀ (x : RSub) (a : Fin 3), a ∈ dom G σ x.1 → ∃ b : Bool, boolToCol x b = a := by
    intro x a ha
    rw [hcolPair_eq x] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact ⟨false, rfl⟩
    · rw [Finset.mem_singleton.mp ha']
      exact ⟨true, rfl⟩
  -- Step 2c: Build 2-CNF `F` and unit literals `U` on `RSub`.
  let F : Finset (TwoSat.Clause RSub) :=
    Finset.univ.filter (fun cl : TwoSat.Clause RSub =>
      G.Adj cl.1.1.1 cl.2.1.1 ∧
      boolToCol cl.1.1 (!cl.1.2) = boolToCol cl.2.1 (!cl.2.2))
  let U : Finset (TwoSat.Lit RSub) :=
    Finset.univ.filter (fun lit : TwoSat.Lit RSub =>
      ∃ w ∈ F_free, G.Adj lit.1.1 w ∧ boolToCol lit.1 (!lit.2) = defColor w)
  let edgeOfClause : TwoSat.Clause RSub → Sym2 V := fun cl => s(cl.1.1.1, cl.2.1.1)
  have hedgeOfClause_mem : ∀ cl ∈ F, edgeOfClause cl ∈ G.edgeFinset := by
    intro cl hcl
    exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hcl).2.1
  -- Show `F ∧ U` is unsatisfiable (otherwise `G` would be 3-colorable!).
  have hFU_unsat : ¬ ∃ τ : RSub → Bool, TwoSat.Sat F τ ∧ ∀ u ∈ U, u.eval τ := by
    rintro ⟨τ, hFτ, hUτ⟩
    -- Construct a proper 3-coloring of `G`!
    let c : V → Fin 3 := fun v =>
      match σ v with
      | some a => a
      | none =>
        if hR : v ∈ R then boolToCol ⟨v, hR⟩ (τ ⟨v, hR⟩)
        else defColor v
    -- Every `v` with `σ v = none` is in `R` or `F_free`.
    have hnone_cases : ∀ v, σ v = none → v ∈ R ∨ v ∈ F_free := by
      intro v hv
      have h2 := hge2 v hv
      have h3 : (dom G σ v).card ≤ 3 := by
        calc (dom G σ v).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
          _ = 3 := by decide
      have h23 : (dom G σ v).card = 2 ∨ (dom G σ v).card = 3 := by omega
      rcases h23 with h2' | h3'
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h2'⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, h3'⟩)
    -- Every `v` satisfies `c v ∈ dom G σ v`.
    have hc_dom : ∀ v, c v ∈ dom G σ v := by
      intro v
      dsimp only [c]
      cases hσv : σ v with
      | some a =>
        unfold dom; rw [hσv]; exact Finset.mem_singleton_self a
      | none =>
        split_ifs with hR
        · exact hboolToCol_mem ⟨v, hR⟩ (τ ⟨v, hR⟩)
        · have hF : v ∈ F_free := (hnone_cases v hσv).resolve_left hR
          rw [hfree_full v hF]; exact Finset.mem_univ _
    have hvalid : ∀ {u v : V}, G.Adj u v → c u ≠ c v := by
      intro u v hadj
      -- Helper for assigned vs unassigned
      have hassigned : ∀ {x y : V} {a : Fin 3}, G.Adj x y → σ x = some a → σ y = none → c x ≠ c y := by
        intro x y a hxy hσx hσy heq
        have hcx : c x = a := by simp [c, hσx]
        have hcy_dom : c y ∈ dom G σ y := hc_dom y
        unfold dom at hcy_dom
        rw [hσy, Finset.mem_filter] at hcy_dom
        exact hcy_dom.2 x hxy (by rw [← heq, hcx]; exact hσx)
      cases hσu : σ u with
      | some a =>
        cases hσv : σ v with
        | some b =>
          simp only [c, hσu, hσv]
          intro hab; subst hab
          exact hmono u v a hadj hσu hσv
        | none => exact hassigned hadj hσu hσv
      | none =>
        cases hσv : σ v with
        | some b => exact (hassigned hadj.symm hσv hσu).symm
        | none =>
          by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
          · -- Both in `R`
            simp only [c, hσu, hσv, dif_pos huR, dif_pos hvR]
            intro heq
            let xu : RSub := ⟨u, huR⟩
            let xv : RSub := ⟨v, hvR⟩
            let cl : TwoSat.Clause RSub := ((xu, !(τ xu)), (xv, !(τ xv)))
            have hcl : cl ∈ F := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hadj, by simpa [cl] using heq⟩
            rcases hFτ cl hcl with h1 | h2
            · simp [cl, TwoSat.Lit.eval] at h1
            · simp [cl, TwoSat.Lit.eval] at h2
          · -- `u ∈ R, v ∈ F_free`
            have hvF : v ∈ F_free := (hnone_cases v hσv).resolve_left hvR
            simp only [c, hσu, hσv, dif_pos huR, dif_neg hvR]
            intro heq
            let xu : RSub := ⟨u, huR⟩
            let lit : TwoSat.Lit RSub := (xu, !(τ xu))
            have hlit : lit ∈ U := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, v, hvF, hadj, by simpa [lit] using heq⟩
            have heval := hUτ lit hlit
            simp [lit, TwoSat.Lit.eval] at heval
          · -- `u ∈ F_free, v ∈ R`
            have huF : u ∈ F_free := (hnone_cases u hσu).resolve_left huR
            simp only [c, hσu, hσv, dif_neg huR, dif_pos hvR]
            intro heq
            let xv : RSub := ⟨v, hvR⟩
            let lit : TwoSat.Lit RSub := (xv, !(τ xv))
            have hlit : lit ∈ U := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, u, huF, hadj.symm, by simpa [lit] using heq.symm⟩
            have heval := hUτ lit hlit
            simp [lit, TwoSat.Lit.eval] at heval
          · -- Both in `F_free`
            have huF : u ∈ F_free := (hnone_cases u hσu).resolve_left huR
            have hvF : v ∈ F_free := (hnone_cases v hσv).resolve_left hvR
            simp only [c, hσu, hσv, dif_neg huR, dif_neg hvR]
            exact hfree_edge u huF v hvF hadj
    exact hno3.false (SimpleGraph.Coloring.mk c (fun {u v} hadj => hvalid hadj))
  -- Helper: from any proper coloring `c` extending `σ` on `E_list ∪ F'.image edgeOfClause`,
  -- extract `τ : RSub → Bool` satisfying `Sat F' τ` and `boolToCol x (τ x) = c x.1`.
  have extract_τ : ∀ (F' : Finset (TwoSat.Clause RSub)) (c : V → Fin 3),
      F' ⊆ F → Extends σ c → ProperOn E_list c → ProperOn (F'.image edgeOfClause) c →
      ∃ τ : RSub → Bool, TwoSat.Sat F' τ ∧ ∀ x : RSub, boolToCol x (τ x) = c x.1 := by
    intro F' c hF'sub hcσ hcEl hcF'
    have hdom : ∀ x : RSub, ∃ b : Bool, boolToCol x b = c x.1 :=
      fun x => hcol_to_bool x (c x.1) (hElist_dom c hcσ hcEl x.1 x.2)
    choose τ hτ using hdom
    refine ⟨τ, ?_, hτ⟩
    intro cl hcl
    have hclF := hF'sub hcl
    have hcol_eq := (Finset.mem_filter.mp hclF).2.2
    have hne : c cl.1.1.1 ≠ c cl.2.1.1 :=
      hcF' cl.1.1.1 cl.2.1.1 (Finset.mem_image.mpr ⟨cl, hcl, rfl⟩)
    by_contra hboth
    unfold TwoSat.Clause.eval TwoSat.Lit.eval at hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hb1 : τ cl.1.1 = !cl.1.2 := by cases hτ1 : τ cl.1.1 <;> cases hc1 : cl.1.2 <;> simp_all
    have hb2 : τ cl.2.1 = !cl.2.2 := by cases hτ2 : τ cl.2.1 <;> cases hc2 : cl.2.2 <;> simp_all
    apply hne
    rw [← hτ cl.1.1, ← hτ cl.2.1, hb1, hb2]
    exact hcol_eq
  -- Apply Lemma 3.1 (`TwoSat.unsat_core` or `TwoSat.unit_unsat_core`)!
  by_cases hFsat : TwoSat.Satisfiable F
  · -- **Subcase 2B**: `F` is satisfiable, so `unit_unsat_core` gives `u₁, u₂ ∈ U` and `F' ⊆ F` (`|F'| ≤ 2|R|`).
    rcases TwoSat.unit_unsat_core F U hFsat hFU_unsat with ⟨u₁, hu₁, u₂, hu₂, F', hF'sub, hF'card, hcore⟩
    rcases (Finset.mem_filter.mp hu₁).2 with ⟨w₁, hw₁, hadj₁, hcol₁⟩
    rcases (Finset.mem_filter.mp hu₂).2 with ⟨w₂, hw₂, hadj₂, hcol₂⟩
    let E_F' : Finset (Sym2 V) := F'.image edgeOfClause
    let E : Finset (Sym2 V) := E_force ∪ E_list ∪ E_F' ∪ {s(u₁.1.1, w₁), s(u₂.1.1, w₂)}
    let children := heavyChildren w₁ ++ heavyChildren w₂
    refine ⟨E, children, ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.union_subset (Finset.union_subset (Finset.union_subset hEf_sub hElist_sub) ?_) ?_
      · intro e he
        rcases Finset.mem_image.mp he with ⟨cl, hcl, rfl⟩
        exact hedgeOfClause_mem cl (hF'sub hcl)
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact G.mem_edgeFinset.mpr hadj₁
        · exact G.mem_edgeFinset.mpr hadj₂
    · have hEF'_card : E_F'.card ≤ 2 * Fintype.card V := by
        calc E_F'.card ≤ F'.card := Finset.card_image_le
          _ ≤ 2 * Fintype.card RSub := hF'card
          _ ≤ 2 * Fintype.card V := Nat.mul_le_mul_left 2 hRSub_card
      have hpair_card : ({s(u₁.1.1, w₁), s(u₂.1.1, w₂)} : Finset (Sym2 V)).card ≤ 2 :=
        Finset.card_le_two
      have h1 := Finset.card_union_le (E_force ∪ E_list ∪ E_F') {s(u₁.1.1, w₁), s(u₂.1.1, w₂)}
      have h2 := Finset.card_union_le (E_force ∪ E_list) E_F'
      have h3 := Finset.card_union_le E_force E_list
      dsimp only [E]
      omega
    · simp [children, hheavy_len]
    · intro ρ' hρ'
      rcases List.mem_append.mp hρ' with h1 | h2
      · exact hheavy_pot w₁ hw₁ ρ' h1
      · exact hheavy_pot w₂ hw₂ ρ' h2
    · intro c hcρ hcE
      have hcEf : ProperOn E_force c :=
        properOn_mono (fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he))) hcE
      have hcEl : ProperOn E_list c :=
        properOn_mono (fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he))) hcE
      have hcEF' : ProperOn E_F' c :=
        properOn_mono (fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he)) hcE
      have hcσ : Extends σ c := hExt_σ c hcρ hcEf
      rcases extract_τ F' c hF'sub hcσ hcEl hcEF' with ⟨τ, hF'τ, hτ⟩
      by_cases hw1_def : c w₁ = defColor w₁
      · by_cases hw2_def : c w₂ = defColor w₂
        · -- Both `w₁, w₂` take their default colors → `u₁` and `u₂` both hold → contradiction!
          have he1 : c u₁.1.1 ≠ c w₁ :=
            hcE u₁.1.1 w₁ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          have he2 : c u₂.1.1 ≠ c w₂ :=
            hcE u₂.1.1 w₂ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hu1_eval : u₁.eval τ := by
            by_contra hne
            have hb : τ u₁.1 = !u₁.2 := by cases h : τ u₁.1 <;> cases hb2 : u₁.2 <;> simp_all [TwoSat.Lit.eval]
            apply he1
            rw [← hτ u₁.1, hb, hcol₁, hw1_def]
          have hu2_eval : u₂.eval τ := by
            by_contra hne
            have hb : τ u₂.1 = !u₂.2 := by cases h : τ u₂.1 <;> cases hb2 : u₂.2 <;> simp_all [TwoSat.Lit.eval]
            apply he2
            rw [← hτ u₂.1, hb, hcol₂, hw2_def]
          exact absurd ⟨τ, hF'τ, hu1_eval, hu2_eval⟩ hcore
        · rcases hheavy_ext w₂ c hcσ hw2_def with ⟨ρ', hρ', hext⟩
          exact ⟨ρ', List.mem_append_right _ hρ', hext⟩
      · rcases hheavy_ext w₁ c hcσ hw1_def with ⟨ρ', hρ', hext⟩
        exact ⟨ρ', List.mem_append_left _ hρ', hext⟩
  · -- **Subcase 2A**: `F` is unsatisfiable, so `unsat_core` gives `F' ⊆ F` (`|F'| ≤ 4|R|`).
    rcases TwoSat.unsat_core F hFsat with ⟨F', hF'sub, hF'card, hcore⟩
    let E_F' : Finset (Sym2 V) := F'.image edgeOfClause
    let E : Finset (Sym2 V) := E_force ∪ E_list ∪ E_F'
    refine ⟨E, [], ?_, ?_, by simp, by simp, ?_⟩
    · refine Finset.union_subset (Finset.union_subset hEf_sub hElist_sub) ?_
      intro e he
      rcases Finset.mem_image.mp he with ⟨cl, hcl, rfl⟩
      exact hedgeOfClause_mem cl (hF'sub hcl)
    · have hEF'_card : E_F'.card ≤ 4 * Fintype.card V := by
        calc E_F'.card ≤ F'.card := Finset.card_image_le
          _ ≤ 4 * Fintype.card RSub := hF'card
          _ ≤ 4 * Fintype.card V := Nat.mul_le_mul_left 4 hRSub_card
      have h1 := Finset.card_union_le (E_force ∪ E_list) E_F'
      have h2 := Finset.card_union_le E_force E_list
      dsimp only [E]
      omega
    · intro c hcρ hcE
      have hcEf : ProperOn E_force c :=
        properOn_mono (fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he)) hcE
      have hcEl : ProperOn E_list c :=
        properOn_mono (fun e he => Finset.mem_union_left _ (Finset.mem_union_right _ he)) hcE
      have hcEF' : ProperOn E_F' c := properOn_mono Finset.subset_union_right hcE
      have hcσ : Extends σ c := hExt_σ c hcρ hcEf
      rcases extract_τ F' c hF'sub hcσ hcEl hcEF' with ⟨τ, hF'τ, _⟩
      exact absurd ⟨τ, hF'τ⟩ hcore

/-- Tree-size recurrence `T 0 = 0`, `T (b + 1) = 1 + 4 * T b`. -/
def T : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + 4 * T b

/-- **Lemma 5.1 (`sparse_cert`)**:
By induction on `b`, if `pot G ρ < b * (d / 2)`, then there exists `E ⊆ G.edgeFinset`
with `E.card ≤ 7 * |V| * T b` such that no proper 3-coloring on `E` extends `ρ`. -/
theorem sparse_cert (G : SimpleGraph V) (d : ℕ)
    (hd : 2 ≤ d)
    (hmin : ∀ v : V, d ≤ (G.neighborFinset v).card)
    (hno3 : IsEmpty (G.Coloring (Fin 3))) :
    ∀ (b : ℕ) (ρ : State V),
      pot G ρ < b * (d / 2) →
      ∃ E ⊆ G.edgeFinset, E.card ≤ 7 * Fintype.card V * T b ∧
        ¬ ∃ c : V → Fin 3, Extends ρ c ∧ ProperOn E c := by
  intro b
  induction b with
  | zero =>
    intro ρ hpot
    simp at hpot
  | succ b ih =>
    intro ρ hpot
    rcases local_step G d hd hmin hno3 ρ with
      ⟨E₀, children, hE₀sub, hE₀card, hlen, hdrop, hcover⟩
    -- For each `ρ' ∈ children`, `pot G ρ' < b * (d / 2)`, so IH gives an obstruction `E_child`.
    have hchild_ex : ∀ ρ' : State V, ∃ E' : Finset (Sym2 V),
        ρ' ∈ children →
        E' ⊆ G.edgeFinset ∧ E'.card ≤ 7 * Fintype.card V * T b ∧
        ¬ ∃ c : V → Fin 3, Extends ρ' c ∧ ProperOn E' c := by
      intro ρ'
      by_cases hmem : ρ' ∈ children
      · have hlt : pot G ρ' < b * (d / 2) := by
          have hd' := hdrop ρ' hmem
          have hmul : (b + 1) * (d / 2) = b * (d / 2) + d / 2 := Nat.succ_mul b (d / 2)
          omega
        rcases ih ρ' hlt with ⟨E', h1, h2, h3⟩
        exact ⟨E', fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨∅, fun h => absurd h hmem⟩
    choose Echild hEchild using hchild_ex
    -- Take union of `E₀` and all `Echild ρ'` for `ρ' ∈ children`.
    let E_children : Finset (Sym2 V) := children.toFinset.biUnion Echild
    let E : Finset (Sym2 V) := E₀ ∪ E_children
    refine ⟨E, ?_, ?_, ?_⟩
    · refine Finset.union_subset hE₀sub ?_
      rw [Finset.biUnion_subset]
      intro ρ' hρ'
      exact (hEchild ρ' (List.mem_toFinset.mp hρ')).1
    · have hbi : E_children.card ≤ children.length * (7 * Fintype.card V * T b) := by
        calc E_children.card
            ≤ ∑ ρ' ∈ children.toFinset, (Echild ρ').card := Finset.card_biUnion_le
          _ ≤ ∑ _ρ' ∈ children.toFinset, (7 * Fintype.card V * T b) :=
              Finset.sum_le_sum (fun ρ' hρ' => (hEchild ρ' (List.mem_toFinset.mp hρ')).2.1)
          _ = children.toFinset.card * (7 * Fintype.card V * T b) := by simp [Finset.sum_const]
          _ ≤ children.length * (7 * Fintype.card V * T b) :=
              Nat.mul_le_mul_right _ (List.toFinset_card_le children)
      have hbi4 : E_children.card ≤ 4 * (7 * Fintype.card V * T b) :=
        le_trans hbi (Nat.mul_le_mul_right _ hlen)
      have hunion := Finset.card_union_le E₀ E_children
      have hT : 7 * Fintype.card V * T (b + 1) =
          7 * Fintype.card V + 4 * (7 * Fintype.card V * T b) := by
        simp only [T]
        ring
      dsimp only [E]
      omega
    · rintro ⟨c, hcρ, hcE⟩
      have hcE₀ : ProperOn E₀ c := properOn_mono Finset.subset_union_left hcE
      rcases hcover c hcρ hcE₀ with ⟨ρ', hρ', hcρ'⟩
      have hsub_child : Echild ρ' ⊆ E := fun e he =>
        Finset.mem_union_right E₀ (Finset.mem_biUnion.mpr ⟨ρ', List.mem_toFinset.mpr hρ', he⟩)
      exact (hEchild ρ' hρ').2.2 ⟨c, hcρ', properOn_mono hsub_child hcE⟩

/-- **Theorem 2.1**: Any non-3-colorable graph `G` with minimum degree `≥ d ≥ 2` and `2 * |V| < b * (d / 2)`
has a non-3-colorable edge subset of size `≤ 7 * |V| * T b`. -/
theorem sparse_obstruction_of_non3colorable (G : SimpleGraph V) (d b : ℕ)
    (hd : 2 ≤ d)
    (hmin : ∀ v : V, d ≤ (G.neighborFinset v).card)
    (hno3 : IsEmpty (G.Coloring (Fin 3)))
    (hb : 2 * Fintype.card V < b * (d / 2)) :
    ∃ E ⊆ G.edgeFinset, E.card ≤ 7 * Fintype.card V * T b ∧
      ¬ ∃ c : V → Fin 3, ProperOn E c := by
  have hpot : pot G (fun _ => none) < b * (d / 2) := by
    rw [pot_empty]; exact hb
  rcases sparse_cert G d hd hmin hno3 b (fun _ => none) hpot with ⟨E, hsub, hcard, hunsat⟩
  refine ⟨E, hsub, hcard, ?_⟩
  rintro ⟨c, hc⟩
  exact hunsat ⟨c, (fun _ _ h => by cases h), hc⟩

end Core

end Erdos1032
