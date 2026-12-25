module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation


@[expose] public section

/-!
# Sparse Unsatisfiable Cores for 2-SAT (Lemma 3.1 of Ethan Yang, 2026)

We prove via an elementary inductive reachability-closure argument (avoiding SCCs):
1. If a 2-CNF formula `F` over `t` variables is unsatisfiable, there exists a subformula
   `F' ⊆ F` with `F'.card ≤ 4 * t` that is unsatisfiable.
2. If a 2-CNF formula `F` over `t` variables is satisfiable, and `U` is a set of unit
   literals such that `F ∧ U` is unsatisfiable, then there exist `u₁ ∈ U`, `u₂ ∈ U` and
   `F' ⊆ F` with `F'.card ≤ 2 * t` such that `F' ∧ u₁ ∧ u₂` is unsatisfiable.
-/

namespace Erdos1032.TwoSat

abbrev Lit (α : Type*) := α × Bool

namespace Lit

def neg {α : Type*} (l : Lit α) : Lit α := (l.1, !l.2)

@[simp] theorem neg_neg {α : Type*} (l : Lit α) : l.neg.neg = l := by
  cases l with | mk x b => simp [neg]

def eval {α : Type*} (σ : α → Bool) (l : Lit α) : Prop := σ l.1 = l.2

@[simp] theorem eval_neg {α : Type*} (σ : α → Bool) (l : Lit α) :
    l.neg.eval σ ↔ ¬ l.eval σ := by
  cases l with
  | mk x b =>
    cases h : σ x <;> cases b <;> simp [neg, eval, h]

end Lit

abbrev Clause (α : Type*) := Lit α × Lit α

namespace Clause

def eval {α : Type*} (σ : α → Bool) (c : Clause α) : Prop :=
  c.1.eval σ ∨ c.2.eval σ

end Clause

def Sat {α : Type*} (F : Finset (Clause α)) (σ : α → Bool) : Prop :=
  ∀ c ∈ F, c.eval σ

def Satisfiable {α : Type*} (F : Finset (Clause α)) : Prop :=
  ∃ σ, Sat F σ

/-- Directed edge in the implication graph of `F`: `l₁ → l₂` iff `(¬l₁ ∨ l₂) ∈ F` or `(l₂ ∨ ¬l₁) ∈ F`. -/
def Edge {α : Type*} (F : Finset (Clause α)) (l₁ l₂ : Lit α) : Prop :=
  (l₁.neg, l₂) ∈ F ∨ (l₂, l₁.neg) ∈ F

def Reach {α : Type*} (F : Finset (Clause α)) : Lit α → Lit α → Prop :=
  Relation.ReflTransGen (Edge F)

theorem Edge.mono {α : Type*} {F₁ F₂ : Finset (Clause α)} (h : F₁ ⊆ F₂)
    {l₁ l₂ : Lit α} (he : Edge F₁ l₁ l₂) : Edge F₂ l₁ l₂ := by
  rcases he with h1 | h2
  · exact Or.inl (h h1)
  · exact Or.inr (h h2)

theorem Reach.mono {α : Type*} {F₁ F₂ : Finset (Clause α)} (h : F₁ ⊆ F₂)
    {l₁ l₂ : Lit α} (hr : Reach F₁ l₁ l₂) : Reach F₂ l₁ l₂ := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact Relation.ReflTransGen.tail ih (he.mono h)

theorem Edge.sound {α : Type*} {F : Finset (Clause α)} {σ : α → Bool}
    (hF : Sat F σ) {l₁ l₂ : Lit α} (he : Edge F l₁ l₂) (h₁ : l₁.eval σ) : l₂.eval σ := by
  rcases he with h1 | h2
  · rcases hF _ h1 with hneg | hpos
    · exact absurd h₁ ((Lit.eval_neg σ l₁).mp hneg)
    · exact hpos
  · rcases hF _ h2 with hpos | hneg
    · exact hpos
    · exact absurd h₁ ((Lit.eval_neg σ l₁).mp hneg)

theorem Reach.sound {α : Type*} {F : Finset (Clause α)} {σ : α → Bool}
    (hF : Sat F σ) {l₁ l₂ : Lit α} (hr : Reach F l₁ l₂) (h₁ : l₁.eval σ) : l₂.eval σ := by
  induction hr with
  | refl => exact h₁
  | tail _ he ih => exact he.sound hF ih

theorem Edge.contrapositive {α : Type*} {F : Finset (Clause α)} {l₁ l₂ : Lit α}
    (he : Edge F l₁ l₂) : Edge F l₂.neg l₁.neg := by
  rcases he with h1 | h2
  · right; simpa [Lit.neg_neg] using h1
  · left; simpa [Lit.neg_neg] using h2

theorem Reach.contrapositive {α : Type*} {F : Finset (Clause α)} {l₁ l₂ : Lit α}
    (hr : Reach F l₁ l₂) : Reach F l₂.neg l₁.neg := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single he.contrapositive) ih

/-- A directed path of vertices in the implication graph of `F`. -/
def IsPath {α : Type*} (F : Finset (Clause α)) : List (Lit α) → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => Edge F a b ∧ IsPath F (b :: t)

theorem isPath_append_singleton {α : Type*} {F : Finset (Clause α)} :
    ∀ {p : List (Lit α)} {x y : Lit α},
      IsPath F p → p.getLast? = some x → Edge F x y → IsPath F (p ++ [y])
  | [], _, _, _, hlast, _ => by simp at hlast
  | [a], x, y, _, hlast, he => by
    simp at hlast
    subst hlast
    exact ⟨he, trivial⟩
  | a :: b :: t, x, y, ⟨hab, hrest⟩, hlast, he => by
    have hlast' : (b :: t).getLast? = some x := by simpa using hlast
    exact ⟨hab, isPath_append_singleton hrest hlast' he⟩

theorem reach_iff_exists_isPath {α : Type*} {F : Finset (Clause α)} {l₁ l₂ : Lit α} :
    Reach F l₁ l₂ ↔ ∃ p : List (Lit α), p.head? = some l₁ ∧ p.getLast? = some l₂ ∧ IsPath F p := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨[l₁], rfl, rfl, trivial⟩
    | @tail b c _ he ih =>
      rcases ih with ⟨p, hhead, hlast, hpath⟩
      refine ⟨p ++ [c], ?_, by simp, isPath_append_singleton hpath hlast he⟩
      cases p with
      | nil => simp at hhead
      | cons a t => simpa using hhead
  · rintro ⟨p, hhead, hlast, hpath⟩
    induction p generalizing l₁ with
    | nil => simp at hhead
    | cons a t ih =>
      simp at hhead
      subst hhead
      cases t with
      | nil =>
        simp at hlast
        subst hlast
        exact Relation.ReflTransGen.refl
      | cons b t' =>
        rcases hpath with ⟨hab, hrest⟩
        have hlast' : (b :: t').getLast? = some l₂ := by simpa using hlast
        exact Relation.ReflTransGen.head hab (ih rfl hlast' hrest)

/-- Any path can be shortened to a `Nodup` path with the same endpoints. -/
theorem exists_nodup_isPath {α : Type*} [DecidableEq α] {F : Finset (Clause α)}
    {l₁ l₂ : Lit α} (hr : Reach F l₁ l₂) :
    ∃ p : List (Lit α), p.head? = some l₁ ∧ p.getLast? = some l₂ ∧ IsPath F p ∧ p.Nodup := by
  classical
  have hex : ∃ n, ∃ p : List (Lit α), p.length = n ∧ p.head? = some l₁ ∧ p.getLast? = some l₂ ∧ IsPath F p := by
    rcases reach_iff_exists_isPath.mp hr with ⟨p, h1, h2, h3⟩
    exact ⟨p.length, p, rfl, h1, h2, h3⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨p, hlen, hhead, hlast, hpath⟩
  refine ⟨p, hhead, hlast, hpath, ?_⟩
  by_contra hnd
  -- If `p` is not `Nodup`, split at a repeated element to obtain a strictly shorter path.
  have hdup : ∃ p₁ x p₂ p₃, p = p₁ ++ x :: p₂ ++ x :: p₃ := by
    clear hlen hhead hlast hpath hex n
    induction p with
    | nil => exact absurd List.nodup_nil hnd
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      push Not at hnd
      by_cases ha : a ∈ t
      · rcases List.append_of_mem ha with ⟨p₂, p₃, rfl⟩
        exact ⟨[], a, p₂, p₃, by simp⟩
      · rcases ih (hnd ha) with ⟨p₁, x, p₂, p₃, rfl⟩
        exact ⟨a :: p₁, x, p₂, p₃, by simp⟩
  rcases hdup with ⟨p₁, x, p₂, p₃, hp⟩
  let q := p₁ ++ x :: p₃
  have hq_lt : q.length < n := by
    dsimp only [n]
    rw [← hlen, hp]
    simp [q]
    omega
  have hq_head : q.head? = some l₁ := by
    rw [hp] at hhead
    cases p₁ with
    | nil => simpa [q] using hhead
    | cons a t => simpa [q] using hhead
  have hq_last : q.getLast? = some l₂ := by
    rw [hp] at hlast
    have h1 : (p₁ ++ x :: p₂ ++ x :: p₃).getLast? = (x :: p₃).getLast? := by
      exact List.getLast?_append_of_ne_nil (p₁ ++ x :: p₂) (List.cons_ne_nil x p₃)
    have h2 : (p₁ ++ x :: p₃).getLast? = (x :: p₃).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x p₃)
    rw [h2, ← h1, hlast]
  have hq_path : IsPath F q := by
    have isPath_split : ∀ {u v : List (Lit α)} {z : Lit α},
        IsPath F (u ++ z :: v) → IsPath F (u ++ [z]) ∧ IsPath F (z :: v) := by
      intro u
      induction u with
      | nil =>
        intro v z h
        exact ⟨trivial, h⟩
      | cons a t ih =>
        intro v z h
        cases t with
        | nil =>
          rcases h with ⟨haz, hzv⟩
          exact ⟨⟨haz, trivial⟩, hzv⟩
        | cons b t' =>
          rcases h with ⟨hab, hrest⟩
          rcases ih hrest with ⟨h1, h2⟩
          exact ⟨⟨hab, h1⟩, h2⟩
    have isPath_glue : ∀ {u v : List (Lit α)} {z : Lit α},
        IsPath F (u ++ [z]) → IsPath F (z :: v) → IsPath F (u ++ z :: v) := by
      intro u
      induction u with
      | nil =>
        intro v z _ h2
        exact h2
      | cons a t ih =>
        intro v z h1 h2
        cases t with
        | nil =>
          rcases h1 with ⟨haz, _⟩
          exact ⟨haz, h2⟩
        | cons b t' =>
          rcases h1 with ⟨hab, hrest⟩
          exact ⟨hab, ih hrest h2⟩
    rw [hp] at hpath
    have hpath1 : IsPath F (p₁ ++ x :: (p₂ ++ x :: p₃)) := by simpa [List.append_assoc] using hpath
    have hleft : IsPath F (p₁ ++ [x]) := (isPath_split hpath1).1
    have hpath2 : IsPath F ((p₁ ++ x :: p₂) ++ x :: p₃) := by simpa [List.append_assoc] using hpath
    have hright : IsPath F (x :: p₃) := (isPath_split hpath2).2
    exact isPath_glue hleft hright
  exact Nat.find_min hex hq_lt ⟨q, rfl, hq_head, hq_last, hq_path⟩

/-- Every reachability path uses a subformula of size at most `2 * Fintype.card α`. -/
theorem Reach.exists_subformula {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (Clause α)} {l₁ l₂ : Lit α} (hr : Reach F l₁ l₂) :
    ∃ F' ⊆ F, F'.card ≤ 2 * Fintype.card α ∧ Reach F' l₁ l₂ := by
  classical
  rcases exists_nodup_isPath hr with ⟨p, hhead, hlast, hpath, hnodup⟩
  -- Build the subformula along the path `p` by induction on `p`.
  have build : ∀ (q : List (Lit α)) (u v : Lit α),
      q.head? = some u → q.getLast? = some v → IsPath F q →
      ∃ F' ⊆ F, F'.card + 1 ≤ q.length ∧ Reach F' u v := by
    intro q
    induction q with
    | nil => intro _ _ hh; simp at hh
    | cons a t ih =>
      intro u v hh hl hp
      simp at hh; subst hh
      cases t with
      | nil =>
        simp at hl; subst hl
        exact ⟨∅, Finset.empty_subset F, by simp, Relation.ReflTransGen.refl⟩
      | cons b t' =>
        rcases hp with ⟨hab, hrest⟩
        have hl' : (b :: t').getLast? = some v := by simpa using hl
        rcases ih b v rfl hl' hrest with ⟨F₁, hF₁sub, hF₁card, hF₁reach⟩
        rcases hab with hc | hc
        · refine ⟨insert (a.neg, b) F₁, Finset.insert_subset hc hF₁sub, ?_, ?_⟩
          · have hle := Finset.card_insert_le (a.neg, b) F₁
            simp only [List.length_cons] at hF₁card ⊢
            omega
          · exact Relation.ReflTransGen.head (Or.inl (Finset.mem_insert_self _ _))
              (hF₁reach.mono (Finset.subset_insert _ _))
        · refine ⟨insert (b, a.neg) F₁, Finset.insert_subset hc hF₁sub, ?_, ?_⟩
          · have hle := Finset.card_insert_le (b, a.neg) F₁
            simp only [List.length_cons] at hF₁card ⊢
            omega
          · exact Relation.ReflTransGen.head (Or.inr (Finset.mem_insert_self _ _))
              (hF₁reach.mono (Finset.subset_insert _ _))
  rcases build p l₁ l₂ hhead hlast hpath with ⟨F', hsub, hcard, hreach⟩
  have hplen : p.length ≤ 2 * Fintype.card α := by
    have h1 : p.length ≤ Fintype.card (Lit α) := hnodup.length_le_card
    have h2 : Fintype.card (Lit α) = 2 * Fintype.card α := by
      simp [Lit, Fintype.card_prod, Nat.mul_comm]
    omega
  exact ⟨F', hsub, by omega, hreach⟩

/-- Core extension lemma: any consistent `Reach`-closed set of literals can be extended to
a satisfying assignment of `F`, provided `F` has no contradictory variable. -/
theorem extend_consistent_closed {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Clause α))
    (hno : ∀ x : α, ¬ (Reach F (x, true) (x, false) ∧ Reach F (x, false) (x, true))) :
    ∀ (S : Finset (Lit α)),
      (∀ l ∈ S, l.neg ∉ S) →
      (∀ l₁ ∈ S, ∀ l₂, Reach F l₁ l₂ → l₂ ∈ S) →
      ∃ σ : α → Bool, Sat F σ ∧ ∀ l ∈ S, l.eval σ := by
  classical
  -- Strong induction on the number of literals outside `S`.
  intro S
  suffices h : ∀ k (S : Finset (Lit α)),
      Fintype.card (Lit α) - S.card ≤ k →
      (∀ l ∈ S, l.neg ∉ S) →
      (∀ l₁ ∈ S, ∀ l₂, Reach F l₁ l₂ → l₂ ∈ S) →
      ∃ σ : α → Bool, Sat F σ ∧ ∀ l ∈ S, l.eval σ from
    h (Fintype.card (Lit α) - S.card) S le_rfl
  intro k
  induction k with
  | zero =>
    intro S hk hcons hclosed
    -- Actually `k = 0` is impossible for a consistent set unless `α` is empty,
    -- so handle the base case by checking whether all variables are covered.
    have hcov : ∀ x : α, (x, true) ∈ S ∨ (x, false) ∈ S := by
      intro x
      have hcard : S.card = Fintype.card (Lit α) :=
        le_antisymm (Finset.card_le_univ S) (by omega)
      have hmem : (x, true) ∈ S := by
        rw [Finset.eq_univ_of_card S hcard]
        exact Finset.mem_univ _
      exact Or.inl hmem
    refine ⟨fun x => decide ((x, true) ∈ S), ?_, ?_⟩
    · intro ⟨l₁, l₂⟩ hc
      by_cases h1 : l₁.eval (fun x => decide ((x, true) ∈ S))
      · exact Or.inl h1
      · right
        have hl1_neg : l₁.neg ∈ S := by
          cases l₁ with
          | mk x b =>
            cases b
            · simp [Lit.eval] at h1
              exact h1
            · simp [Lit.eval] at h1
              rcases hcov x with ht | hf
              · exact absurd ht h1
              · exact hf
        have hl2 : l₂ ∈ S := hclosed l₁.neg hl1_neg l₂ (Relation.ReflTransGen.single (Or.inl (by simpa [Lit.neg_neg] using hc)))
        cases l₂ with
        | mk x b =>
          cases b
          · simp [Lit.eval]
            intro ht
            exact hcons (x, true) ht hl2
          · simp [Lit.eval]
            exact hl2
    · intro l hl
      cases l with
      | mk x b =>
        cases b
        · simp [Lit.eval]
          intro ht
          exact hcons (x, true) ht hl
        · simp [Lit.eval]
          exact hl
  | succ k ih =>
    intro S hk hcons hclosed
    by_cases hcov : ∀ x : α, (x, true) ∈ S ∨ (x, false) ∈ S
    · -- Already complete! Extract assignment directly.
      refine ⟨fun x => decide ((x, true) ∈ S), ?_, ?_⟩
      · intro ⟨l₁, l₂⟩ hc
        by_cases h1 : l₁.eval (fun x => decide ((x, true) ∈ S))
        · exact Or.inl h1
        · right
          have hl1_neg : l₁.neg ∈ S := by
            cases l₁ with
            | mk x b =>
              cases b
              · simp [Lit.eval] at h1
                exact h1
              · simp [Lit.eval] at h1
                rcases hcov x with ht | hf
                · exact absurd ht h1
                · exact hf
          have hl2 : l₂ ∈ S := hclosed l₁.neg hl1_neg l₂
            (Relation.ReflTransGen.single (Or.inl (by simpa [Lit.neg_neg] using hc)))
          cases l₂ with
          | mk x b =>
            cases b
            · simp [Lit.eval]
              intro ht
              exact hcons (x, true) ht hl2
            · simp [Lit.eval]
              exact hl2
      · intro l hl
        cases l with
        | mk x b =>
          cases b
          · simp [Lit.eval]
            intro ht
            exact hcons (x, true) ht hl
          · simp [Lit.eval]
            exact hl
    · -- Pick an uncovered variable `x`.
      push Not at hcov
      rcases hcov with ⟨x, hxt, hxf⟩
      -- Helper: if `¬ Reach F l l.neg` and `l ∉ S` and `l.neg ∉ S`, adding the closure of `l` is valid.
      have try_add : ∀ l : Lit α, l ∉ S → l.neg ∉ S → ¬ Reach F l l.neg →
          ∃ σ : α → Bool, Sat F σ ∧ ∀ w ∈ S, w.eval σ := by
        intro l hl hlneg hnr
        let cl : Finset (Lit α) := Finset.univ.filter (fun w => Reach F l w)
        let S' : Finset (Lit α) := S ∪ cl
        have hl_in : l ∈ S' := Finset.mem_union_right S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
        have hSsub : S ⊆ S' := Finset.subset_union_left
        have hSlt : S.card < S'.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, fun heq => hl (heq ▸ hl_in)⟩)
        have hcard_le : Fintype.card (Lit α) - S'.card ≤ k := by
          have := Finset.card_le_univ S'
          omega
        have hcons' : ∀ u ∈ S', u.neg ∉ S' := by
          intro u hu huneg
          rw [Finset.mem_union] at hu huneg
          rcases hu with huS | hucl <;> rcases huneg with hunS | huncl
          · exact hcons u huS hunS
          · have hru : Reach F l u.neg := (Finset.mem_filter.mp huncl).2
            have hcontra : Reach F u l.neg := by simpa [Lit.neg_neg] using hru.contrapositive
            exact hlneg (hclosed u huS l.neg hcontra)
          · have hru : Reach F l u := (Finset.mem_filter.mp hucl).2
            have hcontra : Reach F u.neg l.neg := hru.contrapositive
            exact hlneg (hclosed u.neg hunS l.neg hcontra)
          · have h1 : Reach F l u := (Finset.mem_filter.mp hucl).2
            have h2 : Reach F l u.neg := (Finset.mem_filter.mp huncl).2
            have h2' : Reach F u l.neg := by simpa [Lit.neg_neg] using h2.contrapositive
            exact hnr (Relation.ReflTransGen.trans h1 h2')
        have hclosed' : ∀ l₁ ∈ S', ∀ l₂, Reach F l₁ l₂ → l₂ ∈ S' := by
          intro l₁ hl₁ l₂ hr
          rcases Finset.mem_union.mp hl₁ with hS1 | hcl1
          · exact Finset.mem_union_left cl (hclosed l₁ hS1 l₂ hr)
          · exact Finset.mem_union_right S
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans (Finset.mem_filter.mp hcl1).2 hr⟩)
        rcases ih S' hcard_le hcons' hclosed' with ⟨σ, hsat, hσ⟩
        exact ⟨σ, hsat, fun w hw => hσ w (hSsub hw)⟩
      by_cases htf : Reach F (x, true) (x, false)
      · have hft : ¬ Reach F (x, false) (x, true) := fun h => hno x ⟨htf, h⟩
        exact try_add (x, false) hxf hxt hft
      · exact try_add (x, true) hxt hxf htf

/-- **Lemma 3.1 (Part 1)**: Every unsatisfiable 2-CNF over `t` variables has an
unsatisfiable subformula of size at most `4 * t`. -/
theorem unsat_core {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Clause α)) (hunsat : ¬ Satisfiable F) :
    ∃ F' ⊆ F, F'.card ≤ 4 * Fintype.card α ∧ ¬ Satisfiable F' := by
  classical
  have hex : ∃ x : α, Reach F (x, true) (x, false) ∧ Reach F (x, false) (x, true) := by
    by_contra hno
    push Not at hno
    rcases extend_consistent_closed F (fun x ⟨h1, h2⟩ => hno x h1 h2) ∅ (by simp) (by simp) with ⟨σ, hsat, _⟩
    exact hunsat ⟨σ, hsat⟩
  rcases hex with ⟨x, htf, hft⟩
  rcases htf.exists_subformula with ⟨F₁, h1sub, h1card, h1reach⟩
  rcases hft.exists_subformula with ⟨F₂, h2sub, h2card, h2reach⟩
  refine ⟨F₁ ∪ F₂, Finset.union_subset h1sub h2sub, ?_, ?_⟩
  · calc (F₁ ∪ F₂).card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
      _ ≤ 2 * Fintype.card α + 2 * Fintype.card α := Nat.add_le_add h1card h2card
      _ = 4 * Fintype.card α := by omega
  · rintro ⟨σ, hsat⟩
    have h1 : Reach (F₁ ∪ F₂) (x, true) (x, false) := h1reach.mono Finset.subset_union_left
    have h2 : Reach (F₁ ∪ F₂) (x, false) (x, true) := h2reach.mono Finset.subset_union_right
    cases hx : σ x
    · have hfalse : Lit.eval σ (x, false) := hx
      have htrue : Lit.eval σ (x, true) := h2.sound hsat hfalse
      simp [Lit.eval, hx] at htrue
    · have htrue : Lit.eval σ (x, true) := hx
      have hfalse : Lit.eval σ (x, false) := h1.sound hsat htrue
      simp [Lit.eval, hx] at hfalse

/-- **Lemma 3.1 (Part 2)**: If `F` is satisfiable but `F ∧ U` is unsatisfiable,
there exist `u₁ ∈ U`, `u₂ ∈ U` and `F' ⊆ F` with `F'.card ≤ 2 * t` such that
`F' ∧ u₁ ∧ u₂` is unsatisfiable. -/
theorem unit_unsat_core {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Clause α)) (U : Finset (Lit α))
    (hsat : Satisfiable F)
    (hunsat : ¬ ∃ σ, Sat F σ ∧ ∀ u ∈ U, u.eval σ) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ F' ⊆ F, F'.card ≤ 2 * Fintype.card α ∧
      ¬ ∃ σ, Sat F' σ ∧ u₁.eval σ ∧ u₂.eval σ := by
  classical
  have hno : ∀ x : α, ¬ (Reach F (x, true) (x, false) ∧ Reach F (x, false) (x, true)) := by
    rcases hsat with ⟨σ, hσ⟩
    intro x ⟨htf, hft⟩
    cases hx : σ x
    · have htrue : Lit.eval σ (x, true) := hft.sound hσ hx
      simp [Lit.eval, hx] at htrue
    · have hfalse : Lit.eval σ (x, false) := htf.sound hσ hx
      simp [Lit.eval, hx] at hfalse
  have hex : ∃ u₁ ∈ U, ∃ u₂ ∈ U, Reach F u₁ u₂.neg := by
    by_contra hno_u
    push Not at hno_u
    let S₀ : Finset (Lit α) := Finset.univ.filter (fun w => ∃ u ∈ U, Reach F u w)
    have hcons : ∀ l ∈ S₀, l.neg ∉ S₀ := by
      intro l hl hlneg
      rcases (Finset.mem_filter.mp hl).2 with ⟨u₁, hu₁, hr₁⟩
      rcases (Finset.mem_filter.mp hlneg).2 with ⟨u₂, hu₂, hr₂⟩
      have hr₂' : Reach F l u₂.neg := by simpa [Lit.neg_neg] using hr₂.contrapositive
      exact hno_u u₁ hu₁ u₂ hu₂ (Relation.ReflTransGen.trans hr₁ hr₂')
    have hclosed : ∀ l₁ ∈ S₀, ∀ l₂, Reach F l₁ l₂ → l₂ ∈ S₀ := by
      intro l₁ hl₁ l₂ hr
      rcases (Finset.mem_filter.mp hl₁).2 with ⟨u, hu, hru⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, Relation.ReflTransGen.trans hru hr⟩⟩
    rcases extend_consistent_closed F hno S₀ hcons hclosed with ⟨σ, hFσ, hSσ⟩
    refine hunsat ⟨σ, hFσ, fun u hu => hSσ u ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, Relation.ReflTransGen.refl⟩⟩
  rcases hex with ⟨u₁, hu₁, u₂, hu₂, hr⟩
  rcases hr.exists_subformula with ⟨F', hsub, hcard, hr'⟩
  refine ⟨u₁, hu₁, u₂, hu₂, F', hsub, hcard, ?_⟩
  rintro ⟨σ, hF', h1, h2⟩
  have h2neg : u₂.neg.eval σ := hr'.sound hF' h1
  exact (Lit.eval_neg σ u₂).mp h2neg h2

end Erdos1032.TwoSat
