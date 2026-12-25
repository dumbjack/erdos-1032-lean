module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Erdős Problem #1032 (JSP-000858): 4-Chromatic Critical Graphs with Linear Minimum Degree — Challenge

Disproof of Erdős Problem #1032 (`FormalConjectures/ErdosProblems/1032.lean`), proving that
every 4-critical graph on `n` vertices has minimum degree `o(n)`.
-/

namespace SimpleGraph

variable {V : Type*}

def IsCriticalEdges (G : SimpleGraph V) (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

def IsCriticalEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  G.IsCriticalEdges ({e} : Set (Sym2 V))

def Subgraph.IsCriticalVerts {G : SimpleGraph V} (G' : G.Subgraph) (verts : Set V) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

def Subgraph.IsCriticalVertex {G : SimpleGraph V} (G' : G.Subgraph) (v : V) : Prop :=
  G'.IsCriticalVerts {v}

def IsCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Erdos1032

open Filter

def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

open scoped Classical in
def erdos_1032_stmt : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), IsKCritical G 4 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ)

/-- Disproof of Erdős Problem #1032: no constant `c > 0` admits infinitely many 4-critical
graphs `G` on `n` vertices with `G.minDegree ≥ c * n`. -/
theorem not_erdos_1032 : ¬ erdos_1032_stmt := by
  sorry

end Erdos1032
