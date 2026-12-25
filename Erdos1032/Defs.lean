module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic


@[expose] public section

/-!
Exact definitions and statement for Erdős Problem #1032 (JSP-000858),
aligned verbatim with `google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`
- `FormalConjectures/ErdosProblems/1032.lean`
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

end Erdos1032
