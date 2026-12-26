# Erdős Problem #1032 — Independent Supplementary Lean 4 Formalization (JSP-000858)

> **AI 主导 · 独立补充复现 (AI-led Independent Supplementary Formalization)**:
> **洪浩淼 (Hong Haomiao)** (GitHub @dumbjack) selected the problem, organized the workflow, provided computational resources, and maintains this independent replication. AI agents generated and debugged the Lean proof, compared the statement with Formal Conjectures, and ran the verification tools. No independent human mathematical review is claimed. The mathematical argument is due to Ethan Yang.
>
> **Prior External Formalizations**: The underlying mathematical disproof by **Ethan Yang (2026-10-24)** and the Erdős #1032 minimum-degree tradeoff had **already been formalized in Lean 4 externally** prior to this repository:
> - **Ethan Yang's official Lean 4 repository** (verified on Conjectures.io `2026-10-24`, approved `2026-10-26`): https://github.com/ethn-y/erdos-1032
> - **Palomar Registry entry** (`2026-12-13`, includes Erdős #1032 with `IsKCritical` verbatim): https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000011&version=1
> - **Earlier Comparator-audited Lean 4.30.0-rc2 formalization**: https://github.com/lechmazur/erdos_1032
>
> This repository is retained purely as a clean, standalone **Lean 4.36.0** independent replication and supplementary reference (with tightened local branching bounds $\le 7n$ edges and $\le 4$ children per step) and makes **no claim of priority** over the mathematical proof or prior Lean 4 formalizations.

## Overview

This repository contains a complete, unconditional Lean 4.36.0 formalization of the disproof of **Erdős Problem #1032** (**JSP-000858**):

> *Does there exist a 4-chromatic critical graph $G$ on $n$ vertices (for sufficiently large $n$) with minimum degree $\delta(G) \gg n$?*

**Answer: No (`¬ erdos_1032_stmt`).** For any fixed $c > 0$ and sufficiently large $n$, every finite non-3-colorable graph on $n$ vertices with minimum degree at least $c \cdot n$ contains a non-3-colorable subgraph with $O(n)$ edges (where the implied constant may depend on $c$; specifically `sparse_obstruction_of_non3colorable` yields at most $7n \cdot T(b)$ edges under minimum degree $d \ge 2$ and $2n < b \lfloor d/2 \rfloor$), ruling out any 4-critical graph with minimum degree $\ge c \cdot n$.

## Attribution & Provenance

- **Original Mathematical Proof**: Ethan Yang (2026-10-24), 7-page elementary disproof via 2-SAT unsatisfiable cores and sparse non-3-colorability certificates:
  - Conjectures.io record: https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8
  - Proof PDF: https://conjectures.io/v1/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8/pdfs/f6c136f7-f6cb-4058-9e9b-d6241ef8c153
- **Prior Lean 4 Formalizations**:
  - https://github.com/ethn-y/erdos-1032 (Ethan Yang, Oct 2026)
  - https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000011&version=1 (Palomar, Dec 2026)
  - https://github.com/lechmazur/erdos_1032 (Lech Mazur, Lean 4.30.0-rc2)
- **Formal Statement Alignment**: `Erdos1032/Defs.lean` reproduces verbatim the definitions (`IsCriticalEdges`, `IsCriticalEdge`, `Subgraph.IsCriticalVerts`, `Subgraph.IsCriticalVertex`, `IsCritical`, `IsKCritical`, and `erdos_1032_stmt`) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1032.lean).
- **This Supplementary Formalization**: AI-led independent Lean 4.36.0 formalization (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## File Structure

| File | Lines | Contents |
| --- | ---: | --- |
| `Erdos1032/Defs.lean` | 46 | Verbatim `FormalConjectures` graph-criticality definitions and `erdos_1032_stmt` |
| `Erdos1032/TwoSat.lean` | 495 | Lemma 3.1 (both parts): inductive reachability-closure proof of 2-SAT unsatisfiable cores ($\le 4t$ and $\le 2t + 2$ unit clauses) |
| `Erdos1032/SparseCert.lean` | 911 | Singleton propagation, potential function `pot`, default coloring, Lemma 4.1 (`local_step`, $\le 7n$ edges & $\le 4$ children), Lemma 5.1 (`sparse_cert`), Theorem 2.1 (`sparse_obstruction_of_non3colorable`) |
| `Erdos1032/Main.lean` | 143 | Main theorem `Erdos1032.not_erdos_1032 : ¬ erdos_1032_stmt` |
| `Erdos1032.lean` | 4 | Root library imports |

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib commit**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms used** (`#print axioms Erdos1032.not_erdos_1032`):
  ```
  'Erdos1032.not_erdos_1032' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Zero placeholders**: No `sorry`, `admit`, or custom `axiom` anywhere in `Erdos1032/`.
- **Kernel checker**: `lake env leanchecker Erdos1032.Main` exits with status `0`.

### Reproduce Locally

```bash
lake exe cache get
lake build
lake env leanchecker Erdos1032.Main
```

The zero-placeholder check covers the solution. The separate `Challenge.lean` file states the comparison target with an intentional placeholder.
