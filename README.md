# Erdős Problem #1032 — Lean 4 Formalization (JSP-000858)

> **AI 主导 (AI-led Formalization)**: This Lean 4 formalization was autonomously authored and verified by an AI system under human supervision. The underlying mathematical disproof is entirely due to **Ethan Yang (2026-10-24)**; this repository contributes only the machine-checked Lean 4 formalization.

## Overview

This repository contains a complete, unconditional, zero-`sorry` Lean 4 formalization of the disproof of **Erdős Problem #1032** (**JSP-000858**):

> *Does there exist a 4-chromatic critical graph $G$ on $n$ vertices (for sufficiently large $n$) with minimum degree $\delta(G) \gg n$?*

**Answer: No (`¬ erdos_1032_stmt`).** Every finite non-3-colorable graph on $n$ vertices contains a non-3-colorable subgraph with at most $O(n)$ edges (explicitly, a sparse certificate with edge bound $c(b) \cdot n$ for an explicit constant $c(b)$), which rules out any 4-critical graph with minimum degree $\ge c \cdot n$ for any fixed $c > 0$ and sufficiently large $n$.

## Attribution & Provenance

- **Original Mathematical Proof**: Ethan Yang (2026-10-24), 7-page elementary disproof via 2-SAT unsatisfiable cores and sparse non-3-colorability certificates:
  - Conjectures.io record: https://conjectures.io/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8
  - Proof PDF: https://conjectures.io/v1/results/e76a593e-d1f7-4946-b724-a86f2b8ec5f8/pdfs/f6c136f7-f6cb-4058-9e9b-d6241ef8c153
- **Formal Statement Alignment**: `Erdos1032/Defs.lean` reproduces verbatim the definitions (`IsCriticalEdges`, `IsCriticalEdge`, `Subgraph.IsCriticalVerts`, `Subgraph.IsCriticalVertex`, `IsCritical`, `IsKCritical`, and `erdos_1032_stmt`) from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1032.lean).
- **Formalization**: AI-led Lean 4 formalization (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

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
