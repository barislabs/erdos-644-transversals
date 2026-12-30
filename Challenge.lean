/-
SPDX-License-Identifier: Apache-2.0

The definitions and the statements are copied from Google DeepMind's formal-conjectures,
FormalConjectures/ErdosProblems/644.lean and
FormalConjecturesForMathlib/Combinatorics/Hypergraph/{Finite,Extremal}.lean at commit 384a0d0e
(Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card

/-!
# Two transversal bounds from Erdős problem 644

Let `f(k, r)` be the least number such that, whenever any `r` edges of a `k`-uniform hypergraph are
met by two points, some `f(k, r)` points meet all edges. In Lean it is
`Hypergraph.subfamilyTransversalBound k r 2`. The two theorems are `f(k, 6) = k` for `k ≥ 2` and
`f(4m, 7) ≥ 3m + 1` for `m ≥ 4`. The questions of problem 644 itself are not settled here.

* P. Erdős, D. Fon-Der-Flaass, A. V. Kostochka, Zs. Tuza, Small transversals in uniform
  hypergraphs, Siberian Adv. Math. 2 (1992), 82-88.
* D. G. Fon-Der-Flaass, A. V. Kostochka, D. R. Woodall, Transversals in uniform hypergraphs with
  property (7,2), Discrete Math. 207 (1999), 277-284.
-/

@[expose] public section

namespace Set

/-- A family of finite sets has a transversal with at most `k` vertices. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Hypergraph

/-- Global transversal bound for a uniform family whose small subfamilies have small
transversals. Subfamilies with fewer than `q` edges are included. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)

end Hypergraph

namespace Erdos644

/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 6) = k$ for all $k \geq 2$.
-/
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  sorry

/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that $f(4m, 7) \geq 3m + 1$ for all
$m \geq 4$.
-/
theorem erdos_644.variants.four_m_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ((3 * m + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound (4 * m) 7 2 := by
  sorry

end Erdos644
