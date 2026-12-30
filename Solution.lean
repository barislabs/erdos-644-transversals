/-
SPDX-License-Identifier: Apache-2.0

The definitions and the statements are copied from Google DeepMind's formal-conjectures,
FormalConjectures/ErdosProblems/644.lean and
FormalConjecturesForMathlib/Combinatorics/Hypergraph/{Finite,Extremal}.lean at commit 384a0d0e
(Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
So are the two lemmas in the namespace `Hypergraph`.

The proof is by barislabs, whose AI agents wrote and reviewed it.
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
import Mathlib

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

/-- A `k`-uniform family satisfying the `q`-subfamily `a`-transversal condition without any
transversal of size strictly less than `b` witnesses `b ≤ subfamilyTransversalBound k q a`. -/
theorem le_subfamilyTransversalBound_of_witness {k q a b : ℕ}
    (V : Type) (F : Set (Finset V))
    (hu : ∀ e ∈ F, e.card = k)
    (hl : ∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a)
    (hno : ∀ b' < b, ¬ F.HasFiniteTransversal b') :
    (b : ℕ∞) ≤ subfamilyTransversalBound k q a := by
  refine le_iInf₂ fun b' hb' ↦ ?_
  by_contra hlt
  have hlt' : b' < b := by
    exact_mod_cast lt_of_not_ge hlt
  exact hno b' hlt' (hb' V F hu hl)

/-- If every subfamily of at most `q` edges of the complete `k`-uniform hypergraph on `Fin n`
(`k ≤ n`) admits an `a`-transversal, then `n - k + 1 ≤ subfamilyTransversalBound k q a`. -/
theorem le_subfamilyTransversalBound_of_completeUniform {n k q a : ℕ} (hkn : k ≤ n)
    (hl : ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = k) → E.card ≤ q →
      (E : Set (Finset (Fin n))).HasFiniteTransversal a) :
    ((n - k + 1 : ℕ) : ℕ∞) ≤ subfamilyTransversalBound k q a := by
  refine le_subfamilyTransversalBound_of_witness (Fin n) {e | e.card = k}
    (fun _ he ↦ he) (fun E hEF hEq ↦ hl E (fun e he ↦ hEF he) hEq) ?_
  rintro b' hb' ⟨S, hSb', hhit⟩
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
  obtain ⟨e, he_sub, he_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)) \ S) (n := k) (by omega)
  obtain ⟨v, hvS, hve⟩ := hhit e he_card
  exact (Finset.mem_sdiff.mp (he_sub hve)).2 hvS

end Hypergraph

end

open Finset

/-!
# Erdős problem 644: `f(k, 6) = k` for `k ≥ 2`

Let every edge have `k` points and let any six edges be met by two points. Then `k` points meet all
edges, and `k` is best possible. Erdős, Fon-Der-Flaass, Kostochka and Tuza (Small transversals in
uniform hypergraphs, 1992) state this. Their paper was not available, so this proof is our own.

Lower bound: six `k`-subsets of `2k - 1` points are always met by two points (`complete_six`).

Upper bound: suppose that every set of `k` points is avoided by some edge.
* `k = 2m`. Take disjoint edges `A`, `B`, halve both, and avoid the four pairs of halves (`grid`).
* `k = 2m + 1`. The same argument shows that every edge shares at least `m + 1` points with one of
  two disjoint edges (`large_inter`). Hence, if two edges share exactly `m + 1` points, all
  `k`-subsets of their union are edges (`full_union`): the union is full. Full sets can be enlarged
  one point at a time (`full_step`), as no edge avoids one (`full_disjoint`). On a full set of `2k`
  points, a 2-(6,3,2) design gives six edges that no two points meet (`full_card_ne`).

The lower bound and even `k` were proved in Lean before, in Left to Solve
(`Erdos644.erdos_644.parts.ii.R1.H1.R2.H3`). The proofs of them here are independent of that file.
-/

namespace SixTwo

variable {V : Type*} [DecidableEq V] {F : Set (Finset V)} {m : ℕ}

/-- Any six edges are met by two points. -/
def Six (F : Set (Finset V)) : Prop :=
  ∀ e : Fin 6 → Finset V, (∀ i, e i ∈ F) → ∃ x y, ∀ i, x ∈ e i ∨ y ∈ e i

/-- No set of at most `k` points meets all edges. -/
def Avoid (F : Set (Finset V)) (k : ℕ) : Prop := ∀ S : Finset V, #S ≤ k → ∃ e ∈ F, Disjoint S e

/-- All `(2 * m + 1)`-subsets of `W` are edges. -/
def Full (F : Set (Finset V)) (m : ℕ) (W : Finset V) : Prop := ∀ K ⊆ W, #K = 2 * m + 1 → K ∈ F

/-- A set can be cut into a part of size `n` and the rest. -/
lemma cut {A : Finset V} {n : ℕ} (h : n ≤ #A) : ∃ P ⊆ A, #P = n ∧ #(A \ P) = #A - n := by
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq h
  exact ⟨P, hP, hc, by rw [card_sdiff_of_subset hP, hc]⟩

/-- A set that avoids `T` meets `B` in at most `#(B \ T)` points. -/
lemma card_inter_le {B T G : Finset V} (h : Disjoint T G) : #(B ∩ G) ≤ #(B \ T) :=
  card_le_card fun x hx => by simp only [disjoint_left] at h; grind

/-- Exchanging a point keeps the size. -/
lemma card_exchange {X : Finset V} {y z : V} (hz : z ∈ X) (hy : y ∉ X) :
    #(insert y (X.erase z)) = #X := by
  rw [card_insert_of_notMem (by grind), card_erase_add_one hz]

/-- Cut two disjoint edges into two parts each: not all four pairs of parts can be avoided. -/
lemma grid {k : ℕ} (h6 : Six F) (ha : Avoid F k) {A B P T e₁ : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : Disjoint A B) (h₁ : e₁ ∈ F) (d₁ : Disjoint (P ∪ T) e₁) (c₂ : #P + #(B \ T) ≤ k)
    (c₃ : #(A \ P) + #T ≤ k) (c₄ : #(A \ P) + #(B \ T) ≤ k) : False := by
  obtain ⟨e₂, h₂, d₂⟩ := ha (P ∪ B \ T) ((card_union_le _ _).trans c₂)
  obtain ⟨e₃, h₃, d₃⟩ := ha (A \ P ∪ T) ((card_union_le _ _).trans c₃)
  obtain ⟨e₄, h₄, d₄⟩ := ha (A \ P ∪ B \ T) ((card_union_le _ _).trans c₄)
  obtain ⟨x, y, h⟩ := h6 ![A, B, e₁, e₂, e₃, e₄] (by simp [Fin.forall_fin_succ, *])
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true] at h
  simp only [disjoint_left, mem_union, mem_sdiff] at hAB d₁ d₂ d₃ d₄
  have hx := @hAB x; have hy := @hAB y
  have a₁ := @d₁ x; have a₂ := @d₂ x; have a₃ := @d₃ x; have a₄ := @d₄ x
  have b₁ := @d₁ y; have b₂ := @d₂ y; have b₃ := @d₃ y; have b₄ := @d₄ y
  clear hAB d₁ d₂ d₃ d₄
  grind

/-- The upper bound for `k = 2 * m`. -/
lemma even_case (h6 : Six F) (hu : ∀ e ∈ F, #e = 2 * m) (ha : Avoid F (2 * m)) : False := by
  obtain ⟨A, hA, -⟩ := ha ∅ (by simp)
  obtain ⟨B, hB, hAB⟩ := ha A (hu A hA).le
  obtain ⟨P, -, hP, hP'⟩ := cut (A := A) (n := m) (by grind)
  obtain ⟨T, -, hT, hT'⟩ := cut (A := B) (n := m) (by grind)
  rw [hu _ hA] at hP'
  rw [hu _ hB] at hT'
  obtain ⟨e₁, h₁, d₁⟩ := ha (P ∪ T) ((card_union_le _ _).trans (by omega))
  exact grid h6 ha hA hB hAB h₁ d₁ (by omega) (by omega) (by omega)

/-- If `P` survives every exchange that moves a set towards `K`, then `P` holds for `K`. -/
lemma walk {P : Finset V → Prop} {K : Finset V} (hc : ∀ X, P X → #X = #K)
    (step : ∀ X, P X → ∀ y ∈ K \ X, ∀ u ∈ X \ K, P (insert y (X.erase u)))
    (X : Finset V) (hX : P X) : P K := by
  induction h : #(K \ X) using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hK : X = K
    · exact hK ▸ hX
    obtain ⟨y, hy⟩ : (K \ X).Nonempty :=
      sdiff_nonempty.2 fun hs => hK (eq_of_subset_of_card_le hs (hc X hX).le).symm
    obtain ⟨u, hu⟩ : (X \ K).Nonempty :=
      sdiff_nonempty.2 fun hs => hK (eq_of_subset_of_card_le hs (hc X hX).ge)
    refine ih _ (h ▸ card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨y, hy, by simp⟩)) _
      (step X hX y hy u hu) rfl
    intro v hv; grind

section Odd

variable (h6 : Six F) (hu : ∀ e ∈ F, #e = 2 * m + 1) (ha : Avoid F (2 * m + 1))

include h6 hu ha

/-- An edge shares at least `m + 1` points with one of two disjoint edges. -/
lemma large_inter {A B E : Finset V} (hA : A ∈ F) (hB : B ∈ F) (hE : E ∈ F) (hAB : Disjoint A B)
    (h : #(B ∩ E) ≤ m) : m + 1 ≤ #(A ∩ E) := by
  by_contra! hc
  have a1 := card_sdiff_add_card_inter A E
  have b1 := card_sdiff_add_card_inter B E
  rw [hu _ hA] at a1
  rw [hu _ hB] at b1
  obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq (s := A \ E) (n := m + 1) (by omega)
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := B \ E) (n := m + 1) (by omega)
  have h1 := card_sdiff_of_subset (hP.trans sdiff_subset)
  have h2 := card_sdiff_of_subset (hT.trans sdiff_subset)
  rw [hu _ hA] at h1
  rw [hu _ hB] at h2
  exact grid h6 ha hA hB hAB hE (disjoint_union_left.2 ⟨disjoint_of_subset_left hP sdiff_disjoint,
    disjoint_of_subset_left hT sdiff_disjoint⟩) (by omega) (by omega) (by omega)

/-- Every edge shares exactly `m + 1` points with some edge. -/
lemma exists_inter {A : Finset V} (hA : A ∈ F) : ∃ E ∈ F, #(A ∩ E) = m + 1 := by
  obtain ⟨B, hB, hAB⟩ := ha A (hu A hA).le
  obtain ⟨P, -, hP, hP'⟩ := cut (A := A) (n := m) (by grind)
  obtain ⟨T, -, hT, hT'⟩ := cut (A := B) (n := m + 1) (by grind)
  rw [hu _ hA] at hP'
  rw [hu _ hB] at hT'
  obtain ⟨E, hE, hd⟩ := ha (P ∪ T) ((card_union_le _ _).trans (by omega))
  obtain ⟨hPE, hTE⟩ := disjoint_union_left.1 hd
  have h3 := card_inter_le (B := B) hTE
  have h4 := card_inter_le (B := A) hPE
  exact ⟨E, hE, le_antisymm (by omega) (large_inter h6 hu ha hA hB hE hAB (by omega))⟩

omit h6 ha in
/-- If `A` and `E` share `m + 1` points, `A \ E` and one shared point are `m + 1` points. -/
lemma card_insert_sdiff {A E : Finset V} (hA : A ∈ F) (h : #(A ∩ E) = m + 1) {z : V}
    (hz : z ∈ E) : #(insert z (A \ E)) = m + 1 := by
  have := card_sdiff_add_card_inter A E
  rw [hu _ hA] at this
  rw [card_insert_of_notMem (by grind)]; omega

/-- If `A` and `E` share `m + 1` points, one of them and the symmetric difference form an edge. -/
lemma symm_edge {A E : Finset V} (hA : A ∈ F) (hE : E ∈ F) (h : #(A ∩ E) = m + 1) {z : V}
    (hz : z ∈ A ∩ E) : insert z (A \ E ∪ E \ A) ∈ F := by
  have key {A E B G T : Finset V} (hA : A ∈ F) (hB : B ∈ F) (hG : G ∈ F) (hAB : Disjoint A B)
      (h : #(A ∩ E) = m + 1) (hz : z ∈ A ∩ E) (hT : T ⊆ B) (hTc : #T = m + 1)
      (hd : Disjoint ((A ∩ E).erase z ∪ T) G) : insert z (A \ E) ⊆ G := by
    obtain ⟨hQG, hTG⟩ := disjoint_union_left.1 hd
    have h2 := card_sdiff_of_subset hT
    rw [hu _ hB] at h2
    have h3 := card_inter_le (B := B) hTG
    have h4 := large_inter h6 hu ha hA hB hG hAB (by omega)
    have h5 : A ∩ G ⊆ insert z (A \ E) := fun x hx => by
      simp only [disjoint_left] at hQG; grind
    have h6 := card_insert_sdiff hu hA h (mem_inter.1 hz).2
    rw [← eq_of_subset_of_card_le h5 (by omega)]
    exact inter_subset_right
  have hA' := card_sdiff_add_card_inter A E
  have hE' := card_sdiff_add_card_inter E A
  rw [inter_comm] at hE'
  rw [hu _ hA] at hA'
  rw [hu _ hE] at hE'
  obtain ⟨B, hB, hAB⟩ := ha A (hu A hA).le
  obtain ⟨D, hD, hED⟩ := ha E (hu E hE).le
  have h1 := card_inter_le (B := A) hED
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq
    (large_inter h6 hu ha hB hA hD hAB.symm (by omega))
  have hQ : #((A ∩ E).erase z) = m := by rw [card_erase_of_mem hz]; omega
  obtain ⟨G, hG, hd⟩ := ha ((A ∩ E).erase z ∪ T) ((card_union_le _ _).trans (by omega))
  have g1 := key hA hB hG hAB h hz (hT.trans inter_subset_left) hTc hd
  have g2 := key hE hD hG hED (by rwa [inter_comm]) (by rwa [inter_comm])
    (hT.trans inter_subset_right) hTc (by rwa [inter_comm E])
  have hs : insert z (A \ E ∪ E \ A) ⊆ G := fun v hv => by
    have a := @g1 v; have b := @g2 v; clear * - hv a b; grind
  rwa [eq_of_subset_of_card_le hs]
  rw [hu _ hG, card_insert_of_notMem (by grind),
    card_union_of_disjoint (disjoint_left.2 (by grind))]
  omega

/-- In `E`, a shared point can be replaced by a point of `A`. -/
lemma swap {A E : Finset V} (hA : A ∈ F) (hE : E ∈ F) (h : #(A ∩ E) = m + 1) {z x : V}
    (hz : z ∈ A ∩ E) (hx : x ∈ A \ E) : insert x (E.erase z) ∈ F := by
  have hG := symm_edge h6 hu ha hA hE h hz
  have h1 : A ∩ insert z (A \ E ∪ E \ A) = insert z (A \ E) := by grind
  have h2 := symm_edge h6 hu ha hA hG (z := x)
    (h1 ▸ card_insert_sdiff hu hA h (mem_inter.1 hz).2) (by grind)
  convert h2 using 1
  grind

/-- If `A` and `E` share `m + 1` points, all `(2 * m + 1)`-subsets of `A ∪ E` are edges. -/
lemma full_union {A E : Finset V} (hA : A ∈ F) (hE : E ∈ F) (h : #(A ∩ E) = m + 1) :
    Full F m (A ∪ E) := by
  intro K hK hKc
  have one {X Y : Finset V} (hX : X ∈ F) (hY : Y ∈ F) (h : #(X ∩ Y) = m + 1) {z y : V}
      (hz : z ∈ X ∩ Y) (hy : y ∈ Y \ X) : insert y (X.erase z) ∈ F ∧
        #(insert y (X.erase z) ∩ Y) = m + 1 ∧ insert y (X.erase z) ∪ Y = X ∪ Y := by
    refine ⟨swap h6 hu ha hY hX (by rwa [inter_comm]) (by rwa [inter_comm]) hy, ?_, by grind⟩
    rw [show insert y (X.erase z) ∩ Y = insert y ((X ∩ Y).erase z) by grind,
      card_exchange hz (by grind), h]
  refine (walk (P := fun X => X ∈ F ∧ ∃ Y ∈ F, #(X ∩ Y) = m + 1 ∧ X ∪ Y = A ∪ E)
    (fun X hX => (hu X hX.1).trans hKc.symm) ?_ A ⟨hA, E, hE, h, rfl⟩).1
  rintro X ⟨hX, Y, hY, hXY, hW⟩ y hy z hz
  by_cases hzY : z ∈ Y
  · obtain ⟨h1, h2, h3⟩ := one hX hY hXY (z := z) (y := y) (by grind) (by grind)
    exact ⟨h1, Y, hY, h2, h3.trans hW⟩
  · obtain ⟨a, haXY⟩ := card_pos.1 (by omega : 0 < #(X ∩ Y))
    obtain ⟨h1, h2, h3⟩ := one hY hX (by rwa [inter_comm]) (z := a) (y := z)
      (by rwa [inter_comm]) (by grind)
    obtain ⟨g1, g2, g3⟩ := one hX h1 (by rwa [inter_comm]) (z := z) (y := y) (by grind) (by grind)
    exact ⟨g1, _, h1, g2, g3.trans (by rw [union_comm, h3, union_comm, hW])⟩

/-- A full set can be extended by a point of an edge that shares at least `m + 1` points with it. -/
lemma full_insert (hm : 1 ≤ m) {W D : Finset V} (hW : Full F m W) (hWc : 3 * m + 1 ≤ #W)
    (hD : D ∈ F) {d : V} (hdD : d ∈ D) (hdW : d ∉ W) (h : m + 1 ≤ #(D ∩ W)) :
    Full F m (insert d W) := by
  intro K hK hKc
  by_cases hdK : d ∈ K
  swap
  · exact hW K (fun x hx => by grind) hKc
  refine (walk (P := fun D => D ∈ F ∧ d ∈ D ∧ m + 1 ≤ #(D ∩ W))
    (fun X hX => (hu X hX.1).trans hKc.symm) ?_ D ⟨hD, hdD, h⟩).1
  rintro D ⟨hD, hdD, h⟩ y hy u hu'
  refine ⟨?_, by grind, ?_⟩
  · obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq h
    have h1 : #(D ∩ W) ≤ 2 * m := by
      have : #(D ∩ W) ≤ #(D.erase d) := card_le_card fun x hx => by grind
      rwa [card_erase_of_mem hdD, hu D hD] at this
    have h2 := card_sdiff_add_card_inter W D
    rw [inter_comm] at h2
    obtain ⟨J, hyJ, hJ, hJc⟩ := exists_subsuperset_card_eq (s := {y}) (t := W \ D) (n := m)
      (by grind) (by simpa) (by omega)
    have hIJ : Disjoint I J := disjoint_left.2 fun x hx hx' => by grind
    have hX : I ∪ J ∈ F := hW _ (by grind) (by rw [card_union_of_disjoint hIJ]; omega)
    exact full_union h6 hu ha hX hD (by rwa [show (I ∪ J) ∩ D = I by grind]) _ (by grind)
      (by rw [card_exchange (by grind) (by grind), hu D hD])
  · have h3 : insert y ((D ∩ W).erase u) ⊆ insert y (D.erase u) ∩ W := by grind
    refine le_trans ?_ (card_le_card h3)
    rw [card_insert_of_notMem (by grind)]
    have := pred_card_le_card_erase (s := D ∩ W) (a := u)
    omega

omit hu ha in
/-- No edge avoids a full set of `3 * m + 1` points. -/
lemma full_disjoint (hm : 1 ≤ m) {W D : Finset V} (hW : Full F m W) (hWc : #W = 3 * m + 1)
    (hD : D ∈ F) (hd : Disjoint W D) : False := by
  obtain ⟨M₁, h₁, c₁, r₁⟩ := cut (A := W) (n := m) (by omega)
  obtain ⟨M₂, h₂, c₂, r₂⟩ := cut (A := W \ M₁) (n := m) (by omega)
  obtain ⟨M₃, h₃, c₃, r₃⟩ := cut (A := (W \ M₁) \ M₂) (n := m) (by omega)
  obtain ⟨M₄, h₄, h₄', c₄⟩ := exists_subsuperset_card_eq (s := ((W \ M₁) \ M₂) \ M₃) (t := W)
    (n := m) (by grind) (by omega) (by omega)
  have e {M : Finset V} (hM : M ⊆ W) (c : #M = m) : W \ M ∈ F :=
    hW _ sdiff_subset (by rw [card_sdiff_of_subset hM]; omega)
  obtain ⟨x, y, h⟩ := h6 ![D, D, W \ M₁, W \ M₂, W \ M₃, W \ M₄] (by
    simp [Fin.forall_fin_succ, hD, e h₁ c₁, e (h₂.trans sdiff_subset) c₂,
      e (h₃.trans (sdiff_subset.trans sdiff_subset)) c₃, e h₄' c₄])
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.forall_iff, and_true] at h
  rw [disjoint_left] at hd
  have hx := @hd x; have hy := @hd y; have h4x := @h₄ x; have h4y := @h₄ y
  simp only [mem_sdiff] at h h4x h4y
  clear hd e
  grind

/-- The edges that miss each point: the ten blocks of a 2-(6,3,2) design, as binary numbers. -/
def ty : Fin 6 ⊕ Fin 4 → ℕ := Sum.elim ![11, 21, 49, 38, 26, 44] ![7, 41, 50, 28]

omit hu ha in
/-- No full set has `4 * m + 2` points. -/
lemma full_card_ne (hm : 1 ≤ m) {W : Finset V} (hW : Full F m W) (hWc : #W = 4 * m + 2) :
    False := by
  obtain ⟨g⟩ : Nonempty (Fin 6 ⊕ Fin 4 × Fin (m - 1) ≃ W) :=
    Fintype.card_eq.1 (by simp [hWc]; omega)
  let t : Fin 6 ⊕ Fin 4 × Fin (m - 1) → ℕ := ty ∘ Sum.map id Prod.fst
  let ι : Fin 6 ⊕ Fin 4 × Fin (m - 1) ↪ V := g.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨x, y, h⟩ := h6 (fun i => (univ.filter fun p => (t p).testBit i = false).map ι) fun i => by
    refine hW _ (fun v hv => ?_) ?_
    · obtain ⟨p, -, rfl⟩ := mem_map.1 hv
      exact (g p).2
    · rw [card_map, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
      have h1 : ∀ i : Fin 6, (∑ a, if (ty (.inl a)).testBit i = false then 1 else 0) = 3 := by
        decide
      have h2 : ∀ i : Fin 6, (∑ a, if (ty (.inr a)).testBit i = false then 1 else 0) = 2 := by
        decide
      refine (congrArg₂ (· + ·) (h1 i) (sum_congr rfl fun _ _ => h2 i)).trans ?_
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
  have key : ∀ a b, ∃ i : Fin 6, (ty a).testBit i ∧ (ty b).testBit i := by decide
  have hx (v : V) : ∃ a, ∀ i : Fin 6, (ty a).testBit i →
      v ∉ (univ.filter fun p => (t p).testBit i = false).map ι := by
    by_cases hv : ∃ p, ι p = v
    · obtain ⟨p, rfl⟩ := hv
      exact ⟨Sum.map id Prod.fst p, fun i hi => by simpa [t] using hi⟩
    · exact ⟨.inl 0, fun i _ hc => hv (by obtain ⟨p, -, hp⟩ := mem_map.1 hc; exact ⟨p, hp⟩)⟩
  obtain ⟨a, ha⟩ := hx x
  obtain ⟨b, hb⟩ := hx y
  obtain ⟨i, h1, h2⟩ := key a b
  exact (h i).elim (ha i h1) (hb i h2)

/-- Full sets with fewer than `4 * m + 2` points can be enlarged. -/
lemma full_step (hm : 1 ≤ m) {W : Finset V} (hW : Full F m W) (h₁ : 3 * m + 1 ≤ #W)
    (h₂ : #W ≤ 4 * m + 1) : ∃ d ∉ W, Full F m (insert d W) := by
  obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq (s := W) (n := 2 * m + 1) (by omega)
  obtain ⟨D, hD, hXD⟩ := ha X hXc.le
  have h3 := card_inter_le (B := W) hXD
  rw [card_sdiff_of_subset hX, inter_comm] at h3
  obtain ⟨d, hdD, hdW⟩ : ∃ d ∈ D, d ∉ W := by
    by_contra! hc
    rw [inter_eq_left.2 hc, hu D hD] at h3; omega
  refine ⟨d, hdW, ?_⟩
  by_cases h4 : m + 1 ≤ #(D ∩ W)
  · exact full_insert h6 hu ha hm hW h₁ hD hdD hdW h4
  obtain ⟨E, hE, hDE⟩ := exists_inter h6 hu ha hD
  have hW' := full_union h6 hu ha hD hE hDE
  have h5 := card_union_add_card_inter D E
  rw [hu D hD, hu E hE] at h5
  by_cases h6' : m + 1 ≤ #((D ∪ E) ∩ W)
  · obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq h6'
    obtain ⟨K, hIK, hK, hKc⟩ := exists_subsuperset_card_eq (s := insert d I) (t := D ∪ E)
      (n := 2 * m + 1) (by grind) ((card_insert_le _ _).trans (by omega)) (by omega)
    exact full_insert h6 hu ha hm hW h₁ (hW' K hK hKc) (d := d) (by grind) hdW
      (hIc.ge.trans (card_le_card (by grind)))
  · have h7 := card_sdiff_add_card_inter (D ∪ E) W
    obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq (s := (D ∪ E) \ W) (n := 2 * m + 1) (by omega)
    obtain ⟨W₀, hW₀, hWc⟩ := exists_subset_card_eq h₁
    refine (full_disjoint h6 hm (fun L hL => hW L (hL.trans hW₀)) hWc
      (hW' K (hK.trans sdiff_subset) hKc) (disjoint_left.2 fun x hx hx' => ?_)).elim
    grind

/-- The upper bound for `k = 2 * m + 1`. -/
lemma odd_case (hm : 1 ≤ m) : False := by
  have h : ∀ n ≤ m + 1, ∃ W, #W = 3 * m + 1 + n ∧ Full F m W := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨A, hA, -⟩ := ha ∅ (by simp)
      obtain ⟨E, hE, h⟩ := exists_inter h6 hu ha hA
      refine ⟨A ∪ E, ?_, full_union h6 hu ha hA hE h⟩
      have := card_union_add_card_inter A E
      rw [hu A hA, hu E hE] at this; omega
    | succ n ih =>
      intro h
      obtain ⟨W, hWc, hW⟩ := ih (by omega)
      obtain ⟨d, hd, hW'⟩ := full_step h6 hu ha hm hW (by omega) (by omega)
      exact ⟨_, by rw [card_insert_of_notMem hd, hWc, add_assoc], hW'⟩
  obtain ⟨W, hWc, hW⟩ := h _ le_rfl
  exact full_card_ne h6 hm hW (by omega)

end Odd

/-- Six `k`-subsets of `2 * k - 1` points are met by two points. -/
lemma complete_six {k : ℕ} (hk : 2 ≤ k) (E : Finset (Finset (Fin (2 * k - 1))))
    (hu : ∀ e ∈ E, #e = k) (hE : #E ≤ 6) :
    (E : Set (Finset (Fin (2 * k - 1)))).HasFiniteTransversal 2 := by
  by_contra hno
  have h2 (x y) : ∃ e ∈ E, x ∉ e ∧ y ∉ e := by
    by_contra! hc
    exact hno ⟨{x, y}, card_le_two, fun e he => by
      by_cases hx : x ∈ e
      · exact ⟨x, by simp, hx⟩
      · exact ⟨y, by simp, hc e he hx⟩⟩
  have hc {e} (he : e ∈ E) : #eᶜ = k - 1 := by
    rw [card_compl, hu e he, Fintype.card_fin]; omega
  have h3 (x) : 3 ≤ #(E.filter fun e => x ∉ e) := by
    by_contra! hlt
    have hs : (univ : Finset (Fin (2 * k - 1))).erase x ⊆
        (E.filter fun e => x ∉ e).biUnion fun e => eᶜ.erase x := fun y hy => by
      obtain ⟨e, he, h1, h2⟩ := h2 x y
      simp only [mem_biUnion, mem_filter, mem_erase, mem_compl]
      exact ⟨e, ⟨he, h1⟩, ne_of_mem_erase hy, h2⟩
    have h4 := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ (k - 2) fun e he => by
      obtain ⟨he, hx⟩ := mem_filter.1 he
      rw [card_erase_of_mem (mem_compl.2 hx), hc he]; omega)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h4
    have := h4.trans (Nat.mul_le_mul_right (k - 2) (Nat.lt_succ_iff.1 hlt))
    omega
  have h4 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := E)
    fun (x : Fin (2 * k - 1)) e => x ∉ e
  have h5 : ∑ e ∈ E, #(univ.filter fun x => x ∉ e) = #E * (k - 1) :=
    sum_const_nat fun e he => by rw [← hc he]; congr 1; ext; simp
  have h6 : #(univ : Finset (Fin (2 * k - 1))) * 3 ≤ _ := card_nsmul_le_sum _ _ 3 fun x _ => h3 x
  simp only [bipartiteAbove, bipartiteBelow] at h4
  rw [h4, h5, card_univ, Fintype.card_fin] at h6
  have := h6.trans (Nat.mul_le_mul_right (k - 1) hE)
  omega

end SixTwo

/-!
# Erdős problem 644: `f(4m, 7) ≥ 3m + 1` for `m ≥ 4`

Fon-Der-Flaass, Kostochka and Woodall (Discrete Math. 207 (1999), 277-284, Theorem 1) prove this
for `m ≥ 10` and remark that it holds for `m ≥ 4`. The family is theirs: all `4m`-subsets of
`7m + 1` points that meet a fixed `4m`-set `X` in an odd number of points.

The proof of property (7, 2) is different. Suppose seven edges have no two point transversal. Give
each point the set of edges that miss it (its type). Any two types meet, every edge is missed by
`3m + 1` points, and each point is missed by at least three edges. Any odd set of edges is met
evenly by the type of a point of `X` and by the type of a point outside `X`. Some point is missed by
exactly three edges; number these first. A case tree on which types occur, checked by the kernel,
shows that this is impossible. Its leaves are weightings of the seven edges, which contradict the
counts as `m ≥ 4`, and Fano planes, where the parity condition for the seven lines asks for 14 while
the counts allow only 12.
-/

namespace FourM

/-- `dot n c T` adds those of the last `n` decimal digits of `c` where `T` has a binary one. -/
def dot : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, c, T => c % 10 * (T % 2) + dot n (c / 10) (T / 2)

/-- Case tree: a weight leaf, a Fano plane leaf, or a branch on whether the type `T` occurs. -/
inductive Tree
  | l (c : ℕ)
  | f (L : List ℕ)
  | b (T : ℕ) (u v : Tree)

/-- Checks that no counting data with all types in `al` can exist. -/
def Tree.check : Tree → List ℕ → Bool
  | l c, al => al.all fun T => decide (13 * dot 7 c 127 < 29 * dot 7 c T)
  | f L, al => decide (L.length = 7) && (L.all fun q => decide (dot 7 q 127 % 2 = 1)) &&
      al.all fun T => decide
        ((L.map fun q => 1 - dot 7 q T % 2).sum + 9 ≤ 3 * dot 7 1111111 T)
  | b T u v, al =>
    u.check (al.filter fun S => S &&& T != 0) && v.check (al.filter fun S => S != T)

/-- The types that can occur once type `7 = {0, 1, 2}` occurs. -/
def start : List ℕ :=
  (List.range 128).filter fun T => decide (3 ≤ dot 7 1111111 T) && (T &&& 7 != 0)

open FourM.Tree in
/-- The case tree, found by computer search. -/
def tree : Tree :=
  b 26 (b 98 (b 41 (b 52 (b 76 (b 81 (f [111, 11010, 101001, 110100, 1001100, 1010001, 1100010])
  (l 1212221)) (b 81 (l 1221122) (l 1322232))) (b 76 (b 81 (l 2112122) (l 2213232)) (b 81 (l
  2222133) (l 1212122)))) (b 44 (b 73 (b 84 (b 49 (f [111, 11010, 101100, 110001, 1001001,
  1010100, 1100010]) (l 2112221)) (b 49 (l 1212122) (l 2213232))) (b 49 (b 84 (l 1221221) (l
  1322232)) (b 84 (l 2222331) (l 1212221)))) (b 73 (b 49 (b 84 (l 2121122) (l 2222133)) (b 84 (l
  3122232) (l 2112122))) (b 76 (b 52 (b 81 (l 2121221) (l 2222331)) (b 81 (l 3122232) (l
  2122231))) (b 84 (b 49 (l 2231232) (l 2121221)) (b 49 (l 1221122) (b 81 (b 52 (l 2231232) (l
  3232243)) (l 2332352)))))))) (b 41 (b 76 (b 52 (b 81 (l 1122212) (l 1223322)) (b 81 (l
  2123223) (l 1112222))) (b 52 (b 81 (l 1232223) (l 111111)) (b 81 (l 1122122) (b 28 (b 50 (b 74
  (l 1223232) (l 111111)) (b 74 (l 1112222) (l 1324334))) (b 21 (b 73 (b 44 (l 1223223) (l
  1122223)) (l 1323344)) (l 1212122)))))) (b 44 (b 49 (b 73 (b 84 (l 1122212) (l 1223223)) (b 84
  (l 1232322) (l 111111))) (b 73 (b 35 (l 1112222) (b 21 (l 2123322) (b 84 (l 2123322) (l
  2113222)))) (b 35 (b 74 (b 25 (l 1223232) (l 1212232)) (l 1233443)) (l 1122221)))) (b 76 (b 52
  (b 42 (l 1122221) (b 38 (l 2122321) (l 2132322))) (b 38 (b 21 (l 2122332) (l 2112221)) (b 42
  (l 2123232) (l 1011111)))) (b 38 (b 84 (b 74 (b 13 (l 2122332) (l 2122231)) (l 1121222)) (b 49
  (b 28 (l 1243343) (b 52 (l 1243343) (b 13 (l 1222233) (l 1221232)))) (b 52 (b 13 (l 1222332)
  (l 2343453)) (l 1122232)))) (b 52 (b 42 (b 70 (b 13 (l 1222332) (l 1222231)) (l 1243343)) (l
  1121222)) (b 84 (b 50 (b 49 (l 2131222) (l 2132232)) (b 49 (l 2132223) (l 1011111))) (b 49 (l
  1122122) (b 21 (b 50 (l 1121222) (l 2133344)) (b 81 (b 50 (b 28 (l 2132232) (l 2122132)) (l
  2133344)) (b 50 (l 1122232) (b 28 (l 2123232) (l 3234354))))))))))))) (b 84 (b 25 (b 50 (b 14
  (b 44 (b 74 (l 1122221) (l 1232322)) (b 74 (l 2132232) (l 1121222))) (b 44 (b 74 (b 97 (f
  [111, 11001, 101100, 110010, 1001010, 1010100, 1100001]) (l 1122221)) (l 1221212)) (b 74 (b 97
  (l 2121122) (l 2132232)) (b 97 (l 2231223) (l 1121222))))) (b 44 (b 74 (b 97 (l 2112212) (l
  2123322)) (b 97 (l 2222313) (l 1122212))) (b 74 (b 97 (l 3122223) (l 1011111)) (b 97 (l
  2121212) (b 52 (b 49 (l 1121222) (b 82 (l 2132322) (l 3243534))) (b 49 (l 2121212) (l
  3132434))))))) (b 50 (b 14 (b 67 (b 74 (l 2221231) (l 2221332)) (b 74 (b 19 (l 2122231) (l
  2222331)) (l 1221221))) (b 44 (b 74 (b 97 (l 2211221) (l 2222331)) (b 97 (l 2321322) (l
  1221221))) (b 74 (b 28 (l 2121221) (l 3221232)) (b 28 (l 2231322) (l 1110111))))) (b 28 (b 49
  (b 82 (b 73 (l 2121212) (l 2231322)) (b 73 (b 44 (l 2222313) (l 2121212)) (l 1221212))) (b 19
  (b 73 (b 37 (l 2122323) (l 1011111)) (b 74 (l 3132443) (l 2121322))) (b 73 (b 82 (l 3122322)
  (l 2112212)) (b 82 (l 2121221) (b 81 (b 74 (l 3122322) (l 3232423)) (l 3223532)))))) (b 44 (b
  49 (b 73 (l 2211212) (b 98 (l 2321322) (l 2221312))) (b 74 (b 97 (l 3212322) (l 2112221)) (b
  73 (b 98 (l 3212322) (l 2212312)) (l 2211322)))) (b 49 (b 73 (b 98 (l 3221223) (l 2121212)) (b
  13 (l 2221323) (l 1110111))) (b 73 (l 2111222) (b 74 (l 2111222) (b 19 (b 14 (b 82 (l 2221332)
  (l 3321544)) (b 13 (l 2221323) (l 1110111))) (b 14 (b 82 (l 4332543) (l 2211322)) (b 13 (l
  4332534) (l 3221322))))))))))) (b 52 (b 82 (b 28 (b 25 (b 42 (b 76 (l 1122221) (l 1232232)) (b
  76 (l 2132322) (l 1121222))) (b 42 (b 76 (l 2222331) (l 1221221)) (b 49 (l 2231322) (l
  2121221)))) (b 25 (b 76 (b 42 (b 97 (f [111, 11001, 101010, 110100, 1001100, 1010010,
  1100001]) (l 1122221)) (b 97 (l 2121212) (l 2132322))) (b 42 (b 97 (l 1221122) (l 1232232)) (b
  14 (l 1121222) (l 2231223)))) (b 76 (b 42 (l 2211221) (b 97 (l 3221322) (l 2121221))) (b 14 (b
  42 (l 2221231) (l 2221332)) (b 42 (l 2321232) (l 1110111)))))) (b 28 (b 81 (b 50 (b 70 (l
  2231322) (l 1221212)) (b 70 (l 2121322) (b 19 (l 2343435) (b 76 (b 41 (l 2222313) (l 2122312))
  (l 1221212))))) (b 25 (b 50 (l 111111) (b 19 (l 1323434) (b 42 (l 1334423) (l 1222312)))) (b
  19 (b 41 (b 50 (l 111111) (l 1323434)) (b 42 (l 1332443) (l 1221322))) (b 50 (b 41 (l 1322322)
  (l 1221221)) (b 49 (b 42 (l 1322322) (l 1222312)) (l 1212322)))))) (b 25 (b 76 (b 42 (b 97 (l
  1212212) (l 1223322)) (b 14 (l 1222312) (b 22 (l 2122312) (l 2222313)))) (b 42 (b 14 (l
  111111) (l 1432334)) (b 14 (l 1332434) (l 1221212)))) (b 81 (b 76 (b 98 (b 22 (l 3221322) (l
  2211212)) (b 41 (l 2222313) (l 2221312))) (b 13 (b 70 (l 2221323) (l 1221212)) (b 41 (l
  2321223) (l 1110111)))) (b 76 (b 21 (b 41 (l 2212312) (l 2211322)) (b 22 (l 2212321) (l
  2312322))) (l 1211222)))))) (b 25 (b 76 (b 22 (b 42 (b 82 (l 2123232) (l 1112222)) (b 44 (l
  1112222) (b 82 (l 1011111) (l 3123434)))) (b 82 (b 42 (b 28 (l 2123232) (l 2112122)) (b 14 (l
  1011111) (l 4133324))) (b 81 (l 2112212) (b 67 (b 21 (l 2112223) (l 2213223)) (b 42 (b 97 (l
  2213223) (l 1213222)) (l 2112212)))))) (b 28 (b 82 (b 42 (l 1122122) (b 50 (l 1122122) (b 14
  (l 1011111) (l 3143234)))) (b 50 (b 74 (b 81 (l 1122122) (l 1223232)) (b 81 (l 1232223) (l
  111111))) (b 42 (b 22 (b 74 (l 1223232) (l 111111)) (b 49 (l 1223223) (l 1112222))) (b 74 (b
  44 (l 1112222) (l 2134334)) (l 1122212))))) (b 44 (b 50 (b 74 (b 22 (l 1223232) (l 1212122))
  (b 14 (l 111111) (l 1432334))) (b 22 (b 74 (l 1112222) (l 1323445)) (b 74 (l 2213223) (l
  1212223)))) (b 22 (b 42 (b 74 (l 1122232) (b 82 (l 1222132) (l 1222233))) (b 74 (b 13 (l
  2122233) (b 69 (l 2122233) (l 2122132))) (l 1121222))) (b 82 (b 42 (b 49 (l 2222133) (b 50 (b
  14 (l 2233243) (l 2222133)) (l 2112122))) (b 14 (b 50 (l 1122232) (l 2122233)) (l 2121122)))
  (b 50 (b 14 (b 21 (l 1222233) (l 1212122)) (b 74 (l 2222133) (l 1222123))) (b 74 (l 2112122)
  (b 14 (l 1212223) (l 2323235))))))))) (b 28 (b 82 (b 49 (b 42 (b 73 (b 100 (f [111, 11100,
  101010, 110001, 1001001, 1010010, 1100100]) (l 1122122)) (b 100 (l 1221221) (l 1232232))) (b
  73 (b 100 (l 2121212) (l 2132223)) (b 100 (l 2231322) (l 1121222)))) (b 42 (b 73 (b 100 (l
  2112221) (l 2123232)) (b 100 (l 2222331) (l 2122231))) (b 73 (b 100 (l 3122322) (l 1011111))
  (b 100 (l 2121221) (b 50 (b 81 (l 2132232) (l 1122232)) (l 3132443)))))) (b 50 (b 81 (b 100 (b
  74 (b 41 (f [111, 11100, 101001, 110010, 1001010, 1010001, 1100100]) (l 2121221)) (b 41 (l
  1221212) (l 2231322))) (b 41 (b 74 (l 1122122) (l 1232223)) (b 74 (l 2132232) (l 1121222))))
  (b 74 (b 100 (l 1212221) (b 41 (l 1223232) (l 1222231))) (b 100 (b 41 (l 1322322) (l 1221221))
  (b 41 (l 111111) (l 1332443))))) (b 49 (b 42 (b 22 (b 19 (l 111111) (l 1423433)) (b 19 (l
  1324334) (l 1212212))) (b 81 (b 22 (b 100 (l 4453635) (l 3354546)) (b 100 (l 2222313) (l
  2233324))) (b 73 (b 100 (l 2222313) (l 1222213)) (b 100 (l 1222312) (l 1222323))))) (b 81 (b
  41 (b 100 (l 2112212) (b 74 (l 2123223) (l 2122213))) (b 19 (l 3123434) (b 74 (l 4123433) (b
  11 (l 2122323) (l 2122312))))) (b 19 (l 1112222) (b 21 (b 41 (l 3324534) (l 2112322)) (b 41 (l
  2213322) (b 73 (l 2213322) (l 3324543))))))))) (b 82 (b 14 (b 21 (b 50 (l 3321454) (l
  2111222)) (b 73 (b 19 (l 2112232) (l 3212232)) (b 76 (l 4323453) (l 2211232)))) (b 73 (b 21 (b
  76 (l 2111222) (b 100 (l 3221223) (l 2121223))) (b 49 (l 2211122) (b 19 (l 2112122) (b 42 (l
  3212232) (l 5323344))))) (b 76 (b 21 (l 2111222) (b 81 (l 2111222) (b 97 (l 3212232) (l
  4323453)))) (b 21 (l 3321344) (b 100 (b 49 (b 81 (l 1110111) (l 3421343)) (b 81 (l 3221232) (l
  2211232))) (b 69 (b 49 (l 2221233) (l 4332354)) (l 2221132))))))) (b 19 (b 22 (b 42 (b 49 (l
  1211222) (l 1212232)) (b 74 (b 50 (l 2121232) (l 2111222)) (b 98 (l 1120232) (l 1121233)))) (b
  50 (b 21 (b 14 (l 1323454) (b 70 (l 2221233) (l 1221223))) (b 81 (l 2211122) (b 49 (l 2322233)
  (l 3423354)))) (b 81 (b 74 (l 4323345) (l 2211223)) (b 21 (l 1111223) (b 49 (l 3423345) (l
  2212233)))))) (b 49 (b 22 (b 42 (l 1211222) (b 98 (b 81 (l 3321344) (l 1211222)) (b 44 (l
  1211222) (b 50 (l 3321344) (l 3321445))))) (b 50 (b 81 (b 100 (l 2321223) (l 2221123)) (l
  1211222)) (b 42 (l 2312223) (b 38 (l 1211222) (b 44 (b 98 (l 2312223) (l 2212213)) (l
  2211223)))))) (b 22 (b 81 (b 50 (b 74 (b 11 (l 3232243) (l 3221232)) (l 3321344)) (l 2111222))
  (b 21 (b 50 (l 1211222) (l 2212433)) (b 50 (l 3423453) (l 2212332)))) (b 50 (b 21 (b 81 (b 70
  (l 3321344) (b 100 (l 2321223) (l 2332234))) (l 1211222)) (b 81 (l 2211122) (l 2312232))) (b
  81 (b 98 (l 3212223) (b 74 (l 3212223) (l 4323435))) (b 21 (l 2212323) (l 1101111))))))))))))

/-- The kernel evaluates the checker on the case tree. -/
theorem tree_check : tree.check start = true := by decide +kernel

/-- The binary number with digits `a`. -/
def mask (a : Fin 7 → ℕ) : ℕ :=
  a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3 + 16 * a 4 + 32 * a 5 + 64 * a 6

/-- On the mask of a 0-1 vector, `dot` is the inner product with the digits of `c`. -/
theorem dot_mask (c : ℕ) (a : Fin 7 → ℕ) (h : ∀ i, a i ≤ 1) :
    dot 7 c (mask a) = ∑ i : Fin 7, c / 10 ^ (i : ℕ) % 10 * a i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ : mask a % 2 = a 0 ∧ mask a / 2 % 2 = a 1 ∧
      mask a / 4 % 2 = a 2 ∧ mask a / 8 % 2 = a 3 ∧ mask a / 16 % 2 = a 4 ∧
      mask a / 32 % 2 = a 5 ∧ mask a / 64 % 2 = a 6 := by
    unfold mask; omega
  simp [dot, Fin.sum_univ_seven, Nat.div_div_eq_div_mul, e0, e1, e2, e3, e4, e5, e6, add_assoc]

/-- `dot 7 c 127` is the sum of the seven digits of `c`. -/
theorem dot_full (c : ℕ) : dot 7 c 127 = ∑ i : Fin 7, c / 10 ^ (i : ℕ) % 10 := by
  simpa [mask] using dot_mask c (fun _ => 1) fun _ => le_rfl

/-- Types with a common element have a nonzero bitwise and. -/
theorem mask_and {a b : Fin 7 → ℕ} (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) {i : Fin 7}
    (h : a i = 1) (h' : b i = 1) : mask a &&& mask b ≠ 0 := by
  have key (a : Fin 7 → ℕ) (ha : ∀ i, a i ≤ 1) (h : a i = 1) : (mask a).testBit i = true := by
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have h4 := ha 4; have h5 := ha 5; have h6 := ha 6
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, mask]
    fin_cases i <;> simp at h ⊢ <;> omega
  intro h0
  have := congrArg (Nat.testBit · i) h0
  simp [Nat.testBit_and, key a ha h, key b hb h'] at this

section Count

variable {V : Type} [Fintype V] {m : ℕ} (a : V → Fin 7 → ℕ)

omit [Fintype V] in
/-- Summing weights over `Y` is the same as weighting the row sums over `Y`. -/
theorem sum_dot (h1 : ∀ x i, a x i ≤ 1) (c : ℕ) (Y : Finset V) :
    ∑ x ∈ Y, dot 7 c (mask (a x)) = ∑ i : Fin 7, c / 10 ^ (i : ℕ) % 10 * ∑ x ∈ Y, a x i := by
  simp_rw [dot_mask c _ (h1 _), mul_sum]
  exact sum_comm

/-- If every row sum is `3 * m + 1`, the weights add up to `3 * m + 1` times the digit sum. -/
theorem sum_dot_univ (h1 : ∀ x i, a x i ≤ 1) (hN : ∀ i, ∑ x, a x i = 3 * m + 1) (c : ℕ) :
    ∑ x, dot 7 c (mask (a x)) = dot 7 c 127 * (3 * m + 1) := by
  simp_rw [sum_dot a h1, hN, dot_full, sum_mul]

omit [Fintype V] in
/-- If no row sum over `Y` has the parity of `#Y`, some point of `Y` meets the rows `q` evenly. -/
theorem even_point (h1 : ∀ x i, a x i ≤ 1) {q : ℕ} (hq : dot 7 q 127 % 2 = 1) (Y : Finset V)
    (hY : ∀ i, (∑ x ∈ Y, a x i) % 2 ≠ #Y % 2) :
    1 ≤ ∑ x ∈ Y, (1 - dot 7 q (mask (a x)) % 2) := by
  by_contra! h
  have hodd : ∀ x ∈ Y, dot 7 q (mask (a x)) % 2 = 1 := fun x hx => by
    have := (sum_eq_zero_iff.1 (Nat.lt_one_iff.1 h)) x hx
    omega
  have e1 : (∑ x ∈ Y, dot 7 q (mask (a x))) % 2 = #Y % 2 := by
    rw [sum_nat_mod, sum_congr rfl hodd]; simp
  have hY' (i) : ∑ x ∈ Y, a x i ≡ #Y + 1 [MOD 2] := by have := hY i; unfold Nat.ModEq; omega
  have e2 := Nat.ModEq.sum (s := univ) fun (i : Fin 7) _ =>
    (hY' i).mul_left (q / 10 ^ (i : ℕ) % 10)
  rw [← sum_mul, ← dot_full, ← sum_dot a h1, Nat.ModEq, e1, Nat.mul_mod, hq] at e2
  omega

/-- If the checker accepts `t` and `al`, then the types cannot all lie in `al`. -/
theorem sound (hm : 4 ≤ m) (hV : Fintype.card V = 7 * m + 1) (h1 : ∀ x i, a x i ≤ 1)
    (hN : ∀ i, ∑ x, a x i = 3 * m + 1) (hc : ∀ x y, ∃ i, a x i = 1 ∧ a y i = 1)
    (hp : ∀ q, dot 7 q 127 % 2 = 1 → 2 ≤ ∑ x, (1 - dot 7 q (mask (a x)) % 2))
    (t : Tree) : ∀ al, t.check al = true → ¬ ∀ x, mask (a x) ∈ al := by
  induction t with
  | l c =>
    intro al h hal
    simp only [Tree.check, List.all_eq_true, decide_eq_true_iff] at h
    have h2 := sum_le_sum fun x (_ : x ∈ univ) => Nat.succ_le_of_lt (h _ (hal x))
    rw [← mul_sum, sum_dot_univ a h1 hN, sum_const, card_univ, hV, smul_eq_mul] at h2
    nlinarith [Nat.mul_le_mul_right (dot 7 c 127) hm]
  | f L =>
    intro al h hal
    simp only [Tree.check, List.all_eq_true, decide_eq_true_iff, Bool.and_eq_true] at h
    obtain ⟨⟨h7, hodd⟩, h⟩ := h
    have h2 := sum_le_sum fun x (_ : x ∈ univ) => h _ (hal x)
    rw [← mul_sum, sum_dot_univ a h1 hN, sum_add_distrib, sum_const, card_univ, hV] at h2
    have h3 : ∀ L : List ℕ, (∀ q ∈ L, dot 7 q 127 % 2 = 1) →
        2 * L.length ≤ ∑ x, (L.map fun q => 1 - dot 7 q (mask (a x)) % 2).sum := by
      intro L
      induction L with
      | nil => simp
      | cons q L ih =>
        intro h
        rw [List.forall_mem_cons] at h
        have := hp q h.1
        have := ih h.2
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, List.length_cons]
        omega
    have := h3 L hodd
    rw [show dot 7 1111111 127 = 7 by decide, smul_eq_mul] at h2
    omega
  | b T u v hu hv =>
    intro al h hal
    simp only [Tree.check, Bool.and_eq_true] at h
    by_cases hT : ∃ x, mask (a x) = T
    · obtain ⟨x, rfl⟩ := hT
      refine hu _ h.1 fun y => List.mem_filter.2 ⟨hal y, ?_⟩
      obtain ⟨i, hx, hy⟩ := hc x y
      simpa using mask_and (h1 y) (h1 x) hy hx
    · push Not at hT
      exact hv _ h.2 fun y => List.mem_filter.2 ⟨hal y, by simpa using hT y⟩

/-- Every point lies in at least three rows. -/
theorem three_le (hm : 4 ≤ m) (hV : Fintype.card V = 7 * m + 1)
    (hN : ∀ i, ∑ x, a x i = 3 * m + 1) (hc : ∀ x y, ∃ i, a x i = 1 ∧ a y i = 1) (x : V) :
    3 ≤ ∑ i, a x i := by
  have : 7 * m + 1 ≤ (∑ i, a x i) * (3 * m + 1) := by
    calc 7 * m + 1 = ∑ _y : V, 1 := by simp [hV]
      _ ≤ ∑ y, ∑ i, a x i * a y i := sum_le_sum fun y _ => by
        obtain ⟨i, hx, hy⟩ := hc x y
        exact (by simp [hx, hy] : 1 ≤ a x i * a y i).trans
          (single_le_sum (f := fun i => a x i * a y i) (fun _ _ => Nat.zero_le _) (mem_univ i))
      _ = (∑ i, a x i) * (3 * m + 1) := by
        rw [sum_comm, sum_mul]; simp_rw [← mul_sum, hN]
  by_contra! h
  have := Nat.mul_le_mul_right (3 * m + 1) (Nat.le_of_lt_succ h)
  omega

/-- There is no family of seven rows with these counts, pair covering and parity. -/
theorem no_rows (hm : 4 ≤ m) (hV : Fintype.card V = 7 * m + 1) (h1 : ∀ x i, a x i ≤ 1)
    (hN : ∀ i, ∑ x, a x i = 3 * m + 1) (hc : ∀ x y, ∃ i, a x i = 1 ∧ a y i = 1)
    (hp : ∀ q, dot 7 q 127 % 2 = 1 → 2 ≤ ∑ x, (1 - dot 7 q (mask (a x)) % 2))
    (h0 : ∃ x, mask (a x) = 7) : False := by
  refine sound a hm hV h1 hN hc hp tree _ tree_check fun x => ?_
  have hlt : mask (a x) < 128 := by
    have := h1 x 0; have := h1 x 1; have := h1 x 2; have := h1 x 3
    have := h1 x 4; have := h1 x 5; have := h1 x 6
    unfold mask; omega
  have h3 : 3 ≤ dot 7 1111111 (mask (a x)) := by
    have := three_le a hm hV hN hc x
    rw [dot_mask _ _ (h1 x)]; simpa [Fin.sum_univ_seven] using this
  obtain ⟨y, hy⟩ := h0
  obtain ⟨i, hx, hy'⟩ := hc x y
  have := mask_and (h1 x) (h1 y) hx hy'
  rw [hy] at this
  simp [start, hlt, h3, this]

end Count

/-- Three of the seven rows can be renumbered as the first three. -/
theorem exists_perm (S : Finset (Fin 7)) (hS : #S = 3) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ i ∈ S ↔ (i : ℕ) < 3 := by
  let e : {i : Fin 7 // (i : ℕ) < 3} ≃ {i // i ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS]; decide)
  exact ⟨e.extendSubtype, fun i => ⟨fun h => by_contra fun hi => e.extendSubtype_not_mem i hi h,
    e.extendSubtype_mem i⟩⟩

/-- Seven `4 m`-sets in `7 m + 1` points that meet `X` oddly have a two point transversal. -/
theorem two_cover {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 4 ≤ m)
    (hV : Fintype.card V = 7 * m + 1) (X : Finset V) (hX : #X = 4 * m) (A : Fin 7 → Finset V)
    (hA : ∀ i, #(A i) = 4 * m) (hodd : ∀ i, #(A i ∩ X) % 2 = 1) :
    ∃ x y, ∀ i, x ∈ A i ∨ y ∈ A i := by
  by_contra! hc
  let a (x : V) (i : Fin 7) : ℕ := if x ∈ A i then 0 else 1
  have ha (x i) : a x i = 1 ↔ x ∉ A i := by simp [a]
  have h1 (x i) : a x i ≤ 1 := by unfold a; split_ifs <;> simp
  have hs (i) (Y : Finset V) : ∑ x ∈ Y, a x i + #(A i ∩ Y) = #Y := by
    rw [inter_comm, ← card_sdiff_add_card_inter Y (A i)]
    simp [a, sum_ite, filter_notMem_eq_sdiff]
  have hN (i) : ∑ x, a x i = 3 * m + 1 := by
    have := hs i univ
    rw [inter_univ, hA, card_univ, hV] at this; omega
  have hc' (x y) : ∃ i, a x i = 1 ∧ a y i = 1 := by simpa only [ha] using hc x y
  have hXc : #Xᶜ = 3 * m + 1 := by rw [card_compl, hV, hX]; omega
  obtain ⟨x, -, hx⟩ : ∃ x ∈ univ, ∑ i, a x i < 4 := exists_lt_of_sum_lt (by
    rw [sum_comm]; simp [hN, hV]; omega)
  have h3 := three_le a hm hV hN hc' x
  obtain ⟨σ, hσ⟩ := exists_perm (univ.filter fun i => x ∉ A i) (by
    have : ∑ i, a x i = #(univ.filter fun i => x ∉ A i) := by simp [a, sum_ite]
    omega)
  refine no_rows (fun x i => a x (σ i)) hm hV (fun x i => h1 x _) (fun i => hN _) (fun x y => ?_)
    (fun q hq => ?_) ⟨x, ?_⟩
  · obtain ⟨i, hi⟩ := hc' x y
    exact ⟨σ.symm i, by simpa using hi⟩
  · rw [← sum_add_sum_compl X]
    refine Nat.add_le_add (even_point _ (fun x i => h1 x _) hq X fun i => ?_)
      (even_point _ (fun x i => h1 x _) hq Xᶜ fun i => ?_)
    · have := hs (σ i) X; have := hodd (σ i); omega
    · have h4 := hs (σ i) X; have := hodd (σ i)
      have h5 := sum_add_sum_compl X fun x => a x (σ i)
      rw [hN] at h5
      omega
  · have key (i) : a x (σ i) = if (i : ℕ) < 3 then 1 else 0 := by
      simp [a, ← hσ]
    simp [mask, key]

/-- A set of at most `3 m` points misses some `4 m`-set that meets `X` oddly. -/
theorem exists_disjoint {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 4 ≤ m)
    (hV : Fintype.card V = 7 * m + 1) (X : Finset V) (hX : #X = 4 * m) (S : Finset V)
    (hS : #S ≤ 3 * m) : ∃ e : Finset V, #e = 4 * m ∧ #(e ∩ X) % 2 = 1 ∧ Disjoint S e := by
  obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := Sᶜ) (n := 4 * m + 1)
    (by rw [card_compl, hV]; omega)
  have hd (e) (he : e ⊆ U) : Disjoint S e :=
    (disjoint_compl_right).mono_right (he.trans hU)
  obtain ⟨p, hp⟩ : (U ∩ X).Nonempty := by
    rw [← card_pos]
    have := card_union_add_card_inter U X
    have := card_le_univ (U ∪ X)
    omega
  obtain ⟨q, hq⟩ : (U \ X).Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff X U
    omega
  rw [mem_inter] at hp; rw [mem_sdiff] at hq
  by_cases h : #(U ∩ X) % 2 = 1
  · refine ⟨U.erase q, by simp [card_erase_of_mem hq.1, hUc], ?_, hd _ (erase_subset _ _)⟩
    rwa [erase_inter, erase_eq_of_notMem (by simp [hq.2])]
  · refine ⟨U.erase p, by simp [card_erase_of_mem hp.1, hUc], ?_, hd _ (erase_subset _ _)⟩
    have hpm : p ∈ U ∩ X := mem_inter.2 hp
    have := card_pos.2 ⟨p, hpm⟩
    rw [erase_inter, card_erase_of_mem hpm]; omega

end FourM

public section

namespace Erdos644

open SixTwo in
/--
Erdős, Fon-Der-Flaass, Kostochka, and Tuza [EFKT92] proved that $f(k, 6) = k$ for all $k \geq 2$.
-/
theorem erdos_644.variants.r_eq_six (k : ℕ) (hk : 2 ≤ k) :
    Hypergraph.subfamilyTransversalBound k 6 2 = (k : ℕ∞) := by
  classical
  refine le_antisymm (iInf₂_le k fun V F hu hl => ?_) ?_
  · by_contra hno
    have ha : Avoid F k := fun S hS => by
      by_contra! hc
      exact hno ⟨S, hS, fun e he => not_disjoint_iff.1 (hc e he)⟩
    have h6 : Six F := fun e he => by
      obtain ⟨T, hT, h⟩ := hl (univ.image e) (by simpa [Set.range_subset_iff] using he)
        (card_image_le.trans (by simp))
      obtain ⟨v, -⟩ := card_pos.1 (by rw [hu _ (he 0)]; omega : 0 < #(e 0))
      obtain ⟨x, y, hxy⟩ : ∃ x y, T ⊆ {x, y} := by
        obtain h0 | h1 | h2 : #T = 0 ∨ #T = 1 ∨ #T = 2 := by omega
        · exact ⟨v, v, by simp [card_eq_zero.1 h0]⟩
        · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
          exact ⟨x, x, by simp⟩
        · obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 h2
          exact ⟨x, y, subset_rfl⟩
      refine ⟨x, y, fun i => ?_⟩
      obtain ⟨w, hw, hwe⟩ := h (e i) (by simp)
      obtain rfl | rfl : w = x ∨ w = y := by simpa using hxy hw
      exacts [.inl hwe, .inr hwe]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact even_case h6 hu ha
    · exact odd_case h6 hu ha (by omega)
  · have := Hypergraph.le_subfamilyTransversalBound_of_completeUniform (n := 2 * k - 1) (k := k)
      (q := 6) (a := 2) (by omega) fun E hu hE => complete_six hk E hu hE
    rwa [show 2 * k - 1 - k + 1 = k by omega] at this

open FourM in
/--
Fon-Der-Flaass, Kostochka, and Woodall [FKW99] proved that $f(4m, 7) \geq 3m + 1$ for all
$m \geq 4$.
-/
theorem erdos_644.variants.four_m_lower_bound (m : ℕ) (hm : 4 ≤ m) :
    ((3 * m + 1 : ℕ) : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound (4 * m) 7 2 := by
  let X : Finset (Fin (7 * m + 1)) := univ.filter fun x => (x : ℕ) < 4 * m
  have hX : #X = 4 * m := by
    rw [Fin.card_filter_val_lt]; omega
  refine Hypergraph.le_subfamilyTransversalBound_of_witness (Fin (7 * m + 1))
    {e | #e = 4 * m ∧ #(e ∩ X) % 2 = 1} (fun e he => he.1) (fun E hE hc => ?_) ?_
  · obtain rfl | ⟨e₀, he₀⟩ := E.eq_empty_or_nonempty
    · exact ⟨∅, by simp, by simp⟩
    obtain ⟨A, hA⟩ : ∃ A : Fin 7 → Finset (Fin (7 * m + 1)), Set.range A = E := by
      have : Nonempty E := ⟨e₀, he₀⟩
      obtain ⟨g⟩ : Nonempty (E ↪ Fin 7) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hc)
      refine ⟨Subtype.val ∘ Function.invFun g, ?_⟩
      rw [Set.range_comp, (Function.invFun_surjective g.injective).range_eq]
      simp
    have hAE (i) : A i ∈ E := by rw [← mem_coe, ← hA]; exact ⟨i, rfl⟩
    obtain ⟨x, y, h⟩ := two_cover hm (by simp) X hX A (fun i => (hE (hAE i)).1)
      fun i => (hE (hAE i)).2
    refine ⟨{x, y}, card_le_two, fun e he => ?_⟩
    rw [← hA] at he
    obtain ⟨i, rfl⟩ := he
    simpa using h i
  · rintro b hb ⟨S, hS, h⟩
    obtain ⟨e, he, ho, hd⟩ := exists_disjoint hm (by simp) X hX S (by omega)
    obtain ⟨v, hv, hve⟩ := h e ⟨he, ho⟩
    exact disjoint_left.1 hd hv hve

end Erdos644
