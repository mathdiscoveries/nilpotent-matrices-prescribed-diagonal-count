/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import NilpotentMatricesPrescribedDiagonalCount.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

/-!
# Connected-Graph Recurrence and Mallows–Riordan–Kreweras Tree-Inversion Identity (L3)

Pure-kernel Lean 4 proofs (`0 sorry`, `0 native_decide`, standard 3 axioms):
- `sum_all_graphs_eq_X_pow`: `∑ G : SimpleGraph (Fin m), (X - 1)^|E(G)| = X^(C(m, 2))`
- `connGraphPoly_recurrence` (L3a): `X^(C(m, 2)) = ∑_{k=1}^m C(m-1, k-1) c_k(X) X^(C(m-k, 2))`
  for all `m ≥ 1`
- `connGraphPoly_one`, `connGraphPoly_two`, `connGraphPoly_three` (L3c)
- `connGraphPoly_kreweras` and `treeInversionPoly_kreweras`: both `c_m(X)` and `(X - 1)^(m-1) J_m(X)`
  satisfy the identical Mallows–Riordan–Kreweras cut-component recurrence at root `0`,
  for `m ≥ 2`
- `connGraphPoly_eq_treeInversionPoly` (L3b): `c_m(X) = (X - 1)^(m-1) J_m(X)` for all `m ≥ 1`
-/

@[expose] public section

set_option autoImplicit false

namespace NilpotentMatricesPrescribedDiagonalCount

open Polynomial

private lemma sum_prod_mul {α β R : Type*} [Fintype α] [Fintype β] [NonUnitalNonAssocSemiring R]
    (f : α → R) (g : β → R) :
    (∑ p : α × β, f p.1 * g p.2) = (∑ a : α, f a) * (∑ b : β, g b) := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

private lemma sum_prod_mul3 {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [NonUnitalNonAssocSemiring R] (f : α → R) (g : β → R) (h : γ → R) :
    (∑ p : α × β × γ, f p.1 * (g p.2.1 * h p.2.2)) =
      (∑ a : α, f a) * ((∑ b : β, g b) * (∑ c : γ, h c)) := by
  rw [← sum_prod_mul g h]
  exact sum_prod_mul f (fun q : β × γ => g q.1 * h q.2)

private lemma sum_tree_eq_treeInversionPoly {k : ℕ} (hk : 0 < k)
    {inst : Fintype {T : SimpleGraph (Fin k) // T.IsTree}} :
    (@Finset.univ _ inst).sum (fun T => (X : Polynomial ℤ) ^ treeInvCount hk T.1) =
      treeInversionPoly k := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold treeInversionPoly
    dsimp only
    classical
    have huniv : @Finset.univ {T : SimpleGraph (Fin (k' + 1)) // T.IsTree} inst = Finset.univ :=
      congrArg (@Finset.univ _) (Subsingleton.elim inst _)
    rw [huniv]
    exact (Finset.sum_subtype (p := fun T : SimpleGraph (Fin (k' + 1)) => T.IsTree)
      (Finset.univ.filter fun T : SimpleGraph (Fin (k' + 1)) => T.IsTree)
      (fun _ => by simp)
      (fun T => (X : Polynomial ℤ) ^ treeInvCount (Nat.succ_pos k') T)).symm

private lemma sum_conn_eq_connGraphPoly {k : ℕ}
    {inst : Fintype {H : SimpleGraph (Fin k) // H.Connected}} :
    open Classical in
    (@Finset.univ _ inst).sum (fun H => (X - 1 : Polynomial ℤ) ^ H.1.edgeFinset.card) =
      connGraphPoly k := by
  unfold connGraphPoly
  classical
  have huniv : @Finset.univ {H : SimpleGraph (Fin k) // H.Connected} inst = Finset.univ :=
    congrArg (@Finset.univ _) (Subsingleton.elim inst _)
  rw [huniv]
  exact (Finset.sum_subtype (p := fun H : SimpleGraph (Fin k) => H.Connected)
    (Finset.univ.filter fun H : SimpleGraph (Fin k) => H.Connected)
    (fun _ => by simp)
    (fun H => (X - 1 : Polynomial ℤ) ^ H.edgeFinset.card)).symm

/-! ### Part 1: All-Graph Sum `X^(C(m, 2))` and Connected-Component Recurrence (L3a) -/

/-- The sum of `(X - 1)^|E(G)|` over ALL simple graphs on `Fin m` equals `X^(C(m, 2))`. -/
theorem sum_all_graphs_eq_X_pow (m : ℕ) :
    open Classical in
    (∑ G : SimpleGraph (Fin m), (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) =
      X ^ Nat.choose m 2 := by
  classical
  let Pairs := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2
  have hPairs_card : Pairs.card = Nat.choose m 2 := by
    have h1 : Pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
      · intro ⟨i, j⟩ h
        rw [Finset.mem_filter] at h
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt h.2)⟩
      · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
        rw [Finset.mem_filter] at hab hcd
        have h1 := Finset.mem_insert_self a {b}
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at h1
        have h2 : b ∈ ({c, d} : Finset (Fin m)) := by rw [← heq]; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hab.2 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hab.2 hcd.2) (lt_irrefl _)
        · exact absurd hab.2 (lt_irrefl _)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hprod : (X : Polynomial ℤ) ^ Nat.choose m 2 =
      ∏ _p ∈ Pairs, (1 + (X - 1 : Polynomial ℤ)) := by
    rw [Finset.prod_const, hPairs_card]
    congr 1; ring
  rw [hprod, Finset.prod_one_add]
  let toGraph : {E : Finset (Fin m × Fin m) // E ⊆ Pairs} ≃ SimpleGraph (Fin m) :=
    { toFun := fun ⟨E, hE⟩ =>
        { Adj := fun u v => (u, v) ∈ E ∨ (v, u) ∈ E
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun u h => by
            rcases h with h | h <;> exact lt_irrefl u (Finset.mem_filter.mp (hE h)).2⟩ }
      invFun := fun G => ⟨Pairs.filter fun p => G.Adj p.1 p.2, Finset.filter_subset _ _⟩
      left_inv := fun ⟨E, hE⟩ => by
        apply Subtype.ext; ext ⟨u, v⟩
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨huv, h | h⟩
          · exact h
          · exact absurd (lt_trans (Finset.mem_filter.mp huv).2 (Finset.mem_filter.mp (hE h)).2)
              (lt_irrefl _)
        · intro h; exact ⟨hE h, Or.inl h⟩
      right_inv := fun G => by
        ext u v
        simp only [Finset.mem_filter, Pairs, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h
          · exact h.symm
        · intro h
          rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hgt
          · exact Or.inl ⟨hlt, h⟩
          · exact Or.inr ⟨hgt, h.symm⟩ }
  symm
  rw [← Finset.sum_coe_sort]
  let hpow_equiv : (Finset.powerset Pairs) ≃ {E : Finset (Fin m × Fin m) // E ⊆ Pairs} :=
    { toFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mp hE⟩
      invFun := fun ⟨E, hE⟩ => ⟨E, Finset.mem_powerset.mpr hE⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv (hpow_equiv.trans toGraph) _ _ ?_
  intro ⟨E, hE⟩
  have hEsub : E ⊆ Pairs := Finset.mem_powerset.mp hE
  rw [Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact Or.inl huv
  · intro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    have ha : a < b := (Finset.mem_filter.mp (hEsub hab)).2
    have hc : c < d := (Finset.mem_filter.mp (hEsub hcd)).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans ha hc) (lt_irrefl _)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with h | h
      · exact ⟨(u, v), h, rfl⟩
      · exact ⟨(v, u), h, Sym2.eq_swap⟩

/-- Helper: transporting a simple graph along an equivalence `α ≃ β` preserves `edgeFinset.card`. -/
lemma edgeFinset_card_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : SimpleGraph α) :
    open Classical in
    (G.map e.toEmbedding).edgeFinset.card = G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at hx
      rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rcases hx with ⟨u, v, huv, ha, hb⟩
      have hu : e.symm a = u := by simpa using congrArg e.symm ha.symm
      have hv : e.symm b = v := by simpa using congrArg e.symm hb.symm
      simpa [hu, hv] using huv
  · intro x _ y _ h
    have h1 := congrArg (Sym2.map e) h
    simpa [Sym2.map_map] using h1
  · intro y hy
    induction y using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hy
      refine ⟨s(e u, e v), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
        exact ⟨u, v, hy, rfl, rfl⟩
      · simp [Sym2.map_mk]

/-- **(L3a) Connected-component recurrence,** for `m ≥ 1`:
`X^(C(m, 2)) = ∑_{k=1}^m C(m-1, k-1) c_k(X) X^(C(m-k, 2))`. -/
theorem connGraphPoly_recurrence {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ^ Nat.choose m 2 =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (m - 1) (k - 1) : Polynomial ℤ) *
          connGraphPoly k * Polynomial.X ^ Nat.choose (m - k) 2 := by
  classical
  rw [← sum_all_graphs_eq_X_pow m]
  let v0 : Fin m := ⟨0, by omega⟩
  let comp0 : SimpleGraph (Fin m) → Finset (Fin m) := fun G =>
    Finset.univ.filter fun u : Fin m => G.Reachable v0 u
  -- Group all graphs G by C = comp0 G (which contains v0)
  rw [← Finset.sum_fiberwise_of_maps_to (g := comp0)
    (t := Finset.univ.filter fun C : Finset (Fin m) => v0 ∈ C)]
  · -- For each fixed C ∋ v0, evaluate the fiber sum as c_{|C|}(X) * X^(C(m - |C|, 2))
    have hfib : ∀ C ∈ (Finset.univ.filter fun C : Finset (Fin m) => v0 ∈ C),
        (∑ G : SimpleGraph (Fin m) with comp0 G = C,
          (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) =
        connGraphPoly C.card * X ^ Nat.choose (m - C.card) 2 := by
      intro C hC
      have hv0C : v0 ∈ C := (Finset.mem_filter.mp hC).2
      let k := C.card
      let eC : {u : Fin m // u ∈ C} ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe C)
      have hcardR : (Finset.univ \ C).card = m - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let eR : {u : Fin m // u ∉ C} ≃ Fin (m - k) :=
        (Equiv.subtypeEquivRight (q := fun u : Fin m => u ∈ Finset.univ \ C) (fun u => by simp)).trans
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardR]))
      -- Equivalence {G // comp0 G = C} ≃ {H1 : SimpleGraph (Fin k) // H1.Connected} × SimpleGraph (Fin (m - k))
      let Φ : {G : SimpleGraph (Fin m) // comp0 G = C} ≃
          ({H1 : SimpleGraph (Fin k) // H1.Connected} × SimpleGraph (Fin (m - k))) :=
        { toFun := fun ⟨G, hG⟩ =>
            let H1 : SimpleGraph (Fin k) :=
              { Adj := fun a b => G.Adj (eC.symm a).1 (eC.symm b).1
                symm := ⟨fun _ _ h => h.symm⟩
                loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
            let H2 : SimpleGraph (Fin (m - k)) :=
              { Adj := fun a b => G.Adj (eR.symm a).1 (eR.symm b).1
                symm := ⟨fun _ _ h => h.symm⟩
                loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
            have hH1 : H1.Connected := by
              have : Nonempty (Fin k) := ⟨eC ⟨v0, hv0C⟩⟩
              refine SimpleGraph.Connected.mk fun a b => ?_
              have hreach : G.Reachable (eC.symm a).1 (eC.symm b).1 := by
                have ha : G.Reachable v0 (eC.symm a).1 := by
                  have h1 : (eC.symm a).1 ∈ comp0 G := hG.symm ▸ (eC.symm a).2
                  exact (Finset.mem_filter.mp h1).2
                have hb : G.Reachable v0 (eC.symm b).1 := by
                  have h1 : (eC.symm b).1 ∈ comp0 G := hG.symm ▸ (eC.symm b).2
                  exact (Finset.mem_filter.mp h1).2
                exact ha.symm.trans hb
              obtain ⟨w⟩ := hreach
              have hlift : ∀ {u v : Fin m} (hu : u ∈ C) (hv : v ∈ C) (p : G.Walk u v),
                  H1.Reachable (eC ⟨u, hu⟩) (eC ⟨v, hv⟩) := by
                intro u v hu hv p
                induction p with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons x y z hxy _ ih =>
                  have hy : y ∈ C := by
                    rw [← hG, Finset.mem_filter] at hu ⊢
                    exact ⟨Finset.mem_univ y, hu.2.trans (SimpleGraph.Adj.reachable hxy)⟩
                  have hadj : H1.Adj (eC ⟨x, hu⟩) (eC ⟨y, hy⟩) := by
                    show G.Adj (eC.symm (eC ⟨x, hu⟩)).1 (eC.symm (eC ⟨y, hy⟩)).1
                    simpa using hxy
                  exact (SimpleGraph.Adj.reachable hadj).trans (ih hy hv)
              simpa using hlift (eC.symm a).2 (eC.symm b).2 w
            (⟨H1, hH1⟩, H2)
          invFun := fun ⟨⟨H1, hH1⟩, H2⟩ =>
            let G : SimpleGraph (Fin m) :=
              { Adj := fun u v =>
                  (∃ (hu : u ∈ C) (hv : v ∈ C), H1.Adj (eC ⟨u, hu⟩) (eC ⟨v, hv⟩)) ∨
                  (∃ (hu : u ∉ C) (hv : v ∉ C), H2.Adj (eR ⟨u, hu⟩) (eR ⟨v, hv⟩))
                symm := ⟨fun _ _ h => by
                  rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩
                  · exact Or.inl ⟨hv, hu, h.symm⟩
                  · exact Or.inr ⟨hv, hu, h.symm⟩⟩
                loopless := ⟨fun _ h => by
                  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
                  · exact H1.loopless.irrefl _ h
                  · exact H2.loopless.irrefl _ h⟩ }
            have hcomp : comp0 G = C := by
              ext u
              simp only [comp0, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨w⟩
                have hstay : ∀ {x y : Fin m} (p : G.Walk x y), x ∈ C → y ∈ C := by
                  intro x y p
                  induction p with
                  | nil => exact id
                  | @cons a b c hab _ ih =>
                    intro ha
                    rcases hab with ⟨_, hb, _⟩ | ⟨hna, _, _⟩
                    · exact ih hb
                    · exact absurd ha hna
                exact hstay w hv0C
              · intro hu
                obtain ⟨w⟩ := hH1 (eC ⟨v0, hv0C⟩) (eC ⟨u, hu⟩)
                have hpush : ∀ {a b : Fin k} (p : H1.Walk a b),
                    G.Reachable (eC.symm a).1 (eC.symm b).1 := by
                  intro a b p
                  induction p with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons x y z hxy _ ih =>
                    have hadj : G.Adj (eC.symm x).1 (eC.symm y).1 :=
                      Or.inl ⟨(eC.symm x).2, (eC.symm y).2, by simpa using hxy⟩
                    exact (SimpleGraph.Adj.reachable hadj).trans ih
                simpa using hpush w
            ⟨G, hcomp⟩
          left_inv := fun ⟨G, hG⟩ => by
            apply Subtype.ext; ext u v
            constructor
            · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> simpa using h
            · intro huv
              by_cases hu : u ∈ C
              · have hv : v ∈ C := by
                  rw [← hG, Finset.mem_filter] at hu ⊢
                  exact ⟨Finset.mem_univ v, hu.2.trans (SimpleGraph.Adj.reachable huv)⟩
                exact Or.inl ⟨hu, hv, by simpa using huv⟩
              · have hv : v ∉ C := by
                  intro hvC
                  apply hu
                  rw [← hG, Finset.mem_filter] at hvC ⊢
                  exact ⟨Finset.mem_univ u, hvC.2.trans (SimpleGraph.Adj.reachable huv.symm)⟩
                exact Or.inr ⟨hu, hv, by simpa using huv⟩
          right_inv := fun ⟨⟨H1, hH1⟩, H2⟩ => by
            apply Prod.ext
            · apply Subtype.ext; ext a b
              constructor
              · rintro (⟨_, _, h⟩ | ⟨hna, _, _⟩)
                · simpa using h
                · exact absurd (eC.symm a).2 hna
              · intro h; exact Or.inl ⟨(eC.symm a).2, (eC.symm b).2, by simpa using h⟩
            · ext a b
              constructor
              · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩)
                · exact absurd ha (eR.symm a).2
                · simpa using h
              · intro h; exact Or.inr ⟨(eR.symm a).2, (eR.symm b).2, by simpa using h⟩ }
      have hedge : ∀ G : {G : SimpleGraph (Fin m) // comp0 G = C},
          G.1.edgeFinset.card = (Φ G).1.1.edgeFinset.card + (Φ G).2.edgeFinset.card := by
        intro ⟨G, hG⟩
        -- Partition G.edgeFinset into edges inside C and edges outside C
        let E1 := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ C
        let E2 := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∉ C
        have hdisj : Disjoint E1 E2 := by
          rw [Finset.disjoint_filter]
          intro e _ h1 h2
          induction e using Sym2.ind with
          | _ u v => exact h2 u (Sym2.mem_mk_left u v) (h1 u (Sym2.mem_mk_left u v))
        have hunion : G.edgeFinset = E1 ∪ E2 := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff]
            constructor
            · intro he
              have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset.mp he)
              by_cases hu : u ∈ C
              · left
                refine ⟨he, fun x hx => ?_⟩
                rcases hx with hxu | hxv
                · rw [hxu]; exact hu
                · rw [hxv, ← hG, Finset.mem_filter]
                  rw [← hG, Finset.mem_filter] at hu
                  exact ⟨Finset.mem_univ v, hu.2.trans (SimpleGraph.Adj.reachable huv)⟩
              · right
                refine ⟨he, fun x hx => ?_⟩
                rcases hx with hxu | hxv
                · rw [hxu]; exact hu
                · rw [hxv]
                  intro hvC
                  apply hu
                  rw [← hG, Finset.mem_filter] at hvC ⊢
                  exact ⟨Finset.mem_univ u, hvC.2.trans (SimpleGraph.Adj.reachable huv.symm)⟩
            · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hc1 : E1.card = (Φ ⟨G, hG⟩).1.1.edgeFinset.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map (fun a => (eC.symm a).1) e) ?_ ?_ ?_
          · intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              rw [Finset.mem_filter]
              refine ⟨SimpleGraph.mem_edgeFinset.mpr he, fun x hx => ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (eC.symm a).2
              · exact (eC.symm b).2
          · intro e1 _ e2 _ h
            have hinj : Function.Injective (fun a : Fin k => (eC.symm a).1) :=
              Subtype.val_injective.comp eC.symm.injective
            exact Sym2.map.injective hinj h
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              rw [Finset.mem_filter] at he
              have hu : u ∈ C := he.2 u (Sym2.mem_mk_left u v)
              have hv : v ∈ C := he.2 v (Sym2.mem_mk_right u v)
              refine ⟨s(eC ⟨u, hu⟩, eC ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
              simpa [Φ] using huv
        have hc2 : E2.card = (Φ ⟨G, hG⟩).2.edgeFinset.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map (fun a => (eR.symm a).1) e) ?_ ?_ ?_
          · intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              rw [Finset.mem_filter]
              refine ⟨SimpleGraph.mem_edgeFinset.mpr he, fun x hx => ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (eR.symm a).2
              · exact (eR.symm b).2
          · intro e1 _ e2 _ h
            have hinj : Function.Injective (fun a : Fin (m - k) => (eR.symm a).1) :=
              Subtype.val_injective.comp eR.symm.injective
            exact Sym2.map.injective hinj h
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              rw [Finset.mem_filter] at he
              have hu : u ∉ C := he.2 u (Sym2.mem_mk_left u v)
              have hv : v ∉ C := he.2 v (Sym2.mem_mk_right u v)
              refine ⟨s(eR ⟨u, hu⟩, eR ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
              simpa [Φ] using huv
        rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      rw [Finset.sum_subtype (p := fun G : SimpleGraph (Fin m) => comp0 G = C)
        (Finset.univ.filter fun G : SimpleGraph (Fin m) => comp0 G = C) (fun _ => by simp)]
      have hsum : (∑ G : {G : SimpleGraph (Fin m) // comp0 G = C},
          (X - 1 : Polynomial ℤ) ^ G.1.edgeFinset.card) =
          ∑ p : {H1 : SimpleGraph (Fin k) // H1.Connected} × SimpleGraph (Fin (m - k)),
            (X - 1 : Polynomial ℤ) ^ p.1.1.edgeFinset.card *
              (X - 1 : Polynomial ℤ) ^ p.2.edgeFinset.card := by
        refine Fintype.sum_equiv Φ _ _ ?_
        intro G
        rw [hedge G, pow_add]
      rw [hsum, sum_prod_mul
        (fun H1 : {H1 : SimpleGraph (Fin k) // H1.Connected} =>
          (X - 1 : Polynomial ℤ) ^ H1.1.edgeFinset.card)
        (fun H2 : SimpleGraph (Fin (m - k)) =>
          (X - 1 : Polynomial ℤ) ^ H2.edgeFinset.card)]
      rw [← sum_all_graphs_eq_X_pow (m - k)]
      congr 1
      exact sum_conn_eq_connGraphPoly
    rw [Finset.sum_congr rfl hfib]
    -- Group subsets C ∋ v0 by k = C.card ∈ Finset.Icc 1 m
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 m)]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hconst : ∀ C ∈ (Finset.univ.filter fun C : Finset (Fin m) => v0 ∈ C).filter
          (fun C => C.card = k),
          connGraphPoly C.card * X ^ Nat.choose (m - C.card) 2 =
            connGraphPoly k * X ^ Nat.choose (m - k) 2 := by
        intro C hC; rw [(Finset.mem_filter.mp hC).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      congr 1
      -- Count subsets C ⊆ Fin m with v0 ∈ C and C.card = k: equals C(m - 1, k - 1)
      have hcount : ((Finset.univ.filter fun C : Finset (Fin m) => v0 ∈ C).filter
          (fun C => C.card = k)).card = Nat.choose (m - 1) (k - 1) := by
        have hbij : ((Finset.univ.filter fun C : Finset (Fin m) => v0 ∈ C).filter
            (fun C => C.card = k)).card =
            (Finset.powersetCard (k - 1) (Finset.univ.erase v0)).card := by
          refine Finset.card_bij (fun C _ => C.erase v0) ?_ ?_ ?_
          · intro C hC
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.erase_subset_erase v0 (Finset.subset_univ C), ?_⟩
            rw [Finset.card_erase_of_mem hC.1, hC.2]
          · intro C1 hC1 C2 hC2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC1 hC2
            rw [← Finset.insert_erase hC1.1, ← Finset.insert_erase hC2.1, h]
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            have hv0S : v0 ∉ S := fun h => (Finset.notMem_erase v0 Finset.univ) (hS.1 h)
            refine ⟨insert v0 S, ?_, Finset.erase_insert hv0S⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert_self,
              Finset.card_insert_of_notMem hv0S, hS.2]
            omega
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v0),
          Finset.card_univ, Fintype.card_fin]
      rw [hcount]
    · intro C hC
      rw [Finset.mem_Icc]
      have hv0C : v0 ∈ C := (Finset.mem_filter.mp hC).2
      exact ⟨Finset.card_pos.mpr ⟨v0, hv0C⟩, by simpa using Finset.card_le_univ C⟩
  · intro G _
    simp [comp0]

/-! ### Part 2: Explicit `c_1`, `c_2`, `c_3` (L3c) -/

theorem connGraphPoly_one : connGraphPoly 1 = 1 := by
  have h := connGraphPoly_recurrence (m := 1) le_rfl
  simp at h
  exact h.symm

theorem connGraphPoly_two : connGraphPoly 2 = Polynomial.X - 1 := by
  have h := connGraphPoly_recurrence (m := 2) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  simp [connGraphPoly_one] at h
  linear_combination -h

theorem connGraphPoly_three :
    connGraphPoly 3 = (Polynomial.X - 1) ^ 2 * (Polynomial.X + 2) := by
  have h := connGraphPoly_recurrence (m := 3) (by decide)
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  simp [connGraphPoly_one, connGraphPoly_two] at h
  linear_combination -h

/-! ### Part 3: Mallows–Riordan–Kreweras Cut-Component Recurrence for `c_m` and `J_m` (L3b) -/

/-- Reachability in `G` avoiding vertex `v0`. -/
def ReachAvoid {m : ℕ} (G : SimpleGraph (Fin m)) (v0 u w : Fin m) : Prop :=
  ∃ p : G.Walk u w, v0 ∉ p.support

/-- For `m ≥ 2`, the connected component of vertex `1` in `G \ {0}`. -/
noncomputable def comp1Avoid0 {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin m)) : Finset (Fin m) :=
  open Classical in
  Finset.univ.filter fun u : Fin m => ReachAvoid G ⟨0, by omega⟩ ⟨1, by omega⟩ u

lemma v0_notMem_comp1Avoid0 {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin m)) :
    (⟨0, by omega⟩ : Fin m) ∉ comp1Avoid0 hm G := by
  classical
  unfold comp1Avoid0 ReachAvoid
  rw [Finset.mem_filter]
  rintro ⟨_, p, hp⟩
  exact hp (SimpleGraph.Walk.end_mem_support p)

lemma v1_mem_comp1Avoid0 {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin m)) :
    (⟨1, by omega⟩ : Fin m) ∈ comp1Avoid0 hm G := by
  classical
  unfold comp1Avoid0 ReachAvoid
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, SimpleGraph.Walk.nil, ?_⟩
  simp [Fin.ext_iff]

/-- Helper: counting subsets `C ⊆ Fin m` with `0 ∉ C`, `1 ∈ C`, and `C.card = k` gives `C(m - 2, k - 1)`. -/
lemma card_subsets_avoid0_mem1 {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    ((Finset.univ.filter fun C : Finset (Fin m) =>
        (⟨0, by omega⟩ : Fin m) ∉ C ∧ (⟨1, by omega⟩ : Fin m) ∈ C).filter
      (fun C => C.card = k)).card = Nat.choose (m - 2) (k - 1) := by
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  let U := (Finset.univ.erase v0).erase v1
  have hUcard : U.card = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv01.symm, Finset.mem_univ v1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
    omega
  have hbij : ((Finset.univ.filter fun C : Finset (Fin m) => v0 ∉ C ∧ v1 ∈ C).filter
      (fun C => C.card = k)).card = (Finset.powersetCard (k - 1) U).card := by
    refine Finset.card_bij (fun C _ => C.erase v1) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_erase_of_mem hC.1.2, hC.2]⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_erase.mpr
        ⟨fun h => hC.1.1 (h ▸ hx.2), Finset.mem_univ x⟩⟩
    · intro C1 hC1 C2 hC2 h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC1 hC2
      rw [← Finset.insert_erase hC1.1.2, ← Finset.insert_erase hC2.1.2, h]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hv1S : v1 ∉ S := fun h => (Finset.notMem_erase v1 _) (hS.1 h)
      have hv0S : v0 ∉ S := fun h => (Finset.notMem_erase v0 _) (Finset.mem_erase.mp (hS.1 h)).2
      refine ⟨insert v1 S, ?_, Finset.erase_insert hv1S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        hv01, false_or, hv0S, not_false_eq_true, true_or, Finset.card_insert_of_notMem hv1S, hS.2]
      omega
  rw [hbij, Finset.card_powersetCard, hUcard]

/-- Helper: splicing out detours into `C` from any walk between vertices of `Cᶜ` when no edge
joins `C` to `Cᶜ \ {v0}` (and similarly from any vertex in `C` to `b ∉ C`, starting at `v0`). -/
lemma walk_stay_compl_both {m : ℕ} (G : SimpleGraph (Fin m)) (C : Finset (Fin m)) (v0 : Fin m)
    (hv0 : v0 ∉ C)
    (hcut : ∀ u ∈ C, ∀ w ∉ C, G.Adj u w → w = v0) :
    ∀ L : ℕ,
      (∀ {a b : Fin m} (p : G.Walk a b), p.length ≤ L → a ∉ C → b ∉ C →
        ∃ q : G.Walk a b, ∀ x ∈ q.support, x ∉ C) ∧
      (∀ {a b : Fin m} (p : G.Walk a b), p.length ≤ L → a ∈ C → b ∉ C →
        ∃ q : G.Walk v0 b, ∀ x ∈ q.support, x ∉ C) := by
  intro L
  induction L with
  | zero =>
    constructor
    · intro a b p hlen ha _
      cases p with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun x hx => by simp at hx; rwa [hx]⟩
      | cons _ _ => simp at hlen
    · intro a b p hlen ha hb
      cases p with
      | nil => exact absurd ha hb
      | cons _ _ => simp at hlen
  | succ L ih =>
    rcases ih with ⟨ihOut, ihIn⟩
    constructor
    · intro a b p hlen ha hb
      cases p with
      | nil => exact ⟨SimpleGraph.Walk.nil, fun x hx => by simp at hx; rwa [hx]⟩
      | @cons _ y _ hxy p' =>
        have hlen' : p'.length ≤ L := by simpa using hlen
        by_cases hy : y ∈ C
        · have ha0 : a = v0 := hcut y hy a ha hxy.symm
          subst ha0
          exact ihIn p' hlen' hy hb
        · obtain ⟨q, hq⟩ := ihOut p' hlen' hy hb
          refine ⟨SimpleGraph.Walk.cons hxy q, fun x hx => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ha
          · exact hq x hx
    · intro a b p hlen ha hb
      cases p with
      | nil => exact absurd ha hb
      | @cons _ y _ hxy p' =>
        have hlen' : p'.length ≤ L := by simpa using hlen
        by_cases hy : y ∈ C
        · exact ihIn p' hlen' hy hb
        · have hy0 : y = v0 := hcut a ha y hy hxy
          subst hy0
          exact ihOut p' hlen' hv0 hb

lemma walk_stay_compl {m : ℕ} (G : SimpleGraph (Fin m)) (C : Finset (Fin m)) (v0 : Fin m)
    (hv0 : v0 ∉ C) (hcut : ∀ u ∈ C, ∀ w ∉ C, G.Adj u w → w = v0)
    {a b : Fin m} (ha : a ∉ C) (hb : b ∉ C) (p : G.Walk a b) :
    ∃ q : G.Walk a b, ∀ x ∈ q.support, x ∉ C :=
  (walk_stay_compl_both G C v0 hv0 hcut p.length).1 p le_rfl ha hb

/-- Symmetric version for a single bridge edge `{v0, r}`: splicing out detours outside `C`
from a walk between vertices inside `C`. -/
lemma walk_stay_in {m : ℕ} (G : SimpleGraph (Fin m)) (C : Finset (Fin m)) (r : Fin m)
    (hr : r ∈ C) (hcutIn : ∀ u ∈ C, ∀ w ∉ C, G.Adj u w → u = r)
    {a b : Fin m} (ha : a ∈ C) (hb : b ∈ C) (p : G.Walk a b) :
    ∃ q : G.Walk a b, ∀ x ∈ q.support, x ∈ C := by
  have hdual : ∀ u ∈ Cᶜ, ∀ w ∉ Cᶜ, G.Adj u w → w = r := by
    intro u hu w hw huv
    rw [Finset.mem_compl] at hu hw
    push Not at hw
    exact hcutIn w hw u hu huv.symm
  have hr' : r ∉ Cᶜ := by simp [hr]
  have ha' : a ∉ Cᶜ := by simp [ha]
  have hb' : b ∉ Cᶜ := by simp [hb]
  obtain ⟨q, hq⟩ := walk_stay_compl G Cᶜ r hr' hdual ha' hb' p
  exact ⟨q, fun x hx => by simpa using hq x hx⟩

/-- Mallows–Riordan–Kreweras recurrence for `connGraphPoly`:
for all `m ≥ 2`, `c_m(X) = ∑_{k=1}^{m-1} C(m-2, k-1) * (X^k - 1) * c_k(X) * c_{m-k}(X)`. -/
theorem connGraphPoly_kreweras {m : ℕ} (hm : 2 ≤ m) :
    connGraphPoly m =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (Nat.choose (m - 2) (k - 1) : Polynomial ℤ) *
          (X ^ k - 1) * connGraphPoly k * connGraphPoly (m - k) := by
  classical
  let v0 : Fin m := ⟨0, by omega⟩
  let v1 : Fin m := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
  conv_lhs => unfold connGraphPoly
  -- Group connected graphs G on Fin m by C = comp1Avoid0 hm G
  let ValidC := Finset.univ.filter fun C : Finset (Fin m) => v0 ∉ C ∧ v1 ∈ C
  rw [← Finset.sum_fiberwise_of_maps_to (g := comp1Avoid0 hm) (t := ValidC)]
  · -- Evaluate each fiber over a fixed C ∈ ValidC
    have hfib : ∀ C ∈ ValidC,
        (∑ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected).filter
            (fun G => comp1Avoid0 hm G = C),
          (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) =
        (X ^ C.card - 1) * connGraphPoly C.card * connGraphPoly (m - C.card) := by
      intro C hC
      have hv0C : v0 ∉ C := (Finset.mem_filter.mp hC).2.1
      have hv1C : v1 ∈ C := (Finset.mem_filter.mp hC).2.2
      let k := C.card
      let eC : {u : Fin m // u ∈ C} ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe C)
      have hcardR : (Finset.univ \ C).card = m - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let eR : {u : Fin m // u ∉ C} ≃ Fin (m - k) :=
        (Equiv.subtypeEquivRight (q := fun u : Fin m => u ∈ Finset.univ \ C) (fun u => by simp)).trans
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardR]))
      -- Decompose G into (nonempty S ⊆ C of neighbors of v0, connected H1 on C, connected H2 on Cᶜ)
      let FibType := {G : SimpleGraph (Fin m) // G.Connected ∧ comp1Avoid0 hm G = C}
      let DecompType := {S : Finset (Fin m) // S ⊆ C ∧ S.Nonempty} ×
        {H1 : SimpleGraph (Fin k) // H1.Connected} ×
        {H2 : SimpleGraph (Fin (m - k)) // H2.Connected}
      let Φ : FibType ≃ DecompType :=
        { toFun := fun ⟨G, hGconn, hGC⟩ =>
            let S := C.filter fun u => G.Adj v0 u
            have hSsub : S ⊆ C := Finset.filter_subset _ _
            have hcut : ∀ u ∈ C, ∀ w ∉ C, G.Adj u w → w = v0 := by
              intro u hu w hw huw
              by_contra hw0
              apply hw
              rw [← hGC] at hu ⊢
              unfold comp1Avoid0 ReachAvoid at hu ⊢
              rw [Finset.mem_filter] at hu ⊢
              rcases hu.2 with ⟨p, hp⟩
              refine ⟨Finset.mem_univ w, p.concat huw, ?_⟩
              rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
              rintro (h | h)
              · exact hp h
              · exact hw0 h.symm
            have hSne : S.Nonempty := by
              obtain ⟨p⟩ := hGconn v1 v0
              have hex : ∀ {a b : Fin m} (q : G.Walk a b), a ∈ C → b = v0 → ∃ u ∈ C, G.Adj v0 u := by
                intro a b q
                induction q with
                | nil => intro ha hb; subst hb; exact absurd ha hv0C
                | @cons x y z hxy q' ih =>
                  intro hx hz
                  by_cases hy : y ∈ C
                  · exact ih hy hz
                  · have hy0 : y = v0 := hcut x hx y hy hxy
                    subst hy0
                    exact ⟨x, hx, hxy.symm⟩
              obtain ⟨u, huC, huadj⟩ := hex p hv1C rfl
              exact ⟨u, Finset.mem_filter.mpr ⟨huC, huadj⟩⟩
            let H1 : SimpleGraph (Fin k) :=
              { Adj := fun a b => G.Adj (eC.symm a).1 (eC.symm b).1
                symm := ⟨fun _ _ h => h.symm⟩
                loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
            let H2 : SimpleGraph (Fin (m - k)) :=
              { Adj := fun a b => G.Adj (eR.symm a).1 (eR.symm b).1
                symm := ⟨fun _ _ h => h.symm⟩
                loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
            have hH1 : H1.Connected := by
              have : Nonempty (Fin k) := ⟨eC ⟨v1, hv1C⟩⟩
              refine SimpleGraph.Connected.mk fun a b => ?_
              have hto1 : ∀ u (hu : u ∈ C), H1.Reachable (eC ⟨v1, hv1C⟩) (eC ⟨u, hu⟩) := by
                intro u hu
                have hu' : u ∈ comp1Avoid0 hm G := hGC.symm ▸ hu
                unfold comp1Avoid0 ReachAvoid at hu'
                rcases (Finset.mem_filter.mp hu').2 with ⟨p, hp⟩
                have hlift : ∀ {x y : Fin m} (hx : x ∈ C) (hy : y ∈ C) (w : G.Walk x y),
                    v0 ∉ w.support → H1.Reachable (eC ⟨x, hx⟩) (eC ⟨y, hy⟩) := by
                  intro x y hx hy w hw
                  induction w with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons a1 a2 a3 ha12 w' ih =>
                    have ha2_ne0 : a2 ≠ v0 := fun h => hw (by
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                      exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w'))
                    have ha2C : a2 ∈ C := by
                      by_contra hnot
                      exact ha2_ne0 (hcut a1 hx a2 hnot ha12)
                    have hadj : H1.Adj (eC ⟨a1, hx⟩) (eC ⟨a2, ha2C⟩) := by
                      show G.Adj (eC.symm (eC ⟨a1, hx⟩)).1 (eC.symm (eC ⟨a2, ha2C⟩)).1
                      simpa using ha12
                    have hw' : v0 ∉ w'.support := fun h => hw (by simp [h])
                    exact (SimpleGraph.Adj.reachable hadj).trans (ih ha2C hy hw')
                exact hlift hv1C hu p hp
              simpa using (hto1 (eC.symm a).1 (eC.symm a).2).symm.trans
                (hto1 (eC.symm b).1 (eC.symm b).2)
            have hH2 : H2.Connected := by
              have : Nonempty (Fin (m - k)) := ⟨eR ⟨v0, hv0C⟩⟩
              refine SimpleGraph.Connected.mk fun a b => ?_
              obtain ⟨p⟩ := hGconn (eR.symm a).1 (eR.symm b).1
              obtain ⟨q, hq⟩ := walk_stay_compl G C v0 hv0C hcut (eR.symm a).2 (eR.symm b).2 p
              have hlift : ∀ {x y : Fin m} (hx : x ∉ C) (hy : y ∉ C) (w : G.Walk x y),
                  (∀ t ∈ w.support, t ∉ C) → H2.Reachable (eR ⟨x, hx⟩) (eR ⟨y, hy⟩) := by
                intro x y hx hy w hw
                induction w with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a1 a2 a3 ha12 w' ih =>
                  have ha2 : a2 ∉ C := hw a2 (by simp)
                  have hadj : H2.Adj (eR ⟨a1, hx⟩) (eR ⟨a2, ha2⟩) := by
                    show G.Adj (eR.symm (eR ⟨a1, hx⟩)).1 (eR.symm (eR ⟨a2, ha2⟩)).1
                    simpa using ha12
                  exact (SimpleGraph.Adj.reachable hadj).trans
                    (ih ha2 hy (fun t ht => hw t (by simp [ht])))
              simpa using hlift (eR.symm a).2 (eR.symm b).2 q hq
            (⟨S, hSsub, hSne⟩, ⟨H1, hH1⟩, ⟨H2, hH2⟩)
          invFun := fun ⟨⟨S, hSsub, hSne⟩, ⟨H1, hH1⟩, ⟨H2, hH2⟩⟩ =>
            let G : SimpleGraph (Fin m) :=
              { Adj := fun u v =>
                  (∃ (hu : u ∈ C) (hv : v ∈ C), H1.Adj (eC ⟨u, hu⟩) (eC ⟨v, hv⟩)) ∨
                  (∃ (hu : u ∉ C) (hv : v ∉ C), H2.Adj (eR ⟨u, hu⟩) (eR ⟨v, hv⟩)) ∨
                  (u = v0 ∧ v ∈ S) ∨ (v = v0 ∧ u ∈ S)
                symm := ⟨fun _ _ h => by
                  rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩
                  · exact Or.inl ⟨hv, hu, h.symm⟩
                  · exact Or.inr (Or.inl ⟨hv, hu, h.symm⟩)
                  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hv⟩))
                  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩))⟩
                loopless := ⟨fun u h => by
                  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
                  · exact H1.loopless.irrefl _ h
                  · exact H2.loopless.irrefl _ h
                  · exact hv0C (hSsub h)
                  · exact hv0C (hSsub h)⟩ }
            have hpush1 : ∀ {a b : Fin k} (p : H1.Walk a b),
                ReachAvoid G v0 (eC.symm a).1 (eC.symm b).1 := by
              intro a b p
              induction p with
              | @nil u =>
                refine ⟨SimpleGraph.Walk.nil, ?_⟩
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
                intro h; exact hv0C (h ▸ (eC.symm u).2)
              | @cons x y z hxy _ ih =>
                rcases ih with ⟨q, hq⟩
                have hadj : G.Adj (eC.symm x).1 (eC.symm y).1 :=
                  Or.inl ⟨(eC.symm x).2, (eC.symm y).2, by simpa using hxy⟩
                refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
                simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                rintro (h | h)
                · exact hv0C (h ▸ (eC.symm x).2)
                · exact hq h
            have hpush2 : ∀ {a b : Fin (m - k)} (p : H2.Walk a b),
                G.Reachable (eR.symm a).1 (eR.symm b).1 := by
              intro a b p
              induction p with
              | nil => exact SimpleGraph.Reachable.refl _
              | @cons x y z hxy _ ih =>
                have hadj : G.Adj (eR.symm x).1 (eR.symm y).1 :=
                  Or.inr (Or.inl ⟨(eR.symm x).2, (eR.symm y).2, by simpa using hxy⟩)
                exact (SimpleGraph.Adj.reachable hadj).trans ih
            have hGconn : G.Connected := by
              have : Nonempty (Fin m) := ⟨v0⟩
              refine SimpleGraph.Connected.mk fun a b => ?_
              have hto0 : ∀ u : Fin m, G.Reachable v0 u := by
                intro u
                by_cases hu : u ∈ C
                · obtain ⟨r, hrS⟩ := hSne
                  have h0r : G.Adj v0 r := Or.inr (Or.inr (Or.inl ⟨rfl, hrS⟩))
                  obtain ⟨w⟩ := hH1 (eC ⟨r, hSsub hrS⟩) (eC ⟨u, hu⟩)
                  obtain ⟨q, _⟩ := hpush1 w
                  have hru : G.Reachable r u := by simpa using SimpleGraph.Walk.reachable q
                  exact (SimpleGraph.Adj.reachable h0r).trans hru
                · obtain ⟨w⟩ := hH2 (eR ⟨v0, hv0C⟩) (eR ⟨u, hu⟩)
                  simpa using hpush2 w
              exact (hto0 a).symm.trans (hto0 b)
            have hGC : comp1Avoid0 hm G = C := by
              ext u
              simp only [comp1Avoid0, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨p, hp⟩
                have hstay : ∀ {x y : Fin m} (w : G.Walk x y), v0 ∉ w.support → x ∈ C → y ∈ C := by
                  intro x y w hw hx
                  induction w with
                  | nil => exact hx
                  | @cons a1 a2 a3 ha12 w' ih =>
                    have ha2_ne0 : a2 ≠ v0 := fun h => hw (by
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                      exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w'))
                    have ha1_ne0 : a1 ≠ v0 := fun h => hw (by simp [h])
                    have ha2 : a2 ∈ C := by
                      rcases ha12 with ⟨_, hb, _⟩ | ⟨hna, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · exact hb
                      · exact absurd hx hna
                      · exact absurd rfl ha1_ne0
                      · exact absurd rfl ha2_ne0
                    exact ih (fun h => hw (by simp [h])) ha2
                exact hstay p hp hv1C
              · intro hu
                obtain ⟨w⟩ := hH1 (eC ⟨v1, hv1C⟩) (eC ⟨u, hu⟩)
                simpa [v0, v1] using hpush1 w
            ⟨G, hGconn, hGC⟩
          left_inv := fun ⟨G, hGconn, hGC⟩ => by
            apply Subtype.ext; ext u v
            have hcut : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y = v0 := by
              intro x hx y hy hxy
              by_contra hy0
              apply hy
              rw [← hGC] at hx ⊢
              unfold comp1Avoid0 ReachAvoid at hx ⊢
              rw [Finset.mem_filter] at hx ⊢
              rcases hx.2 with ⟨p, hp⟩
              refine ⟨Finset.mem_univ y, p.concat hxy, ?_⟩
              rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
              rintro (h | h)
              · exact hp h
              · exact hy0 h.symm
            constructor
            · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
              · simpa using h
              · simpa using h
              · exact (Finset.mem_filter.mp h).2
              · exact ((Finset.mem_filter.mp h).2).symm
            · intro huv
              by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
              · exact Or.inl ⟨hu, hv, by simpa using huv⟩
              · have hv0' : v = v0 := hcut u hu v hv huv
                exact Or.inr (Or.inr (Or.inr ⟨hv0', Finset.mem_filter.mpr ⟨hu, hv0' ▸ huv.symm⟩⟩))
              · have hu0' : u = v0 := hcut v hv u hu huv.symm
                exact Or.inr (Or.inr (Or.inl ⟨hu0', Finset.mem_filter.mpr ⟨hv, hu0' ▸ huv⟩⟩))
              · exact Or.inr (Or.inl ⟨hu, hv, by simpa using huv⟩)
          right_inv := fun ⟨⟨S, hSsub, hSne⟩, ⟨H1, hH1⟩, ⟨H2, hH2⟩⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · apply Subtype.ext; ext u
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hu, h⟩
                rcases h with ⟨h0, _, _⟩ | ⟨_, hnu, _⟩ | ⟨_, huS⟩ | ⟨heq, _⟩
                · exact absurd h0 hv0C
                · exact absurd hu hnu
                · exact huS
                · exact absurd heq (fun h => hv0C (h ▸ hu))
              · intro huS
                exact ⟨hSsub huS, Or.inr (Or.inr (Or.inl ⟨by simp, huS⟩))⟩
            · apply Subtype.ext; ext a b
              constructor
              · rintro (⟨_, _, h⟩ | ⟨hna, _, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
                · simpa using h
                · exact absurd (eC.symm a).2 hna
                · exact absurd (h0 ▸ (eC.symm a).2) hv0C
                · exact absurd (h0 ▸ (eC.symm b).2) hv0C
              · intro h; exact Or.inl ⟨(eC.symm a).2, (eC.symm b).2, by simpa using h⟩
            · apply Subtype.ext; ext a b
              constructor
              · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩ | ⟨_, hbS⟩ | ⟨_, haS⟩)
                · exact absurd ha (eR.symm a).2
                · simpa using h
                · exact absurd (hSsub hbS) (eR.symm b).2
                · exact absurd (hSsub haS) (eR.symm a).2
              · intro h; exact Or.inr (Or.inl ⟨(eR.symm a).2, (eR.symm b).2, by simpa using h⟩) }
      -- Edge count additivity: |E(G)| = |S| + |E(H1)| + |E(H2)|
      have hedge : ∀ G : FibType,
          G.1.edgeFinset.card = (Φ G).1.1.card + (Φ G).2.1.1.edgeFinset.card +
            (Φ G).2.2.1.edgeFinset.card := by
        intro ⟨G, hGconn, hGC⟩
        have hcut : ∀ x ∈ C, ∀ y ∉ C, G.Adj x y → y = v0 := by
          intro x hx y hy hxy
          by_contra hy0
          apply hy
          rw [← hGC] at hx ⊢
          unfold comp1Avoid0 ReachAvoid at hx ⊢
          rw [Finset.mem_filter] at hx ⊢
          rcases hx.2 with ⟨p, hp⟩
          refine ⟨Finset.mem_univ y, p.concat hxy, ?_⟩
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
          rintro (h | h)
          · exact hp h
          · exact hy0 h.symm
        let E1 := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∈ C
        let E2 := G.edgeFinset.filter fun e => ∀ u ∈ e, u ∉ C
        let E0 := G.edgeFinset.filter fun e => v0 ∈ e ∧ ∃ u ∈ e, u ∈ C
        have hdisj12 : Disjoint E1 E2 := by
          rw [Finset.disjoint_filter]
          intro e _ h1 h2
          induction e using Sym2.ind with
          | _ u v => exact h2 u (Sym2.mem_mk_left u v) (h1 u (Sym2.mem_mk_left u v))
        have hdisj0_12 : Disjoint E0 (E1 ∪ E2) := by
          rw [Finset.disjoint_union_right]
          constructor
          · rw [Finset.disjoint_filter]
            intro e _ h0 h1; exact hv0C (h1 v0 h0.1)
          · rw [Finset.disjoint_filter]
            intro e _ h0 h2
            rcases h0.2 with ⟨u, hu, huC⟩
            exact h2 u hu huC
        have hunion : G.edgeFinset = E0 ∪ (E1 ∪ E2) := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [E0, E1, E2, Finset.mem_union, Finset.mem_filter, Sym2.mem_iff]
            constructor
            · intro he
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
              by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
              · exact Or.inr (Or.inl ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩)
              · have hv0' : v = v0 := hcut u hu v hv huv
                exact Or.inl ⟨he, Or.inr hv0'.symm, u, Or.inl rfl, hu⟩
              · have hu0' : u = v0 := hcut v hv u hu huv.symm
                exact Or.inl ⟨he, Or.inl hu0'.symm, v, Or.inr rfl, hv⟩
              · exact Or.inr (Or.inr ⟨he, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩)
            · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hc0 : E0.card = (Φ ⟨G, hGconn, hGC⟩).1.1.card := by
          symm
          refine Finset.card_bij (fun u _ => s(v0, u)) ?_ ?_ ?_
          · intro u hu
            change u ∈ C.filter fun u => G.Adj v0 u at hu
            rw [Finset.mem_filter] at hu
            rw [Finset.mem_filter]
            exact ⟨SimpleGraph.mem_edgeFinset.mpr hu.2, Sym2.mem_mk_left v0 u,
              u, Sym2.mem_mk_right v0 u, hu.1⟩
          · intro u1 hu1 u2 hu2 h
            change u1 ∈ C.filter fun u => G.Adj v0 u at hu1
            change u2 ∈ C.filter fun u => G.Adj v0 u at hu2
            rw [Finset.mem_filter] at hu1 hu2
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
            · rfl
            · exact absurd (h1 ▸ hu2.1) hv0C
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              rw [Finset.mem_filter] at he
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
              rcases Sym2.mem_iff.mp he.2.1 with rfl | rfl
              · rcases he.2.2 with ⟨w, hw, hwC⟩
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact absurd hwC hv0C
                · exact ⟨w, Finset.mem_filter.mpr ⟨hwC, huv⟩, rfl⟩
              · rcases he.2.2 with ⟨w, hw, hwC⟩
                rcases Sym2.mem_iff.mp hw with rfl | rfl
                · exact ⟨w, Finset.mem_filter.mpr ⟨hwC, huv.symm⟩, Sym2.eq_swap⟩
                · exact absurd hwC hv0C
        have hc1 : E1.card = (Φ ⟨G, hGconn, hGC⟩).2.1.1.edgeFinset.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map (fun a => (eC.symm a).1) e) ?_ ?_ ?_
          · intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              rw [Finset.mem_filter]
              refine ⟨SimpleGraph.mem_edgeFinset.mpr he, fun x hx => ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (eC.symm a).2
              · exact (eC.symm b).2
          · intro e1 _ e2 _ h
            exact Sym2.map.injective (Subtype.val_injective.comp eC.symm.injective) h
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              rw [Finset.mem_filter] at he
              have hu : u ∈ C := he.2 u (Sym2.mem_mk_left u v)
              have hv : v ∈ C := he.2 v (Sym2.mem_mk_right u v)
              refine ⟨s(eC ⟨u, hu⟩, eC ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
              simpa [Φ] using huv
        have hc2 : E2.card = (Φ ⟨G, hGconn, hGC⟩).2.2.1.edgeFinset.card := by
          symm
          refine Finset.card_bij (fun e _ => Sym2.map (fun a => (eR.symm a).1) e) ?_ ?_ ?_
          · intro e he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              rw [Finset.mem_filter]
              refine ⟨SimpleGraph.mem_edgeFinset.mpr he, fun x hx => ?_⟩
              simp only [Sym2.map_mk, Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (eR.symm a).2
              · exact (eR.symm b).2
          · intro e1 _ e2 _ h
            exact Sym2.map.injective (Subtype.val_injective.comp eR.symm.injective) h
          · intro e he
            induction e using Sym2.ind with
            | _ u v =>
              rw [Finset.mem_filter] at he
              have hu : u ∉ C := he.2 u (Sym2.mem_mk_left u v)
              have hv : v ∉ C := he.2 v (Sym2.mem_mk_right u v)
              refine ⟨s(eR ⟨u, hu⟩, eR ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
              have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
              simpa [Φ] using huv
        rw [hunion, Finset.card_union_of_disjoint hdisj0_12, Finset.card_union_of_disjoint hdisj12,
          hc0, hc1, hc2, add_assoc]
      -- Sum over FibType using Φ
      have halign : (∑ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin m) => G.Connected).filter
          (fun G => comp1Avoid0 hm G = C), (X - 1 : Polynomial ℤ) ^ G.edgeFinset.card) =
          ∑ G : FibType, (X - 1 : Polynomial ℤ) ^ G.1.edgeFinset.card := by
        rw [Finset.filter_filter]
        exact Finset.sum_subtype _ (fun _ => by simp) _
      rw [halign]
      have hsum : (∑ G : FibType, (X - 1 : Polynomial ℤ) ^ G.1.edgeFinset.card) =
          ∑ p : DecompType,
            (X - 1 : Polynomial ℤ) ^ p.1.1.card *
              ((X - 1 : Polynomial ℤ) ^ p.2.1.1.edgeFinset.card *
                (X - 1 : Polynomial ℤ) ^ p.2.2.1.edgeFinset.card) := by
        refine Fintype.sum_equiv Φ _ _ ?_
        intro G
        rw [hedge G, pow_add, pow_add, mul_assoc]
      rw [hsum]
      rw [sum_prod_mul3
        (fun S : {S : Finset (Fin m) // S ⊆ C ∧ S.Nonempty} =>
          (X - 1 : Polynomial ℤ) ^ S.1.card)
        (fun H1 : {H1 : SimpleGraph (Fin k) // H1.Connected} =>
          (X - 1 : Polynomial ℤ) ^ H1.1.edgeFinset.card)
        (fun H2 : {H2 : SimpleGraph (Fin (m - k)) // H2.Connected} =>
          (X - 1 : Polynomial ℤ) ^ H2.1.edgeFinset.card)]
      have hS_sum : (∑ S : {S : Finset (Fin m) // S ⊆ C ∧ S.Nonempty},
          (X - 1 : Polynomial ℤ) ^ S.1.card) = X ^ k - 1 := by
        have hall : (∑ S ∈ Finset.powerset C, (X - 1 : Polynomial ℤ) ^ S.card) = X ^ k := by
          have h1 : (X : Polynomial ℤ) ^ k = ∏ _u ∈ C, (1 + (X - 1 : Polynomial ℤ)) := by
            rw [Finset.prod_const]; congr 1; ring
          rw [h1, Finset.prod_one_add]
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.prod_const]
        have hsplit : (∑ S ∈ Finset.powerset C, (X - 1 : Polynomial ℤ) ^ S.card) =
            1 + ∑ S ∈ (Finset.powerset C).erase ∅, (X - 1 : Polynomial ℤ) ^ S.card := by
          rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset C)]
          simp
        have hsub : (∑ S : {S : Finset (Fin m) // S ⊆ C ∧ S.Nonempty},
            (X - 1 : Polynomial ℤ) ^ S.1.card) =
            ∑ S ∈ (Finset.powerset C).erase ∅, (X - 1 : Polynomial ℤ) ^ S.card := by
          rw [← Finset.sum_coe_sort ((Finset.powerset C).erase ∅)]
          let eS : {S : Finset (Fin m) // S ⊆ C ∧ S.Nonempty} ≃
              ↥((Finset.powerset C).erase ∅) :=
            { toFun := fun ⟨S, hSsub, hSne⟩ =>
                ⟨S, Finset.mem_erase.mpr ⟨hSne.ne_empty, Finset.mem_powerset.mpr hSsub⟩⟩
              invFun := fun ⟨S, hS⟩ =>
                ⟨S, Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2,
                  Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv eS
            (fun S => ((X : Polynomial ℤ) - 1) ^ S.1.card)
            (fun S => ((X : Polynomial ℤ) - 1) ^ S.1.card)
            (fun _ => rfl)
        rw [hsub]
        linear_combination hall - hsplit
      rw [hS_sum]
      have hH1_sum : (∑ H1 : {H1 : SimpleGraph (Fin k) // H1.Connected},
          (X - 1 : Polynomial ℤ) ^ H1.1.edgeFinset.card) = connGraphPoly k :=
        sum_conn_eq_connGraphPoly
      have hH2_sum : (∑ H2 : {H2 : SimpleGraph (Fin (m - k)) // H2.Connected},
          (X - 1 : Polynomial ℤ) ^ H2.1.edgeFinset.card) = connGraphPoly (m - k) :=
        sum_conn_eq_connGraphPoly
      rw [hH1_sum, hH2_sum, ← mul_assoc]
    rw [Finset.sum_congr rfl hfib]
    -- Group ValidC by k = C.card ∈ Icc 1 (m - 1)
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (m - 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
      have hconst : ∀ C ∈ ValidC.filter (fun C => C.card = k),
          (X ^ C.card - 1) * connGraphPoly C.card * connGraphPoly (m - C.card) =
            (X ^ k - 1) * connGraphPoly k * connGraphPoly (m - k) := by
        intro C hC; rw [(Finset.mem_filter.mp hC).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [card_subsets_avoid0_mem1 hm hk1 hkm]
      simp [mul_assoc]
    · intro C hC
      rw [Finset.mem_Icc]
      have hv0C : v0 ∉ C := (Finset.mem_filter.mp hC).2.1
      have hv1C : v1 ∈ C := (Finset.mem_filter.mp hC).2.2
      refine ⟨Finset.card_pos.mpr ⟨v1, hv1C⟩, ?_⟩
      have hsub : C ⊆ Finset.univ.erase v0 := by
        intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv0C (h ▸ hx), Finset.mem_univ x⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
  · intro G _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v0_notMem_comp1Avoid0 hm G, v1_mem_comp1Avoid0 hm G⟩

/-- Helper: transporting a tree along an equivalence `α ≃ β` preserves `IsTree`. -/
lemma isTree_map_equiv {α β : Type*} (e : α ≃ β) {T : SimpleGraph α} (hT : T.IsTree) :
    (T.map e.toEmbedding).IsTree := by
  have iso : T ≃g T.map e.toEmbedding :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [SimpleGraph.map_adj (f := e.toEmbedding)]
        exact ⟨fun ⟨x, y, hxy, hx, hy⟩ => by
            have hx' : x = a := e.injective hx
            have hy' : y = b := e.injective hy
            rwa [← hx', ← hy'],
          fun h => ⟨a, b, h, rfl, rfl⟩⟩ }
  exact (SimpleGraph.Iso.isTree_iff iso).mp hT

/-- Mallows–Riordan–Kreweras recurrence for `treeInversionPoly`:
for all `m ≥ 2`, `J_m(X) = ∑_{k=1}^{m-1} C(m-2, k-1) * (∑_{j < k} X^j) * J_k(X) * J_{m-k}(X)`. -/
theorem treeInversionPoly_kreweras {m : ℕ} (hm : 2 ≤ m) :
    treeInversionPoly m =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        (Nat.choose (m - 2) (k - 1) : Polynomial ℤ) *
          (∑ j ∈ Finset.range k, X ^ j) * treeInversionPoly k * treeInversionPoly (m - k) := by
  classical
  cases m with
  | zero => omega
  | succ m' =>
    have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
    let v0 : Fin (m' + 1) := ⟨0, hm_pos⟩
    let v1 : Fin (m' + 1) := ⟨1, by omega⟩
    conv_lhs => unfold treeInversionPoly
    dsimp only
    let ValidC := Finset.univ.filter fun C : Finset (Fin (m' + 1)) => v0 ∉ C ∧ v1 ∈ C
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp1Avoid0 hm) (t := ValidC)]
    · have hfib : ∀ C ∈ ValidC,
          (∑ T ∈ (Finset.univ.filter fun T : SimpleGraph (Fin (m' + 1)) => T.IsTree).filter
              (fun T => comp1Avoid0 hm T = C),
            X ^ treeInvCount hm_pos T) =
          (∑ j ∈ Finset.range C.card, X ^ j) * treeInversionPoly C.card *
            treeInversionPoly (m' + 1 - C.card) := by
        intro C hC
        have hv0C : v0 ∉ C := (Finset.mem_filter.mp hC).2.1
        have hv1C : v1 ∈ C := (Finset.mem_filter.mp hC).2.2
        let k := C.card
        have hk_pos : 0 < k := Finset.card_pos.mpr ⟨v1, hv1C⟩
        have hmk_pos : 0 < m' + 1 - k := by
          have hle : k ≤ m' := by
            have hsub : C ⊆ Finset.univ.erase v0 := by
              intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv0C (h ▸ hx), Finset.mem_univ x⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at this
            simpa using this
          omega
        -- Order-preserving bijection eR : {u // u ∉ C} ≃o Fin (m' + 1 - k) sending v0 ↦ 0!
        have hcardR : (Finset.univ \ C).card = m' + 1 - k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        let oR : {u : Fin (m' + 1) // u ∈ Finset.univ \ C} ≃o Fin (m' + 1 - k) :=
          (Finset.orderIsoOfFin (Finset.univ \ C) hcardR).symm
        let eR : {u : Fin (m' + 1) // u ∉ C} ≃o Fin (m' + 1 - k) :=
          { toEquiv := (Equiv.subtypeEquivRight (q := fun u : Fin (m' + 1) => u ∈ Finset.univ \ C)
              (fun u => by simp)).trans oR.toEquiv
            map_rel_iff' := by intro a b; exact oR.map_rel_iff }
        have heR0 : eR ⟨v0, hv0C⟩ = ⟨0, hmk_pos⟩ := by
          apply Fin.ext
          by_contra hne
          have hpos : 0 < (eR ⟨v0, hv0C⟩).1 := Nat.pos_of_ne_zero hne
          let a0 := eR.symm ⟨0, hmk_pos⟩
          have hlt : eR a0 < eR ⟨v0, hv0C⟩ := by
            change (eR (eR.symm ⟨0, hmk_pos⟩)).1 < (eR ⟨v0, hv0C⟩).1
            simpa using hpos
          have ha0_lt : a0.1 < v0 := (eR.lt_iff_lt).mp hlt
          exact Nat.not_lt_zero a0.1.1 ha0_lt
        -- For each fixed r ∈ C, construct eC r : {u // u ∈ C} ≃ Fin k sending r ↦ 0 and
        -- order-preserving on C \ {r}!
        let eC (r : {u : Fin (m' + 1) // u ∈ C}) : {u : Fin (m' + 1) // u ∈ C} ≃ Fin k :=
          let hcardEr : (C.erase r.1).card = k - 1 := Finset.card_erase_of_mem r.2
          let oEr : {u : Fin (m' + 1) // u ∈ C.erase r.1} ≃o Fin (k - 1) :=
            (Finset.orderIsoOfFin (C.erase r.1) hcardEr).symm
          let kpred : ℕ := k - 1
          have hk_eq : kpred + 1 = k := Nat.sub_add_cancel hk_pos
          { toFun := fun u =>
              if hu : u.1 = r.1 then ⟨0, hk_pos⟩
              else ⟨(oEr ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).1 + 1, by omega⟩
            invFun := fun i =>
              if hi : i.1 = 0 then r
              else
                let j : Fin (k - 1) := ⟨i.1 - 1, by omega⟩
                ⟨(oEr.symm j).1, (Finset.mem_erase.mp (oEr.symm j).2).2⟩
            left_inv := fun ⟨u, hu⟩ => by
              by_cases hur : u = r.1
              · simp only [dif_pos hur, ↓reduceDIte]
                exact Subtype.ext hur.symm
              · simp only [dif_neg hur, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceDIte, Nat.add_sub_cancel]
                apply Subtype.ext
                simpa using congrArg Subtype.val
                  (oEr.symm_apply_apply ⟨u, Finset.mem_erase.mpr ⟨hur, hu⟩⟩)
            right_inv := fun i => by
              by_cases hi : i.1 = 0
              · simp [hi, Fin.ext_iff]
              · simp only [dif_neg hi]
                have hne : (oEr.symm ⟨i.1 - 1, by omega⟩).1 ≠ r.1 :=
                  (Finset.mem_erase.mp (oEr.symm ⟨i.1 - 1, by omega⟩).2).1
                rw [dif_neg hne]
                apply Fin.ext
                have hval : (oEr (oEr.symm ⟨i.1 - 1, by omega⟩)).1 = i.1 - 1 := by simp
                dsimp only
                rw [hval]
                omega }
        have heC_r : ∀ r : {u : Fin (m' + 1) // u ∈ C}, eC r r = ⟨0, hk_pos⟩ := fun r => by
          simp [eC]
        have heC_lt : ∀ (r : {u : Fin (m' + 1) // u ∈ C}) (a b : {u : Fin (m' + 1) // u ∈ C}),
            a ≠ r → b ≠ r → (eC r a < eC r b ↔ a.1 < b.1) := by
          intro r a b ha hb
          have ha' : a.1 ≠ r.1 := fun h => ha (Subtype.ext h)
          have hb' : b.1 ≠ r.1 := fun h => hb (Subtype.ext h)
          simp only [eC, Equiv.coe_fn_mk, dif_neg ha', dif_neg hb', Fin.lt_def,
            Nat.add_lt_add_iff_right]
          exact ((Finset.orderIsoOfFin (C.erase r.1) (Finset.card_erase_of_mem r.2)).symm.lt_iff_lt
            (x := ⟨a.1, Finset.mem_erase.mpr ⟨ha', a.2⟩⟩)
            (y := ⟨b.1, Finset.mem_erase.mpr ⟨hb', b.2⟩⟩))
        -- Bijection FibTree ≃ {r // r ∈ C} × {T1 : SimpleGraph (Fin k) // T1.IsTree} × {T2 : SimpleGraph (Fin (m'+1-k)) // T2.IsTree}
        let FibTree := {T : SimpleGraph (Fin (m' + 1)) // T.IsTree ∧ comp1Avoid0 hm T = C}
        let DecompTree := {r : Fin (m' + 1) // r ∈ C} ×
          {T1 : SimpleGraph (Fin k) // T1.IsTree} ×
          {T2 : SimpleGraph (Fin (m' + 1 - k)) // T2.IsTree}
        -- Helper: for T ∈ FibTree, there is a UNIQUE r ∈ C adjacent to v0!
        have hexistsUnique_r : ∀ T : FibTree, ∃! r : Fin (m' + 1), r ∈ C ∧ T.1.Adj v0 r := by
          intro ⟨T, hTtree, hTC⟩
          have hcut : ∀ u ∈ C, ∀ w ∉ C, T.Adj u w → w = v0 := by
            intro u hu w hw huw
            by_contra hw0
            apply hw
            rw [← hTC] at hu ⊢
            unfold comp1Avoid0 ReachAvoid at hu ⊢
            rw [Finset.mem_filter] at hu ⊢
            rcases hu.2 with ⟨p, hp⟩
            refine ⟨Finset.mem_univ w, p.concat huw, ?_⟩
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hp h
            · exact hw0 h.symm
          obtain ⟨p⟩ := hTtree.connected v1 v0
          have hex : ∀ {a b : Fin (m' + 1)} (q : T.Walk a b), a ∈ C → b = v0 → ∃ u ∈ C, T.Adj v0 u := by
            intro a b q
            induction q with
            | nil => intro ha hb; subst hb; exact absurd ha hv0C
            | @cons x y z hxy q' ih =>
              intro hx hz
              by_cases hy : y ∈ C
              · exact ih hy hz
              · have hy0 : y = v0 := hcut x hx y hy hxy
                subst hy0
                exact ⟨x, hx, hxy.symm⟩
          obtain ⟨r, hrC, hradj⟩ := hex p hv1C rfl
          refine ⟨r, ⟨hrC, hradj⟩, ?_⟩
          rintro r' ⟨hr'C, hr'adj⟩
          by_contra hne
          -- Construct two distinct paths from r' to r: one via v0, one avoiding v0 inside C!
          have hr_reach : ReachAvoid T v0 v1 r := by
            have := hTC.symm ▸ hrC
            exact (Finset.mem_filter.mp this).2
          have hr'_reach : ReachAvoid T v0 v1 r' := by
            have := hTC.symm ▸ hr'C
            exact (Finset.mem_filter.mp this).2
          rcases hr_reach with ⟨p1, hp1⟩
          rcases hr'_reach with ⟨p2, hp2⟩
          let w_avoid := p2.reverse.append p1
          let q1 := w_avoid.toPath
          have hq1_avoid : v0 ∉ q1.1.support := by
            intro hv0_in
            have hv0_w := SimpleGraph.Walk.support_toPath_subset_support w_avoid hv0_in
            rw [SimpleGraph.Walk.support_append] at hv0_w
            rcases List.mem_append.mp hv0_w with h | h
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h
              exact hp2 h
            · exact hp1 (List.mem_of_mem_tail h)
          let q2_walk : T.Walk r' r :=
            SimpleGraph.Walk.cons hr'adj.symm (SimpleGraph.Walk.cons hradj SimpleGraph.Walk.nil)
          have hq2_path : q2_walk.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            have hne1 : r' ≠ v0 := fun h => hv0C (h ▸ hr'C)
            have hne2 : v0 ≠ r := fun h => hv0C (h ▸ hrC)
            simp [q2_walk, hne1, hne2, hne]
          have heq := (hTtree.isAcyclic.subsingleton_path r' r).elim q1 ⟨q2_walk, hq2_path⟩
          have hv0_q2 : v0 ∈ q2_walk.support := by simp [q2_walk]
          rw [← congrArg (fun p : T.Path r' r => p.1.support) heq] at hv0_q2
          exact hq1_avoid hv0_q2
        let invTree : DecompTree → FibTree := fun ⟨r, ⟨T1, hT1⟩, ⟨T2, hT2⟩⟩ =>
          let T : SimpleGraph (Fin (m' + 1)) :=
            { Adj := fun u v =>
                (∃ (hu : u ∈ C) (hv : v ∈ C), T1.Adj (eC r ⟨u, hu⟩) (eC r ⟨v, hv⟩)) ∨
                (∃ (hu : u ∉ C) (hv : v ∉ C), T2.Adj (eR ⟨u, hu⟩) (eR ⟨v, hv⟩)) ∨
                (u = v0 ∧ v = r.1) ∨ (v = v0 ∧ u = r.1)
              symm := ⟨fun _ _ h => by
                rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨hv, hu, h.symm⟩
                · exact Or.inr (Or.inl ⟨hv, hu, h.symm⟩)
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
              loopless := ⟨fun u h => by
                rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
                · exact T1.loopless.irrefl _ h
                · exact T2.loopless.irrefl _ h
                · exact hv0C (h ▸ r.2)
                · exact hv0C (h ▸ r.2)⟩ }
          have hpush1 : ∀ {a b : Fin k} (p : T1.Walk a b),
              ReachAvoid T v0 ((eC r).symm a).1 ((eC r).symm b).1 := by
            intro a b p
            induction p with
            | @nil u =>
              refine ⟨SimpleGraph.Walk.nil, ?_⟩
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
              intro h; exact hv0C (h ▸ ((eC r).symm u).2)
            | @cons x y z hxy _ ih =>
              rcases ih with ⟨q, hq⟩
              have hadj : T.Adj ((eC r).symm x).1 ((eC r).symm y).1 :=
                Or.inl ⟨((eC r).symm x).2, ((eC r).symm y).2, by simpa using hxy⟩
              refine ⟨SimpleGraph.Walk.cons hadj q, ?_⟩
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
              rintro (h | h)
              · exact hv0C (h ▸ ((eC r).symm x).2)
              · exact hq h
          have hpush2 : ∀ {a b : Fin (m' + 1 - k)} (p : T2.Walk a b),
              T.Reachable (eR.symm a).1 (eR.symm b).1 := by
            intro a b p
            induction p with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy _ ih =>
              have hadj : T.Adj (eR.symm x).1 (eR.symm y).1 :=
                Or.inr (Or.inl ⟨(eR.symm x).2, (eR.symm y).2, by simpa using hxy⟩)
              exact (SimpleGraph.Adj.reachable hadj).trans ih
          have hTconn : T.Connected := by
            have : Nonempty (Fin (m' + 1)) := ⟨v0⟩
            refine SimpleGraph.Connected.mk fun a b => ?_
            have hto0 : ∀ u : Fin (m' + 1), T.Reachable v0 u := by
              intro u
              by_cases hu : u ∈ C
              · have h0r : T.Adj v0 r.1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                obtain ⟨w⟩ := hT1.connected (eC r r) (eC r ⟨u, hu⟩)
                obtain ⟨q, _⟩ := hpush1 w
                exact (SimpleGraph.Adj.reachable h0r).trans (by simpa using q.reachable)
              · obtain ⟨w⟩ := hT2.connected (eR ⟨v0, hv0C⟩) (eR ⟨u, hu⟩)
                simpa using hpush2 w
            exact (hto0 a).symm.trans (hto0 b)
          -- Show T.IsAcyclic via isAcyclic_iff_forall_adj_isBridge
          have hTacyc : T.IsAcyclic := by
            rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
            intro u v huv
            rw [SimpleGraph.isBridge_iff]
            intro hreach
            obtain ⟨w⟩ := hreach
            let Tdel := T.deleteEdges {s(u, v)}
            have hcutOut : ∀ x ∈ C, ∀ y ∉ C, Tdel.Adj x y → y = v0 := by
              intro x hx y hy hxy
              have h1 : T.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy).1
              rcases h1 with ⟨_, hyC, _⟩ | ⟨hnx, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd hyC hy
              · exact absurd hx hnx
              · exact absurd hx hv0C
              · rfl
            have hcutIn : ∀ x ∈ C, ∀ y ∉ C, Tdel.Adj x y → x = r.1 := by
              intro x hx y hy hxy
              have h1 : T.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy).1
              rcases h1 with ⟨_, hyC, _⟩ | ⟨hnx, _, _⟩ | ⟨rfl, _⟩ | ⟨_, hxr⟩
              · exact absurd hyC hy
              · exact absurd hx hnx
              · exact absurd hx hv0C
              · exact hxr
            rcases huv with ⟨hu, hv, hadj1⟩ | ⟨hu, hv, hadj2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · -- Edge inside C: splice detours outside C to get walk in T1.deleteEdges {s(eC r u, eC r v)}!
              obtain ⟨q, hq⟩ := walk_stay_in Tdel C r.1 r.2 hcutIn hu hv w
              have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT1.isAcyclic hadj1
              rw [SimpleGraph.isBridge_iff] at hbr
              apply hbr
              have hlift : ∀ {x y : Fin (m' + 1)} (hx : x ∈ C) (hy : y ∈ C)
                  (p : Tdel.Walk x y), (∀ t ∈ p.support, t ∈ C) →
                  (T1.deleteEdges {s(eC r ⟨u, hu⟩, eC r ⟨v, hv⟩)}).Reachable
                    (eC r ⟨x, hx⟩) (eC r ⟨y, hy⟩) := by
                intro x y hx hy p hp
                induction p with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a1 a2 a3 ha12 p' ih =>
                  have ha12' := SimpleGraph.deleteEdges_adj.mp ha12
                  have ha2 : a2 ∈ C := hp a2 (by simp)
                  have hTadj : T1.Adj (eC r ⟨a1, hx⟩) (eC r ⟨a2, ha2⟩) := by
                    rcases ha12'.1 with ⟨_, _, h⟩ | ⟨hna, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact h
                    · exact absurd hx hna
                    · exact absurd hx hv0C
                    · exact absurd ha2 hv0C
                  have hne : s(eC r ⟨a1, hx⟩, eC r ⟨a2, ha2⟩) ≠
                      s(eC r ⟨u, hu⟩, eC r ⟨v, hv⟩) := by
                    intro heq
                    apply ha12'.2
                    rw [Set.mem_singleton_iff, Sym2.eq_iff]
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left
                      exact ⟨congrArg Subtype.val ((eC r).injective h1),
                        congrArg Subtype.val ((eC r).injective h2)⟩
                    · right
                      exact ⟨congrArg Subtype.val ((eC r).injective h1),
                        congrArg Subtype.val ((eC r).injective h2)⟩
                  have hadj' : (T1.deleteEdges {s(eC r ⟨u, hu⟩, eC r ⟨v, hv⟩)}).Adj
                      (eC r ⟨a1, hx⟩) (eC r ⟨a2, ha2⟩) :=
                    SimpleGraph.deleteEdges_adj.mpr ⟨hTadj, by simpa using hne⟩
                  exact (SimpleGraph.Adj.reachable hadj').trans
                    (ih ha2 hy (fun t ht => hp t (by simp [ht])))
              exact hlift hu hv q hq
            · -- Edge inside Cᶜ: splice detours into C!
              obtain ⟨q, hq⟩ := walk_stay_compl Tdel C v0 hv0C hcutOut hu hv w
              have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT2.isAcyclic hadj2
              rw [SimpleGraph.isBridge_iff] at hbr
              apply hbr
              have hlift : ∀ {x y : Fin (m' + 1)} (hx : x ∉ C) (hy : y ∉ C)
                  (p : Tdel.Walk x y), (∀ t ∈ p.support, t ∉ C) →
                  (T2.deleteEdges {s(eR ⟨u, hu⟩, eR ⟨v, hv⟩)}).Reachable
                    (eR ⟨x, hx⟩) (eR ⟨y, hy⟩) := by
                intro x y hx hy p hp
                induction p with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a1 a2 a3 ha12 p' ih =>
                  have ha12' := SimpleGraph.deleteEdges_adj.mp ha12
                  have ha2 : a2 ∉ C := hp a2 (by simp)
                  have hTadj : T2.Adj (eR ⟨a1, hx⟩) (eR ⟨a2, ha2⟩) := by
                    rcases ha12'.1 with ⟨ha1, _, _⟩ | ⟨_, _, h⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact absurd ha1 hx
                    · exact h
                    · exact absurd r.2 ha2
                    · exact absurd r.2 hx
                  have hne : s(eR ⟨a1, hx⟩, eR ⟨a2, ha2⟩) ≠
                      s(eR ⟨u, hu⟩, eR ⟨v, hv⟩) := by
                    intro heq
                    apply ha12'.2
                    rw [Set.mem_singleton_iff, Sym2.eq_iff]
                    rw [Sym2.eq_iff] at heq
                    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · left
                      exact ⟨congrArg Subtype.val (eR.injective h1),
                        congrArg Subtype.val (eR.injective h2)⟩
                    · right
                      exact ⟨congrArg Subtype.val (eR.injective h1),
                        congrArg Subtype.val (eR.injective h2)⟩
                  have hadj' : (T2.deleteEdges {s(eR ⟨u, hu⟩, eR ⟨v, hv⟩)}).Adj
                      (eR ⟨a1, hx⟩) (eR ⟨a2, ha2⟩) :=
                    SimpleGraph.deleteEdges_adj.mpr ⟨hTadj, by simpa using hne⟩
                  exact (SimpleGraph.Adj.reachable hadj').trans
                    (ih ha2 hy (fun t ht => hp t (by simp [ht])))
              exact hlift hu hv q hq
            · -- Cut edge (v0, r.1): no edge remains between Cᶜ and C in Tdel!
              have hstay : ∀ {x y : Fin (m' + 1)} (p : Tdel.Walk x y), x ∉ C → y ∉ C := by
                intro x y p
                induction p with
                | nil => exact id
                | @cons a1 a2 a3 ha12 _ ih =>
                  intro ha1
                  have ha12' := SimpleGraph.deleteEdges_adj.mp ha12
                  have ha2 : a2 ∉ C := by
                    intro ha2C
                    rcases ha12'.1 with ⟨ha1C, _, _⟩ | ⟨_, hna2, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ha1 ha1C
                    · exact hna2 ha2C
                    · exact ha12'.2 (Set.mem_singleton _)
                    · exact ha1 r.2
                  exact ih ha2
              exact hstay w hv0C r.2
            · -- Cut edge (r.1, v0): same!
              have hstay : ∀ {x y : Fin (m' + 1)} (p : Tdel.Walk x y), x ∈ C → y ∈ C := by
                intro x y p
                induction p with
                | nil => exact id
                | @cons a1 a2 a3 ha12 _ ih =>
                  intro ha1
                  have ha12' := SimpleGraph.deleteEdges_adj.mp ha12
                  have ha2 : a2 ∈ C := by
                    by_contra ha2nC
                    rcases ha12'.1 with ⟨_, ha2C, _⟩ | ⟨hna1, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ha2nC ha2C
                    · exact hna1 ha1
                    · exact hv0C ha1
                    · exact ha12'.2 (Set.mem_singleton _)
                  exact ih ha2
              exact hv0C (hstay w r.2)
          have hTC : comp1Avoid0 hm T = C := by
            ext u
            simp only [comp1Avoid0, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨p, hp⟩
              have hstay : ∀ {x y : Fin (m' + 1)} (w : T.Walk x y),
                  v0 ∉ w.support → x ∈ C → y ∈ C := by
                intro x y w hw hx
                induction w with
                | nil => exact hx
                | @cons a1 a2 a3 ha12 w' ih =>
                  have ha2_ne0 : a2 ≠ v0 := fun h => hw (by
                    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                    exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w'))
                  have ha1_ne0 : a1 ≠ v0 := fun h => hw (by simp [h])
                  have ha2 : a2 ∈ C := by
                    rcases ha12 with ⟨_, hb, _⟩ | ⟨hna, _, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hb
                    · exact absurd hx hna
                    · exact absurd rfl ha1_ne0
                    · exact absurd rfl ha2_ne0
                  exact ih (fun h => hw (by simp [h])) ha2
              exact hstay p hp hv1C
            · intro hu
              obtain ⟨w⟩ := hT1.connected (eC r ⟨v1, hv1C⟩) (eC r ⟨u, hu⟩)
              simpa [v0, v1] using hpush1 w
          ⟨T, ⟨hTconn, hTacyc⟩, hTC⟩
        let Φ : FibTree ≃ DecompTree :=
          { toFun := fun T =>
              let rVal := (hexistsUnique_r T).choose
              have hrSpec : rVal ∈ C ∧ T.1.Adj v0 rVal := (hexistsUnique_r T).choose_spec.1
              let r : {u : Fin (m' + 1) // u ∈ C} := ⟨rVal, hrSpec.1⟩
              let T1 : SimpleGraph (Fin k) :=
                { Adj := fun a b => T.1.Adj ((eC r).symm a).1 ((eC r).symm b).1
                  symm := ⟨fun _ _ h => h.symm⟩
                  loopless := ⟨fun _ h => T.1.loopless.irrefl _ h⟩ }
              let T2 : SimpleGraph (Fin (m' + 1 - k)) :=
                { Adj := fun a b => T.1.Adj (eR.symm a).1 (eR.symm b).1
                  symm := ⟨fun _ _ h => h.symm⟩
                  loopless := ⟨fun _ h => T.1.loopless.irrefl _ h⟩ }
              have hcut : ∀ u ∈ C, ∀ w ∉ C, T.1.Adj u w → w = v0 := by
                intro u hu w hw huw
                by_contra hw0
                apply hw
                rw [← T.2.2] at hu ⊢
                unfold comp1Avoid0 ReachAvoid at hu ⊢
                rw [Finset.mem_filter] at hu ⊢
                rcases hu.2 with ⟨p, hp⟩
                refine ⟨Finset.mem_univ w, p.concat huw, ?_⟩
                rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
                rintro (h | h)
                · exact hp h
                · exact hw0 h.symm
              have hT1_conn : T1.Connected := by
                have : Nonempty (Fin k) := ⟨eC r r⟩
                refine SimpleGraph.Connected.mk fun a b => ?_
                have hto1 : ∀ u (hu : u ∈ C), T1.Reachable (eC r ⟨v1, hv1C⟩) (eC r ⟨u, hu⟩) := by
                  intro u hu
                  have hu' : u ∈ comp1Avoid0 hm T.1 := T.2.2.symm ▸ hu
                  rcases (Finset.mem_filter.mp hu').2 with ⟨p, hp⟩
                  have hlift : ∀ {x y : Fin (m' + 1)} (hx : x ∈ C) (hy : y ∈ C) (w : T.1.Walk x y),
                      v0 ∉ w.support → T1.Reachable (eC r ⟨x, hx⟩) (eC r ⟨y, hy⟩) := by
                    intro x y hx hy w hw
                    induction w with
                    | nil => exact SimpleGraph.Reachable.refl _
                    | @cons a1 a2 a3 ha12 w' ih =>
                      have ha2_ne0 : a2 ≠ v0 := fun h => hw (by
                        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                        exact Or.inr (h ▸ SimpleGraph.Walk.start_mem_support w'))
                      have ha2C : a2 ∈ C := by
                        by_contra hnot; exact ha2_ne0 (hcut a1 hx a2 hnot ha12)
                      have hadj : T1.Adj (eC r ⟨a1, hx⟩) (eC r ⟨a2, ha2C⟩) := by
                        show T.1.Adj ((eC r).symm (eC r ⟨a1, hx⟩)).1 ((eC r).symm (eC r ⟨a2, ha2C⟩)).1
                        simpa using ha12
                      exact (SimpleGraph.Adj.reachable hadj).trans
                        (ih ha2C hy (fun h => hw (by simp [h])))
                  exact hlift hv1C hu p hp
                simpa using (hto1 ((eC r).symm a).1 ((eC r).symm a).2).symm.trans
                  (hto1 ((eC r).symm b).1 ((eC r).symm b).2)
              have hT1_acyc : T1.IsAcyclic := by
                have hinj : Function.Injective (fun a : Fin k => ((eC r).symm a).1) :=
                  Subtype.val_injective.comp (eC r).symm.injective
                exact T.2.1.isAcyclic.comap ⟨fun a => ((eC r).symm a).1, fun h => h⟩ hinj
              have hT2_conn : T2.Connected := by
                have : Nonempty (Fin (m' + 1 - k)) := ⟨eR ⟨v0, hv0C⟩⟩
                refine SimpleGraph.Connected.mk fun a b => ?_
                obtain ⟨p⟩ := T.2.1.connected (eR.symm a).1 (eR.symm b).1
                obtain ⟨q, hq⟩ := walk_stay_compl T.1 C v0 hv0C hcut (eR.symm a).2 (eR.symm b).2 p
                have hlift : ∀ {x y : Fin (m' + 1)} (hx : x ∉ C) (hy : y ∉ C) (w : T.1.Walk x y),
                    (∀ t ∈ w.support, t ∉ C) → T2.Reachable (eR ⟨x, hx⟩) (eR ⟨y, hy⟩) := by
                  intro x y hx hy w hw
                  induction w with
                  | nil => exact SimpleGraph.Reachable.refl _
                  | @cons a1 a2 a3 ha12 w' ih =>
                    have ha2 : a2 ∉ C := hw a2 (by simp)
                    have hadj : T2.Adj (eR ⟨a1, hx⟩) (eR ⟨a2, ha2⟩) := by
                      show T.1.Adj (eR.symm (eR ⟨a1, hx⟩)).1 (eR.symm (eR ⟨a2, ha2⟩)).1
                      simpa using ha12
                    exact (SimpleGraph.Adj.reachable hadj).trans
                      (ih ha2 hy (fun t ht => hw t (by simp [ht])))
                simpa using hlift (eR.symm a).2 (eR.symm b).2 q hq
              have hT2_acyc : T2.IsAcyclic := by
                have hinj : Function.Injective (fun a : Fin (m' + 1 - k) => (eR.symm a).1) :=
                  Subtype.val_injective.comp eR.symm.injective
                exact T.2.1.isAcyclic.comap ⟨fun a => (eR.symm a).1, fun h => h⟩ hinj
              (r, ⟨T1, ⟨hT1_conn, hT1_acyc⟩⟩, ⟨T2, ⟨hT2_conn, hT2_acyc⟩⟩)
            invFun := invTree
            left_inv := fun ⟨T, hTtree, hTC⟩ => by
              apply Subtype.ext; ext u v
              let rVal := (hexistsUnique_r ⟨T, hTtree, hTC⟩).choose
              have hrSpec := (hexistsUnique_r ⟨T, hTtree, hTC⟩).choose_spec
              have hcut : ∀ x ∈ C, ∀ y ∉ C, T.Adj x y → y = v0 := by
                intro x hx y hy hxy
                by_contra hy0
                apply hy
                rw [← hTC] at hx ⊢
                unfold comp1Avoid0 ReachAvoid at hx ⊢
                rw [Finset.mem_filter] at hx ⊢
                rcases hx.2 with ⟨p, hp⟩
                refine ⟨Finset.mem_univ y, p.concat hxy, ?_⟩
                rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
                rintro (h | h)
                · exact hp h
                · exact hy0 h.symm
              constructor
              · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · simpa using h
                · simpa using h
                · exact hrSpec.1.2
                · exact hrSpec.1.2.symm
              · intro huv
                by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
                · exact Or.inl ⟨hu, hv, by simpa using huv⟩
                · have hv0' : v = v0 := hcut u hu v hv huv
                  have hu_eq : u = rVal := hrSpec.2 u ⟨hu, hv0' ▸ huv.symm⟩
                  exact Or.inr (Or.inr (Or.inr ⟨hv0', hu_eq⟩))
                · have hu0' : u = v0 := hcut v hv u hu huv.symm
                  have hv_eq : v = rVal := hrSpec.2 v ⟨hv, hu0' ▸ huv⟩
                  exact Or.inr (Or.inr (Or.inl ⟨hu0', hv_eq⟩))
                · exact Or.inr (Or.inl ⟨hu, hv, by simpa using huv⟩)
            right_inv := fun ⟨r, ⟨T1, hT1⟩, ⟨T2, hT2⟩⟩ => by
              let Tfull := invTree (r, ⟨T1, hT1⟩, ⟨T2, hT2⟩)
              have hr_uniq : (hexistsUnique_r Tfull).choose = r.1 := by
                have hspec := (hexistsUnique_r Tfull).choose_spec.2 r.1
                  ⟨r.2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
                exact hspec.symm
              have hr_sub : (⟨(hexistsUnique_r Tfull).choose,
                  (hexistsUnique_r Tfull).choose_spec.1.1⟩ : {u : Fin (m' + 1) // u ∈ C}) = r :=
                Subtype.ext hr_uniq
              refine Prod.ext hr_sub (Prod.ext ?_ ?_)
              · apply Subtype.ext; ext a b
                show Tfull.1.Adj ((eC ⟨(hexistsUnique_r Tfull).choose, _⟩).symm a).1
                  ((eC ⟨(hexistsUnique_r Tfull).choose, _⟩).symm b).1 ↔ T1.Adj a b
                rw [hr_sub]
                constructor
                · rintro (⟨_, _, h⟩ | ⟨hna, _, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩)
                  · simpa using h
                  · exact absurd ((eC r).symm a).2 hna
                  · exact absurd (h0 ▸ ((eC r).symm a).2) hv0C
                  · exact absurd (h0 ▸ ((eC r).symm b).2) hv0C
                · intro h; exact Or.inl ⟨((eC r).symm a).2, ((eC r).symm b).2, by simpa using h⟩
              · apply Subtype.ext; ext a b
                constructor
                · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩ | ⟨_, hrb⟩ | ⟨_, hra⟩)
                  · exact absurd ha (eR.symm a).2
                  · simpa using h
                  · exact absurd (hrb ▸ r.2) (eR.symm b).2
                  · exact absurd (hra ▸ r.2) (eR.symm a).2
                · intro h; exact Or.inr (Or.inl ⟨(eR.symm a).2, (eR.symm b).2, by simpa using h⟩) }
        -- KEY INVERSION-COUNT ADDITIVITY:
        -- treeInvCount hm_pos (Φ.invFun (r, T1, T2)) = (C.filter (· < r.1)).card + treeInvCount hk_pos T1 + treeInvCount hmk_pos T2
        have hinv_add : ∀ d : DecompTree,
            treeInvCount hm_pos (Φ.symm d).1 =
              (C.filter fun u => u < d.1.1).card +
                treeInvCount hk_pos d.2.1.1 +
                treeInvCount hmk_pos d.2.2.1 := by
          rintro ⟨r, ⟨T1, hT1⟩, ⟨T2, hT2⟩⟩
          let T := (Φ.symm (r, ⟨T1, hT1⟩, ⟨T2, hT2⟩)).1
          have hTtree : T.IsTree := (Φ.symm (r, ⟨T1, hT1⟩, ⟨T2, hT2⟩)).2.1
          -- Characterize the unique simple path from v0 to u in T depending on whether u ∈ C or u ∉ C!
          have hpath_in_C : ∀ (u : Fin (m' + 1)) (hu : u ∈ C) (p : T.Walk v0 u), p.IsPath →
              ∃ q : T1.Walk ⟨0, hk_pos⟩ (eC r ⟨u, hu⟩), q.IsPath ∧
                ∀ x : Fin (m' + 1), x ∈ p.support ↔
                  x = v0 ∨ (∃ hx : x ∈ C, eC r ⟨x, hx⟩ ∈ q.support) := by
            intro u hu p hp
            -- Construct the canonical path from v0 to u: edge (v0, r) followed by unique path in T1 from 0 to eC r u
            obtain ⟨q, hq_path, _⟩ := hT1.existsUnique_path ⟨0, hk_pos⟩ (eC r ⟨u, hu⟩)
            -- Push q to a path q_T in T from r.1 to u staying inside C
            have hpush : ∀ {a b : Fin k} (w : T1.Walk a b), w.IsPath →
                ∃ wT : T.Walk ((eC r).symm a).1 ((eC r).symm b).1,
                  wT.IsPath ∧
                  (∀ x : Fin (m' + 1), x ∈ wT.support ↔ ∃ hx : x ∈ C, eC r ⟨x, hx⟩ ∈ w.support) := by
              intro a b w hw
              induction w with
              | @nil u =>
                refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun x => ?_⟩
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
                constructor
                · rintro rfl; exact ⟨((eC r).symm u).2, by simp⟩
                · rintro ⟨hx, h⟩
                  have := congrArg (fun z => ((eC r).symm z).1) h
                  simpa using this
              | @cons a1 a2 a3 ha12 w' ih =>
                have hw' : w'.IsPath := hw.of_cons
                have ha1_notMem : a1 ∉ w'.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw |>.2
                obtain ⟨wT', hwT'p, hwT'supp⟩ := ih hw'
                have hadjT : T.Adj ((eC r).symm a1).1 ((eC r).symm a2).1 :=
                  Or.inl ⟨((eC r).symm a1).2, ((eC r).symm a2).2, by simpa using ha12⟩
                refine ⟨SimpleGraph.Walk.cons hadjT wT', ?_, ?_⟩
                · rw [SimpleGraph.Walk.cons_isPath_iff]
                  refine ⟨hwT'p, fun hmem => ?_⟩
                  obtain ⟨hx, hxmem⟩ := (hwT'supp _).mp hmem
                  have heq : eC r ⟨((eC r).symm a1).1, hx⟩ = a1 := by simp
                  rw [heq] at hxmem
                  exact ha1_notMem hxmem
                · intro x
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                  rw [hwT'supp x]
                  constructor
                  · rintro (rfl | ⟨hx, hmem⟩)
                    · exact ⟨((eC r).symm a1).2, Or.inl (by simp)⟩
                    · exact ⟨hx, Or.inr hmem⟩
                  · rintro ⟨hx, heq | hmem⟩
                    · left
                      have := congrArg (fun z => ((eC r).symm z).1) heq
                      simpa using this
                    · exact Or.inr ⟨hx, hmem⟩
            obtain ⟨qT, hqTp, hqTsupp⟩ := hpush q hq_path
            have hr0 : ((eC r).symm ⟨0, hk_pos⟩).1 = r.1 := by
              rw [← heC_r r, Equiv.symm_apply_apply]
            have hu0 : ((eC r).symm (eC r ⟨u, hu⟩)).1 = u := by simp
            let qT' : T.Walk r.1 u := qT.copy hr0 hu0
            have h0r : T.Adj v0 r.1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            let pCan : T.Walk v0 u := SimpleGraph.Walk.cons h0r qT'
            have hpCan : pCan.IsPath := by
              rw [SimpleGraph.Walk.cons_isPath_iff]
              refine ⟨by simpa [qT'] using hqTp, fun hv0in => ?_⟩
              rw [show qT'.support = qT.support by simp [qT']] at hv0in
              obtain ⟨hv0_inC, _⟩ := (hqTsupp v0).mp hv0in
              exact hv0C hv0_inC
            have hp_eq : p = pCan :=
              congrArg Subtype.val ((hTtree.isAcyclic.subsingleton_path v0 u).elim ⟨p, hp⟩ ⟨pCan, hpCan⟩)
            refine ⟨q, hq_path, fun x => ?_⟩
            rw [hp_eq]
            simp only [pCan, SimpleGraph.Walk.support_cons, List.mem_cons]
            rw [show qT'.support = qT.support by simp [qT'], hqTsupp x]
          have hpath_out_C : ∀ (u : Fin (m' + 1)) (hu : u ∉ C) (p : T.Walk v0 u), p.IsPath →
              ∃ q : T2.Walk ⟨0, hmk_pos⟩ (eR ⟨u, hu⟩), q.IsPath ∧
                ∀ x : Fin (m' + 1), x ∈ p.support ↔
                  ∃ hx : x ∉ C, eR ⟨x, hx⟩ ∈ q.support := by
            intro u hu p hp
            obtain ⟨q, hq_path, _⟩ := hT2.existsUnique_path ⟨0, hmk_pos⟩ (eR ⟨u, hu⟩)
            have hpush : ∀ {a b : Fin (m' + 1 - k)} (w : T2.Walk a b), w.IsPath →
                ∃ wT : T.Walk (eR.symm a).1 (eR.symm b).1,
                  wT.IsPath ∧
                  (∀ x : Fin (m' + 1), x ∈ wT.support ↔ ∃ hx : x ∉ C, eR ⟨x, hx⟩ ∈ w.support) := by
              intro a b w hw
              induction w with
              | @nil u =>
                refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun x => ?_⟩
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
                constructor
                · rintro rfl; exact ⟨(eR.symm u).2, by simp⟩
                · rintro ⟨hx, h⟩
                  have := congrArg (fun z => (eR.symm z).1) h
                  simpa using this
              | @cons a1 a2 a3 ha12 w' ih =>
                have hw' : w'.IsPath := hw.of_cons
                have ha1_notMem : a1 ∉ w'.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw |>.2
                obtain ⟨wT', hwT'p, hwT'supp⟩ := ih hw'
                have hadjT : T.Adj (eR.symm a1).1 (eR.symm a2).1 :=
                  Or.inr (Or.inl ⟨(eR.symm a1).2, (eR.symm a2).2, by simpa using ha12⟩)
                refine ⟨SimpleGraph.Walk.cons hadjT wT', ?_, ?_⟩
                · rw [SimpleGraph.Walk.cons_isPath_iff]
                  refine ⟨hwT'p, fun hmem => ?_⟩
                  obtain ⟨hx, hxmem⟩ := (hwT'supp _).mp hmem
                  have heq : eR ⟨(eR.symm a1).1, hx⟩ = a1 := by simp
                  rw [heq] at hxmem
                  exact ha1_notMem hxmem
                · intro x
                  simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
                  rw [hwT'supp x]
                  constructor
                  · rintro (rfl | ⟨hx, hmem⟩)
                    · exact ⟨(eR.symm a1).2, Or.inl (by simp)⟩
                    · exact ⟨hx, Or.inr hmem⟩
                  · rintro ⟨hx, heq | hmem⟩
                    · left
                      have := congrArg (fun z => (eR.symm z).1) heq
                      simpa using this
                    · exact Or.inr ⟨hx, hmem⟩
            obtain ⟨qT, hqTp, hqTsupp⟩ := hpush q hq_path
            have h0eq : (eR.symm ⟨0, hmk_pos⟩).1 = v0 := by
              rw [← heR0, OrderIso.symm_apply_apply]
            have hueq : (eR.symm (eR ⟨u, hu⟩)).1 = u := by simp
            let pCan : T.Walk v0 u := qT.copy h0eq hueq
            have hpCan : pCan.IsPath := by simpa [pCan] using hqTp
            have hp_eq : p = pCan :=
              congrArg Subtype.val ((hTtree.isAcyclic.subsingleton_path v0 u).elim ⟨p, hp⟩ ⟨pCan, hpCan⟩)
            refine ⟨q, hq_path, fun x => ?_⟩
            rw [hp_eq]
            simpa [pCan] using hqTsupp x
          -- Partition inversions (v, u) of T into three disjoint types:
          -- (A) v = r.1, u ∈ C with u < r.1
          -- (B) v ∈ C \ {r.1}, u ∈ C \ {r.1}: bijection with inversions of T1
          -- (C) v ∉ C, u ∉ C: bijection with inversions of T2
          let InvT := {p : Fin (m' + 1) × Fin (m' + 1) // IsTreeInversion hm_pos T p.1 p.2}
          let Inv1 := {p : Fin k × Fin k // IsTreeInversion hk_pos T1 p.1 p.2}
          let Inv2 := {p : Fin (m' + 1 - k) × Fin (m' + 1 - k) // IsTreeInversion hmk_pos T2 p.1 p.2}
          let InvR := {u : Fin (m' + 1) // u ∈ C ∧ u < r.1}
          have eInv : InvT ≃ (InvR ⊕ Inv1) ⊕ Inv2 :=
            { toFun := fun ⟨⟨v, u⟩, hv0, huv, hex⟩ =>
                if huC : u ∈ C then
                  if hvr : v = r.1 then
                    Sum.inl (Sum.inl ⟨u, huC, hvr ▸ huv⟩)
                  else
                    have hvC : v ∈ C := by
                      rcases hex with ⟨p, hp, hvsupp⟩
                      obtain ⟨q, _, hsupp⟩ := hpath_in_C u huC p hp
                      rcases (hsupp v).mp hvsupp with hv_eq0 | ⟨hvC, _⟩
                      · exact absurd (congrArg Fin.val hv_eq0) hv0
                      · exact hvC
                    have hur : u ≠ r.1 := by
                      intro h; subst h
                      rcases hex with ⟨p, hp, hvsupp⟩
                      have h0r : T.Adj v0 r.1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                      let p0r : T.Walk v0 r.1 := SimpleGraph.Walk.cons h0r SimpleGraph.Walk.nil
                      have hne0r : v0 ≠ r.1 := fun h0 => hv0C (h0 ▸ r.2)
                      have hp0r : p0r.IsPath := by
                        rw [SimpleGraph.Walk.isPath_def]
                        simp [p0r, hne0r]
                      have heq : p = p0r := congrArg Subtype.val
                        ((hTtree.isAcyclic.subsingleton_path v0 r.1).elim ⟨p, hp⟩ ⟨p0r, hp0r⟩)
                      rw [heq] at hvsupp
                      simp only [p0r, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                        List.mem_cons, List.not_mem_nil, or_false] at hvsupp
                      rcases hvsupp with h0 | hr1
                      · exact hv0 (congrArg Fin.val h0)
                      · exact hvr hr1
                    have hinv1 : IsTreeInversion hk_pos T1 (eC r ⟨v, hvC⟩) (eC r ⟨u, huC⟩) := by
                      refine ⟨?_, ?_, ?_⟩
                      · intro h0
                        have hveq : eC r ⟨v, hvC⟩ = eC r r := by rw [heC_r]; exact Fin.ext h0
                        exact hvr (congrArg Subtype.val ((eC r).injective hveq))
                      · exact (heC_lt r ⟨u, huC⟩ ⟨v, hvC⟩ (fun h => hur (congrArg Subtype.val h))
                          (fun h => hvr (congrArg Subtype.val h))).mpr huv
                      · rcases hex with ⟨p, hp, hvsupp⟩
                        obtain ⟨q, hqp, hsupp⟩ := hpath_in_C u huC p hp
                        refine ⟨q, hqp, ?_⟩
                        rcases (hsupp v).mp hvsupp with hv_eq0 | ⟨_, hvmem⟩
                        · exact absurd (congrArg Fin.val hv_eq0) hv0
                        · exact hvmem
                    Sum.inl (Sum.inr ⟨(eC r ⟨v, hvC⟩, eC r ⟨u, huC⟩), hinv1⟩)
                else
                  have hvnotC : v ∉ C := by
                    rcases hex with ⟨p, hp, hvsupp⟩
                    obtain ⟨q, _, hsupp⟩ := hpath_out_C u huC p hp
                    obtain ⟨hvn, _⟩ := (hsupp v).mp hvsupp
                    exact hvn
                  have hinv2 : IsTreeInversion hmk_pos T2 (eR ⟨v, hvnotC⟩) (eR ⟨u, huC⟩) := by
                    refine ⟨?_, ?_, ?_⟩
                    · intro h0
                      have hveq : eR ⟨v, hvnotC⟩ = eR ⟨v0, hv0C⟩ := by rw [heR0]; exact Fin.ext h0
                      exact hv0 (congrArg Fin.val (congrArg Subtype.val (eR.injective hveq)))
                    · exact (eR.lt_iff_lt).mpr huv
                    · rcases hex with ⟨p, hp, hvsupp⟩
                      obtain ⟨q, hqp, hsupp⟩ := hpath_out_C u huC p hp
                      refine ⟨q, hqp, ?_⟩
                      obtain ⟨_, hvmem⟩ := (hsupp v).mp hvsupp
                      exact hvmem
                  Sum.inr ⟨(eR ⟨v, hvnotC⟩, eR ⟨u, huC⟩), hinv2⟩
              invFun := fun s =>
                match s with
                | Sum.inl (Sum.inl ⟨u, huC, hur⟩) =>
                  have hinv : IsTreeInversion hm_pos T r.1 u := by
                    have hr_ne0 : r.1.1 ≠ 0 := fun h => hv0C ((show r.1 = v0 from Fin.ext h) ▸ r.2)
                    obtain ⟨p, hp, _⟩ := hTtree.existsUnique_path v0 u
                    have hr_in : r.1 ∈ p.support := by
                      obtain ⟨q, _, hsupp⟩ := hpath_in_C u huC p hp
                      rw [hsupp]
                      right
                      refine ⟨r.2, ?_⟩
                      rw [heC_r r]
                      exact SimpleGraph.Walk.start_mem_support q
                    exact ⟨hr_ne0, hur, p, hp, hr_in⟩
                  ⟨(r.1, u), hinv⟩
                | Sum.inl (Sum.inr ⟨⟨a, b⟩, ha0, hba, hex⟩) =>
                  let v := ((eC r).symm a).1
                  let u := ((eC r).symm b).1
                  have hvC : v ∈ C := ((eC r).symm a).2
                  have huC : u ∈ C := ((eC r).symm b).2
                  have hinv : IsTreeInversion hm_pos T v u := by
                    rcases hex with ⟨q, hq, hamem⟩
                    have hv_ne0 : v.1 ≠ 0 := fun h => hv0C ((show v = v0 from Fin.ext h) ▸ hvC)
                    have ha_ner : (eC r).symm a ≠ r := fun h => ha0 (by
                      have h2 : a = ⟨0, hk_pos⟩ := by rw [← Equiv.apply_symm_apply (eC r) a, h, heC_r r]
                      exact congrArg Fin.val h2)
                    have hb_ner : (eC r).symm b ≠ r := by
                      intro h
                      have hb0 : b = ⟨0, hk_pos⟩ := by rw [← Equiv.apply_symm_apply (eC r) b, h, heC_r r]
                      have hqnil : q = SimpleGraph.Walk.nil.copy rfl hb0.symm :=
                        congrArg Subtype.val ((hT1.isAcyclic.subsingleton_path _ _).elim ⟨q, hq⟩
                          ⟨SimpleGraph.Walk.nil.copy rfl hb0.symm, by simp⟩)
                      rw [hqnil] at hamem
                      simp at hamem
                      exact ha0 (congrArg Fin.val hamem)
                    have huv : u < v :=
                      (heC_lt r ((eC r).symm b) ((eC r).symm a) hb_ner ha_ner).mp (by simpa using hba)
                    obtain ⟨p, hp, _⟩ := hTtree.existsUnique_path v0 u
                    have hv_in : v ∈ p.support := by
                      obtain ⟨q', hq', hsupp⟩ := hpath_in_C u huC p hp
                      rw [hsupp]
                      right
                      refine ⟨hvC, ?_⟩
                      have hqeq : q' = q.copy rfl (by simp [u]) :=
                        congrArg Subtype.val ((hT1.isAcyclic.subsingleton_path _ _).elim ⟨q', hq'⟩
                          ⟨q.copy rfl (by simp [u]), by simpa using hq⟩)
                      rw [hqeq]
                      simpa [v] using hamem
                    exact ⟨hv_ne0, huv, p, hp, hv_in⟩
                  ⟨(v, u), hinv⟩
                | Sum.inr ⟨⟨a, b⟩, ha0, hba, hex⟩ =>
                  let v := (eR.symm a).1
                  let u := (eR.symm b).1
                  have hvnotC : v ∉ C := (eR.symm a).2
                  have hunotC : u ∉ C := (eR.symm b).2
                  have hinv : IsTreeInversion hm_pos T v u := by
                    rcases hex with ⟨q, hq, hamem⟩
                    have hv_ne0 : v.1 ≠ 0 := by
                      intro h
                      have hveq : eR.symm a = ⟨v0, hv0C⟩ := Subtype.ext (Fin.ext h)
                      have ha_eq : a = ⟨0, hmk_pos⟩ := by rw [← heR0, ← hveq, OrderIso.apply_symm_apply]
                      exact ha0 (congrArg Fin.val ha_eq)
                    have huv : u < v := (eR.symm.lt_iff_lt).mpr hba
                    obtain ⟨p, hp, _⟩ := hTtree.existsUnique_path v0 u
                    have hv_in : v ∈ p.support := by
                      obtain ⟨q', hq', hsupp⟩ := hpath_out_C u hunotC p hp
                      rw [hsupp]
                      refine ⟨hvnotC, ?_⟩
                      have hqeq : q' = q.copy rfl (by simp [u]) :=
                        congrArg Subtype.val ((hT2.isAcyclic.subsingleton_path _ _).elim ⟨q', hq'⟩
                          ⟨q.copy rfl (by simp [u]), by simpa using hq⟩)
                      rw [hqeq]
                      simpa [v] using hamem
                    exact ⟨hv_ne0, huv, p, hp, hv_in⟩
                  ⟨(v, u), hinv⟩
              left_inv := by
                rintro ⟨⟨v, u⟩, hv0, huv, hex⟩
                by_cases huC : u ∈ C
                · by_cases hvr : v = r.1
                  · simp [huC, hvr]
                  · simp [huC, hvr]
                · simp [huC]
              right_inv := by
                rintro ((⟨u, huC, hur⟩ | ⟨⟨a, b⟩, ha0, hba, hex⟩) | ⟨⟨a, b⟩, ha0, hba, hex⟩)
                · simp [huC]
                · have huC : ((eC r).symm b).1 ∈ C := ((eC r).symm b).2
                  have hvner : ((eC r).symm a).1 ≠ r.1 := by
                    intro h
                    have h1 : (eC r).symm a = r := Subtype.ext h
                    have h2 : a = ⟨0, hk_pos⟩ := by
                      rw [← Equiv.apply_symm_apply (eC r) a, h1, heC_r r]
                    exact ha0 (congrArg Fin.val h2)
                  simp [huC, hvner]
                · have hunotC : (eR.symm b).1 ∉ C := (eR.symm b).2
                  simp [hunotC] }
          unfold treeInvCount
          rw [Fintype.card_congr eInv, Fintype.card_sum, Fintype.card_sum]
          congr 2
          rw [Fintype.card_subtype]
          congr 1
          ext u
          simp
        -- Now evaluate the fiber sum using Φ and hinv_add!
        have halign : (∑ T ∈ (Finset.univ.filter fun T : SimpleGraph (Fin (m' + 1)) => T.IsTree).filter
            (fun T => comp1Avoid0 hm T = C), (X : Polynomial ℤ) ^ treeInvCount hm_pos T) =
            ∑ T : FibTree, (X : Polynomial ℤ) ^ treeInvCount hm_pos T.1 := by
          rw [Finset.filter_filter]
          exact Finset.sum_subtype _ (fun _ => by simp) _
        rw [halign]
        have hsum : (∑ T : FibTree, (X : Polynomial ℤ) ^ treeInvCount hm_pos T.1) =
            ∑ d : DecompTree,
              (X : Polynomial ℤ) ^ (C.filter fun u => u < d.1.1).card *
                (X ^ treeInvCount hk_pos d.2.1.1 * X ^ treeInvCount hmk_pos d.2.2.1) := by
          refine Fintype.sum_equiv Φ _ _ ?_
          intro T
          have h := hinv_add (Φ T)
          rw [Equiv.symm_apply_apply] at h
          rw [h, pow_add, pow_add, mul_assoc]
        rw [hsum]
        rw [sum_prod_mul3
          (fun r : {u : Fin (m' + 1) // u ∈ C} =>
            (X : Polynomial ℤ) ^ (C.filter fun u => u < r.1).card)
          (fun T1 : {T1 : SimpleGraph (Fin k) // T1.IsTree} =>
            (X : Polynomial ℤ) ^ treeInvCount hk_pos T1.1)
          (fun T2 : {T2 : SimpleGraph (Fin (m' + 1 - k)) // T2.IsTree} =>
            (X : Polynomial ℤ) ^ treeInvCount hmk_pos T2.1)]
        -- Identify the three factors: ∑_{j < k} X^j, treeInversionPoly k, treeInversionPoly (m' + 1 - k)!
        have hR_sum : (∑ r : {u : Fin (m' + 1) // u ∈ C},
            (X : Polynomial ℤ) ^ (C.filter fun u => u < r.1).card) =
            ∑ j ∈ Finset.range k, X ^ j := by
          let oC : {u : Fin (m' + 1) // u ∈ C} ≃o Fin k := (Finset.orderIsoOfFin C rfl).symm
          have hrank : ∀ r : {u : Fin (m' + 1) // u ∈ C},
              (C.filter fun u => u < r.1).card = (oC r).1 := by
            intro r
            have h1 : (C.filter fun u => u < r.1).card =
                (Finset.univ.filter fun i : Fin k => i < oC r).card := by
              refine Finset.card_bij (fun u hu => oC ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_ ?_ ?_
              · intro u hu
                rw [Finset.mem_filter] at hu ⊢
                exact ⟨Finset.mem_univ _, (oC.lt_iff_lt).mpr hu.2⟩
              · intro u1 hu1 u2 hu2 h
                exact congrArg Subtype.val (oC.injective h)
              · intro i hi
                rw [Finset.mem_filter] at hi
                refine ⟨(oC.symm i).1, Finset.mem_filter.mpr ⟨(oC.symm i).2, ?_⟩, by simp⟩
                exact (oC.lt_iff_lt).mp (by simpa using hi.2)
            rw [h1]
            have h2 : (Finset.univ.filter fun i : Fin k => i < oC r).card = (oC r).1 := by
              have hbij : (Finset.univ.filter fun i : Fin k => i < oC r).card =
                  (Finset.range (oC r).1).card := by
                refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
                · intro i hi; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hi).2
                · intro a _ b _ h; exact Fin.ext h
                · intro j hj
                  rw [Finset.mem_range] at hj
                  exact ⟨⟨j, lt_trans hj (oC r).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
              rw [hbij, Finset.card_range]
            exact h2
          simp_rw [hrank]
          rw [Fintype.sum_equiv oC.toEquiv (fun x => (X : Polynomial ℤ) ^ (oC x).1)
            (fun i : Fin k => (X : Polynomial ℤ) ^ i.1) (fun _ => rfl)]
          rw [Fin.sum_univ_eq_sum_range]
        have hJ1 : (∑ T1 : {T1 : SimpleGraph (Fin k) // T1.IsTree},
            (X : Polynomial ℤ) ^ treeInvCount hk_pos T1.1) = treeInversionPoly k :=
          sum_tree_eq_treeInversionPoly hk_pos
        have hJ2 : (∑ T2 : {T2 : SimpleGraph (Fin (m' + 1 - k)) // T2.IsTree},
            (X : Polynomial ℤ) ^ treeInvCount hmk_pos T2.1) = treeInversionPoly (m' + 1 - k) :=
          sum_tree_eq_treeInversionPoly hmk_pos
        rw [hR_sum, hJ1, hJ2, ← mul_assoc]
      rw [Finset.sum_congr rfl hfib]
      -- Group ValidC by k = C.card ∈ Icc 1 m'
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 m')]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m' := (Finset.mem_Icc.mp hk).2
        have hconst : ∀ C ∈ ValidC.filter (fun C => C.card = k),
            (∑ j ∈ Finset.range C.card, X ^ j) * treeInversionPoly C.card *
              treeInversionPoly (m' + 1 - C.card) =
            (∑ j ∈ Finset.range k, X ^ j) * treeInversionPoly k *
              treeInversionPoly (m' + 1 - k) := by
          intro C hC; rw [(Finset.mem_filter.mp hC).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [card_subsets_avoid0_mem1 hm hk1 (by omega)]
        simp [mul_assoc]
      · intro C hC
        rw [Finset.mem_Icc]
        have hv0C : v0 ∉ C := (Finset.mem_filter.mp hC).2.1
        have hv1C : v1 ∈ C := (Finset.mem_filter.mp hC).2.2
        refine ⟨Finset.card_pos.mpr ⟨v1, hv1C⟩, ?_⟩
        have hsub : C ⊆ Finset.univ.erase v0 := by
          intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv0C (h ▸ hx), Finset.mem_univ x⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin] at hle
        simpa using hle
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v0_notMem_comp1Avoid0 hm T, v1_mem_comp1Avoid0 hm T⟩

/-- **(L3b) Tree-inversion identity:** `c_m(X) = (X - 1)^(m-1) * J_m(X)` for all `m ≥ 1`. -/
theorem connGraphPoly_eq_treeInversionPoly {m : ℕ} (hm : 1 ≤ m) :
    connGraphPoly m = (Polynomial.X - 1) ^ (m - 1) * treeInversionPoly m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rw [connGraphPoly_one]
      have hJ1 : treeInversionPoly 1 = 1 := by
        classical
        change (∑ T : SimpleGraph (Fin 1) with T.IsTree, X ^ treeInvCount (Nat.succ_pos 0) T) = 1
        have hfilt : (Finset.univ.filter fun T : SimpleGraph (Fin 1) => T.IsTree) = {⊥} := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ => by ext u v; simp [Subsingleton.elim u v],
            fun h => h ▸ SimpleGraph.IsTree.of_subsingleton⟩
        rw [hfilt, Finset.sum_singleton]
        have hinv : treeInvCount (Nat.succ_pos 0) (⊥ : SimpleGraph (Fin 1)) = 0 := by
          unfold treeInvCount
          rw [Fintype.card_eq_zero_iff]
          exact ⟨fun ⟨⟨v, _⟩, h⟩ => h.1 (by omega)⟩
        simp [hinv]
      simp [hJ1]
    · have hm2 : 2 ≤ m := by omega
      rw [connGraphPoly_kreweras hm2, treeInversionPoly_kreweras hm2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
      have hlt1 : k < m := by omega
      have hlt2 : m - k < m := by omega
      have hmk1 : 1 ≤ m - k := by omega
      rw [ih k hlt1 hk1, ih (m - k) hlt2 hmk1]
      have hgeom : (X - 1 : Polynomial ℤ) * (∑ j ∈ Finset.range k, X ^ j) = X ^ k - 1 := by
        simpa [mul_comm] using geom_sum_mul (X : Polynomial ℤ) k
      have hexp : m - 1 = 1 + (k - 1) + (m - k - 1) := by omega
      calc (Nat.choose (m - 2) (k - 1) : Polynomial ℤ) * (X ^ k - 1) *
              ((X - 1) ^ (k - 1) * treeInversionPoly k) *
              ((X - 1) ^ (m - k - 1) * treeInversionPoly (m - k))
          = (X - 1) ^ (1 + (k - 1) + (m - k - 1)) *
              ((Nat.choose (m - 2) (k - 1) : Polynomial ℤ) *
                (∑ j ∈ Finset.range k, X ^ j) * treeInversionPoly k *
                treeInversionPoly (m - k)) := by
            rw [pow_add, pow_add, pow_one, ← hgeom]
            ring
        _ = (X - 1) ^ (m - 1) *
              ((Nat.choose (m - 2) (k - 1) : Polynomial ℤ) *
                (∑ j ∈ Finset.range k, X ^ j) * treeInversionPoly k *
                treeInversionPoly (m - k)) := by rw [← hexp]

end NilpotentMatricesPrescribedDiagonalCount

