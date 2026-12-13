import OMAReductions.R_arxiv_2110_12584_R1

-- Credit: @zy32tang
/- Count cut edges with multiplicity. Each odd component costs at least three,
while each deleted edge can supply at most two incidences. -/

open SimpleGraph OMA.S_arxiv_2110_12584 Finset
open scoped Classical

namespace CubicCuts

variable {V E : Type} [Fintype V] [Fintype E]

noncomputable def cut (d : Endpoints V E) (X : Set V) : Finset E :=
  univ.filter (fun e => ¬ ((d e).1 ∈ X ↔ (d e).2 ∈ X))

lemma degree_sum (d : Endpoints V E) (loop : ∀ e, (d e).1 ≠ (d e).2)
    (cubic : ∀ v, degreeIn d Set.univ v = 3) (X : Set V) :
    3 * X.ncard = (cut d X).card +
      2 * (univ.filter (fun e => (d e).1 ∈ X ∧ (d e).2 ∈ X)).card := by
  have deg (v : V) :
      (∑ e : E, if (d e).1 = v ∨ (d e).2 = v then 1 else 0) = 3 := by
    have eq : {e ∈ (Set.univ : Set E) | (d e).1 = v ∨ (d e).2 = v} =
        ↑(univ.filter (fun e : E => (d e).1 = v ∨ (d e).2 = v)) := by
      ext e
      simp
    have h := cubic v
    rwa [degreeIn, eq, Set.ncard_coe_finset, Finset.card_filter] at h
  calc
    _ = ∑ v ∈ X.toFinset, ∑ e : E, if (d e).1 = v ∨ (d e).2 = v then 1 else 0 := by
      simp only [deg, sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
      exact Nat.mul_comm _ _
    _ = _ := by
      rw [sum_comm, cut, Finset.card_filter, Finset.card_filter, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      have split (v : V) :
          (if (d e).1 = v ∨ (d e).2 = v then 1 else 0) =
            (if (d e).1 = v then 1 else 0) + (if (d e).2 = v then 1 else 0) := by
        by_cases h : (d e).1 = v
        · subst v
          simp [(loop e).symm]
        · simp [h]
      simp_rw [split]
      rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
      by_cases h : (d e).1 ∈ X <;> by_cases k : (d e).2 ∈ X <;> simp [h, k]

lemma cut_lower (d : Endpoints V E) (loops : ∀ e, (d e).1 ≠ (d e).2)
    (cubic : ∀ v, degreeIn d Set.univ v = 3)
    (conn : ∀ e : E, (underlying d {f | f ≠ e}).Connected)
    (X : Set V) (odd : Odd X.ncard) : 3 ≤ (cut d X).card := by
  by_contra! small
  have lone : (cut d X).card = 1 := by
    have := degree_sum d loops cubic X
    obtain ⟨k, hk⟩ := odd
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp lone
  have keep (f : E) (hf : f ≠ e) : (d f).1 ∈ X ↔ (d f).2 ∈ X := by
    by_contra h
    have mem : f ∈ cut d X := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [he, mem_singleton] at mem
    exact hf mem
  have step {u v : V} (a : (underlying d {f | f ≠ e}).Adj u v) : u ∈ X ↔ v ∈ X := by
    obtain ⟨_, f, hf, h⟩ := a
    have hmem := keep f hf
    rcases h with h | h
    · rw [h] at hmem
      exact hmem
    · rw [h] at hmem
      exact hmem.symm
  have along {u v : V} (p : (underlying d {f | f ≠ e}).Walk u v) : u ∈ X ↔ v ∈ X := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step h).trans ih
  obtain ⟨p⟩ := (conn e) (d e).1 (d e).2
  have mem : e ∈ cut d X := he.symm ▸ mem_singleton_self e
  exact (mem_filter.mp mem).2 (along p)

lemma cut_upper {I : Type} [Fintype I] (d : Endpoints V E)
    (cubic : ∀ v, degreeIn d Set.univ v = 3) (B : Set E) (U : Set V) (X : I → Set V)
    (dis : Pairwise (fun i j => Disjoint (X i) (X j)))
    (avoid : ∀ i, Disjoint (X i) U)
    (stable : ∀ i e, e ∉ B → (d e).1 ∉ U → (d e).2 ∉ U →
      ((d e).1 ∈ X i ↔ (d e).2 ∈ X i)) :
    (∑ i, (cut d (X i)).card) ≤ 3 * U.ncard + 2 * B.ncard := by
  let cross (i : I) (e : E) := ¬ ((d e).1 ∈ X i ↔ (d e).2 ∈ X i)
  let hit (e : E) (v : V) := (d e).1 = v ∨ (d e).2 = v
  let C (e : E) := univ.bipartiteBelow cross e
  let D (e : E) := U.toFinset.bipartiteAbove hit e
  let A (v : V) := univ.filter (fun i => v ∈ X i)
  have one (v : V) : (A v).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    by_contra h
    exact Set.disjoint_left.mp (dis h) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have zero (v : V) (hv : v ∈ U) : (A v).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    exact Set.disjoint_left.mp (avoid i) (mem_filter.mp hi).2 hv
  have bound (e : E) : (C e).card ≤ (D e).card + (if e ∈ B then 2 else 0) := by
    have sub : C e ⊆ A (d e).1 ∪ A (d e).2 := by
      intro i hi
      have hx := ((mem_bipartiteBelow cross).mp hi).2
      simp only [A, mem_union, mem_filter, mem_univ, true_and]
      unfold cross at hx
      tauto
    have hle := (card_le_card sub).trans (card_union_le _ _)
    have h₁ := one (d e).1
    have h₂ := one (d e).2
    by_cases he : e ∈ B
    · rw [if_pos he]
      omega
    rw [if_neg he, add_zero]
    have pos (v : V) (hv : v ∈ U) (h : hit e v) : 0 < (D e).card :=
      card_pos.mpr ⟨v, (mem_bipartiteAbove hit).mpr ⟨Set.mem_toFinset.mpr hv, h⟩⟩
    by_cases ha : (d e).1 ∈ U
    · have := pos _ ha (Or.inl rfl)
      rw [zero _ ha] at hle
      omega
    by_cases hb : (d e).2 ∈ U
    · have := pos _ hb (Or.inr rfl)
      rw [zero _ hb] at hle
      omega
    have hempty : C e = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      ((mem_bipartiteBelow cross).mp hi).2 (stable i e he ha hb)
    simp [hempty]
  have deg (v : V) : (univ.bipartiteBelow hit v).card = 3 := by
    simpa [degreeIn, Set.ncard_eq_toFinset_card', bipartiteBelow, hit] using cubic v
  have total : (∑ e, (D e).card) = 3 * U.ncard := by
    unfold D
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simp [deg, Set.ncard_eq_toFinset_card', Nat.mul_comm]
  have del : (∑ e, if e ∈ B then 2 else 0 : ℕ) = 2 * B.ncard := by
    have hB : univ.filter (fun e => e ∈ B) = B.toFinset := by ext; simp
    rw [← sum_filter, hB, sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  calc
    _ = ∑ e, (C e).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow cross
    _ ≤ ∑ e, ((D e).card + (if e ∈ B then 2 else 0)) := sum_le_sum fun e _ => bound e
    _ = _ := by rw [sum_add_distrib, total, del]

end CubicCuts

open CubicCuts

theorem OMA.solution : OMA.R_arxiv_2110_12584_R1.H1 := by
  intro V E _ _ d loops cubic _ conn B hB U
  classical
  let G := underlying d Bᶜ
  let W := (⊤ : G.Subgraph).deleteVerts U
  let H := W.coe
  let I := H.oddComponents
  let X (i : I) : Set V := Subtype.val '' i.val.supp
  have avoid (i : I) : Disjoint (X i) U := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.property.2
  have dis : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := Subtype.ext e
    subst y
    exact ne (Subtype.ext (((i.val.mem_supp_iff x).mp hx).symm.trans
      ((j.val.mem_supp_iff x).mp hy)))
  have stable (i : I) (e : E) (he : e ∉ B) (hx : (d e).1 ∉ U) (hy : (d e).2 ∉ U) :
      (d e).1 ∈ X i ↔ (d e).2 ∈ X i := by
    let x : W.verts := ⟨(d e).1, Set.mem_univ _, hx⟩
    let y : W.verts := ⟨(d e).2, Set.mem_univ _, hy⟩
    have adj : H.Adj x y := by
      apply Subgraph.Adj.coe
      apply Subgraph.deleteVerts_adj.mpr
      exact ⟨Set.mem_univ _, hx, Set.mem_univ _, hy, loops e, e, he, Or.inl rfl⟩
    change x.val ∈ Subtype.val '' i.val.supp ↔ y.val ∈ Subtype.val '' i.val.supp
    simpa only [Set.mem_image, Subtype.val_inj, exists_eq_right] using
      i.val.mem_supp_congr_adj adj
  have odd (i : I) : Odd (X i).ncard := by
    unfold X
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact i.property
  let _ : Fintype I := Fintype.ofFinite _
  have count : 3 * I.ncard ≤ 3 * U.ncard + 2 * B.ncard := calc
    _ = ∑ _i : I, (3 : ℕ) := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, sum_const, card_univ,
        smul_eq_mul, mul_comm]
    _ ≤ ∑ i : I, (cut d (X i)).card :=
      sum_le_sum fun i _ => cut_lower d loops cubic conn (X i) (odd i)
    _ ≤ _ := cut_upper d cubic B U X dis avoid stable
  have total := degree_sum d loops cubic Set.univ
  have empty : cut d Set.univ = ∅ := by simp [cut]
  rw [empty, card_empty, zero_add, Set.ncard_univ] at total
  have parity : Odd I.ncard ↔ Odd (Nat.card W.verts) := H.odd_ncard_oddComponents
  have split : Nat.card W.verts + U.ncard = Nat.card V := by
    rw [Nat.card_coe_set_eq, show W.verts = Uᶜ by ext; simp [W]]
    exact Set.ncard_compl_add_ncard U
  simp only [Nat.odd_iff] at parity
  change ¬ U.ncard < I.ncard
  omega
