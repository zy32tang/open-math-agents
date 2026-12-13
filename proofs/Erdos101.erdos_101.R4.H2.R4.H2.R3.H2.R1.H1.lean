import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1

-- Credit: @zy32tang
/- The determinant chart is based on @b-ionut-r's work in PR #78247.
   Here we combine the chart from my PR #281833 and the pencil argument
   from my PR #283535 with an explicit slope extraction. The proof works
   with arbitrary degree threshold d, without a density assumption or a
   preliminary thinning of the surviving marked points. -/

open EuclideanGeometry
open scoped Classical
namespace PencilChart
noncomputable section

private def area (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma line_test {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ area a b x = 0 := by
  have coord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap a b t i = t * (b i - a i) + a i := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold area
  constructor
  · rintro ⟨t, rfl⟩
    rw [coord, coord]
    ring
  intro h
  by_cases first : b 0 = a 0
  · have nz : b 1 - a 1 ≠ 0 := by
      intro e
      apply hab
      ext i
      fin_cases i
      · exact first.symm
      · exact (sub_eq_zero.mp e).symm
    have eq : x 0 = a 0 := by
      rw [first, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact sub_eq_zero.mp (h.resolve_left nz)
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    rw [coord]
    fin_cases i <;> simp [first, eq, div_mul_cancel₀ _ nz]
  · have nz := sub_ne_zero.mpr first
    refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    rw [coord]
    fin_cases i
    · simpa using congrArg (fun r => r + a 0) (div_mul_cancel₀ (x 0 - a 0) nz)
    · change (x 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = x 1
      field_simp
      linear_combination -h

private def chart (p a b x : ℝ²) : ℝ² :=
  WithLp.toLp 2 ![area a p x / area a b x, area b p x / area a b x]

private def pole (a b : ℝ²) (i : Fin 2) := if i = 0 then a else b

private lemma difference (p a b x y : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (i : Fin 2) :
    (chart p a b y i - chart p a b x i) * (area a b y * area a b x) =
      area a b p * area (pole a b i) x y := by
  have coord (z : ℝ²) : chart p a b z i = area (pole a b i) p z / area a b z := by
    fin_cases i <;> rfl
  rw [coord, coord, div_sub_div _ _ hy hx, div_mul_cancel₀ _ (mul_ne_zero hy hx)]
  fin_cases i <;> simp [area, pole] <;> ring

private lemma transform (p a b x y z : ℝ²) (hx : area a b x ≠ 0)
    (hy : area a b y ≠ 0) (hz : area a b z ≠ 0) :
    area (chart p a b x) (chart p a b y) (chart p a b z) *
      ((area a b y * area a b x) * (area a b z * area a b x)) =
      area a b p ^ 2 * area a b x * area x y z := by
  let f := chart p a b
  let D := area a b
  have plucker : area a x y * area b x z - area b x y * area a x z =
      D x * area x y z := by unfold D area; ring
  calc
    _ = ((f y 0 - f x 0) * (D y * D x)) * ((f z 1 - f x 1) * (D z * D x)) -
        ((f y 1 - f x 1) * (D y * D x)) * ((f z 0 - f x 0) * (D z * D x)) := by
      change ((f y 0 - f x 0) * (f z 1 - f x 1) - (f y 1 - f x 1) * (f z 0 - f x 0)) *
        ((D y * D x) * (D z * D x)) = _
      ring
    _ = D p ^ 2 * (area a x y * area b x z - area b x y * area a x z) := by
      unfold f D
      rw [difference p a b x y hx hy, difference p a b x z hx hz,
        difference p a b x y hx hy, difference p a b x z hx hz]
      simp only [pole, if_true, one_ne_zero, if_false]
      ring
    _ = _ := by rw [plucker, ← mul_assoc]

end
end PencilChart

private theorem cap19 (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,a,b])).card ≤ 4 := by
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ℝ a b
  by_contra! h
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  exact cap A (fun _ hx => (Finset.mem_filter.mp (hA hx)).1) A.finite_toSet
    (by rw [Set.ncard_coe_finset, ha]) (col.subset fun _ hx => (Finset.mem_filter.mp (hA hx)).2)

private theorem pencil19 (S : Finset ℝ²) (a b r : ℝ²) (f : ℝ² → ℝ²) (i : Fin 2)
    (hr : r ∈ S) (hrL : r ∈ line[ℝ,a,b]) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    let D := S.filter (fun x => x ∈ line[ℝ,a,b])
    let U := S \ D
    let T := U.image f
    Set.InjOn f (U : Set ℝ²) →
    (∀ x ∈ U, ∀ y ∈ U, f y i = f x i ↔ y ∈ line[ℝ,r,x]) →
    (∀ u : ℝ, (T.filter (fun x => x i = u)).card ≤ 3) ∧
    ∀ z ∈ U, line[ℝ,r,z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (T.filter (fun x => x i = f z i)).card = 3 := by
  intro D U T inj coord
  let points (x : ℝ²) := S.filter (fun y => y ∈ line[ℝ,r,x])
  let fiber (t : ℝ) := T.filter (fun y => y i = t)
  have off (x : ℝ²) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hxS, hxD⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hxD (Finset.mem_filter.mpr ⟨hxS, h⟩)
  have count (x : ℝ²) (hx : x ∈ U) :
      (fiber (f x i)).card + 1 = (points x).card := by
    have retained : (points x).erase r ⊆ U := by
      intro y hy
      obtain ⟨hne, hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy'
      refine Finset.mem_sdiff.mpr ⟨hyS, fun hyD => ?_⟩
      have hyL := (Finset.mem_filter.mp hyD).2
      have e : line[ℝ,r,x] = line[ℝ,a,b] :=
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hyM (left_mem_affineSpan_pair ..) hne).symm.trans
          (affineSpan_pair_eq_of_mem_of_mem_of_ne hyL hrL hne)
      exact off x hx (e ▸ right_mem_affineSpan_pair ℝ r x)
    have eq : fiber (f x i) = ((points x).erase r).image f := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyT, he⟩ := Finset.mem_filter.mp hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyT
        exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
          ⟨fun h => off z hz (h.symm ▸ hrL), Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hz).1, (coord x hx z hz).mp he⟩⟩, rfl⟩
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hu := retained hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hu,
          (coord x hx z hu).mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2⟩
    have pole : r ∈ points x := Finset.mem_filter.mpr ⟨hr, left_mem_affineSpan_pair ..⟩
    rw [eq, Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr retained))]
    exact Finset.card_erase_add_one pole
  constructor
  · intro t
    change (fiber t).card ≤ 3
    by_cases empty : fiber t = ∅
    · simp [empty]
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨hyT, hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyT
    rw [← hyt]
    have hcount := count x hx
    have hcap : (points x).card ≤ 4 := cap19 S cap r x
    omega
  · intro x hx rich
    have eq : (↑(points x) : Set ℝ²) = (line[ℝ,r,x] : Set ℝ²) ∩ S := by
      ext y
      simp [points, and_comm]
    have four : (points x).card = 4 := by
      rw [← Set.ncard_coe_finset, eq]
      exact rich.2
    change (fiber (f x i)).card = 3
    have := count x hx
    omega

private theorem preserve19 (U : Finset ℝ²) (f : ℝ² → ℝ²) (cap : NonCollinearFor 5 (U : Set ℝ²))
    (inj : Set.InjOn f (U : Set ℝ²))
    (inc : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ U, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b]) :
    NonCollinearFor 5 (↑(U.image f) : Set ℝ²) ∧
      ∀ x ∈ U, ∀ y ∈ U, line[ℝ,x,y] ∈ linesWithPointsFor 4 (U : Set ℝ²) →
        line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²) := by
  constructor
  · intro Y hY _ five col
    let X := (U : Set ℝ²) ∩ f ⁻¹' Y
    have xu : X ⊆ (U : Set ℝ²) := Set.inter_subset_left
    have image : f '' X = Y := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hY hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have size : X.ncard = 5 := by rw [← (inj.mono xu).ncard_image, image, five]
    have fin := U.finite_toSet.subset xu
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard fin).mp (by omega)
    have pair : f a ≠ f b := fun h => hab (inj ha.1 hb.1 h)
    have onLine : X ⊆ (line[ℝ,a,b] : Set ℝ²) := by
      intro x hx
      exact (inc a ha.1 b hb.1 x hx.1).mp
        (col.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hx.2 pair)
    have straight : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ a b
    exact cap X xu fin size (straight.subset onLine)
  · intro x hx y hy rich
    have same := inc x hx y hy
    constructor
    · obtain ⟨a, ha, b, hb, hab, eq⟩ := rich.1
      refine ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun h => hab (inj ha hb h), ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        ((same a ha).mpr (eq ▸ left_mem_affineSpan_pair ℝ a b))
        ((same b hb).mpr (eq ▸ right_mem_affineSpan_pair ℝ a b))
        (fun h => hab (inj ha hb h))
    · have trace : (line[ℝ,f x,f y] : Set ℝ²) ∩ ↑(U.image f) =
          f '' ((line[ℝ,x,y] : Set ℝ²) ∩ ↑U) := by
        ext z
        constructor
        · rintro ⟨hz, hzU⟩
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzU
          exact ⟨w, ⟨(same w hw).mp hz, hw⟩, rfl⟩
        · rintro ⟨w, ⟨hl, hw⟩, rfl⟩
          exact ⟨(same w hw).mpr hl, Finset.mem_image_of_mem f hw⟩
      rw [trace, (inj.mono Set.inter_subset_right).ncard_image]
      exact rich.2

open Finset

private theorem map_pencil (S T : Finset ℝ²) (f : ℝ² → ℝ²)
    (sub : T ⊆ S) (loss : S.card ≤ T.card + 4)
    (inc : ∀ a ∈ T, ∀ b ∈ T, ∀ x ∈ T, f x ∈ line[ℝ,f a,f b] ↔ x ∈ line[ℝ,a,b])
    (pres : ∀ x ∈ T, ∀ y ∈ T, line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      line[ℝ,f x,f y] ∈ linesWithPointsFor 4 (↑(T.image f) : Set ℝ²))
    (p : ℝ²) (hp : p ∈ T) (A : Finset (AffineSubspace ℝ ℝ²))
    (rich : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ D : Finset (AffineSubspace ℝ ℝ²), A.card ≤ D.card + 4 ∧
      ∀ L ∈ D, f p ∈ L ∧ L ∈ linesWithPointsFor 4 (↑(T.image f) : Set ℝ²) := by
  let E := (S \ T).image fun x => line[ℝ,p,x]
  let B := A \ E
  have small : E.card ≤ 4 := card_image_le.trans (by rw [card_sdiff_of_subset sub]; omega)
  have bound : A.card ≤ B.card + 4 := by
    calc
      _ ≤ (B ∪ E).card := card_le_card (by
        intro L hl
        by_cases he : L ∈ E
        · exact mem_union_right _ he
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hl, he⟩))
      _ ≤ B.card + E.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left small _
  have good (L) (hl : L ∈ B) :
      ∃ x ∈ T, p ≠ x ∧ L = line[ℝ,p,x] ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    obtain ⟨ha, he⟩ := mem_sdiff.mp hl
    obtain ⟨pl, ⟨a, haS, b, hbS, ab, eq⟩, c⟩ := rich L ha
    subst L
    have keep (x) (hx : x ∈ S) (onL : x ∈ line[ℝ,a,b]) : x ∈ T := by
      by_contra h
      have px : p ≠ x := fun e => h (e ▸ hp)
      exact he (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx,h⟩,
        affineSpan_pair_eq_of_mem_of_mem_of_ne pl onL px⟩)
    have atT := keep a haS (left_mem_affineSpan_pair ..)
    have btT := keep b hbS (right_mem_affineSpan_pair ..)
    have tr : (line[ℝ,a,b] : Set ℝ²) ∩ ↑T = (line[ℝ,a,b] : Set ℝ²) ∩ ↑S :=
      Set.Subset.antisymm (fun _ h => ⟨h.1,sub h.2⟩) (fun x h => ⟨h.1,keep x h.2 h.1⟩)
    have full : line[ℝ,a,b] ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
      ⟨⟨a, atT, b, btT, ab, rfl⟩, by rw [tr]; exact c⟩
    by_cases pa : p = a
    · subst p
      exact ⟨b, btT, ab, rfl, full⟩
    · exact ⟨a, atT, pa, (affineSpan_pair_eq_of_mem_of_mem_of_ne pl
        (left_mem_affineSpan_pair ..) pa).symm, full⟩
  choose! q hq hne eq full using good
  let g (L : AffineSubspace ℝ ℝ²) := line[ℝ,f p,f (q L)]
  have inj : Set.InjOn g ↑B := by
    intro L hl M hm he
    have onM : f (q L) ∈ g M := he ▸ (show f (q L) ∈ g L from right_mem_affineSpan_pair ..)
    have u := (inc p hp (q M) (hq M hm) (q L) (hq L hl)).mp onM
    exact (eq L hl).trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) u (hne L hl)).trans (eq M hm).symm)
  refine ⟨B.image g, by rw [card_image_of_injOn inj]; exact bound, ?_⟩
  intro N hN
  obtain ⟨L, hl, rfl⟩ := mem_image.mp hN
  exact ⟨left_mem_affineSpan_pair .., pres p hp (q L) (hq L hl) ((eq L hl) ▸ full L hl)⟩

private theorem many_away (V W D : Finset ℝ²) (r : ℝ²)
    (cap : NonCollinearFor 5 (V : Set ℝ²)) (sub : W ⊆ V)
    (small : D.card ≤ 4) (ne : D.Nonempty) (off : r ∉ D) :
    ∃ Y ⊆ W, W.card ≤ Y.card + 20 ∧ ∀ y ∈ Y, y ∈ V \ D ∧ r ≠ y ∧
      (∀ d ∈ D, y ∉ line[ℝ,r,d]) ∧ (∀ z ∈ D, z ∉ line[ℝ,r,y]) := by
  let bad (d : ℝ²) := V.filter (fun y => y ∈ line[ℝ,r,d])
  have hbad : (D.biUnion bad).card ≤ 16 := by
    calc
      _ ≤ ∑ d ∈ D, (bad d).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D, 4 := sum_le_sum fun d _ => cap19 V cap r d
      _ = D.card * 4 := by simp
      _ ≤ 16 := by omega
  refine ⟨W \ D.biUnion bad, sdiff_subset, ?_, ?_⟩
  · exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (by omega) _)
  intro y hy
  obtain ⟨hyW, hyB⟩ := mem_sdiff.mp hy
  have hyV := sub hyW
  have away (d : ℝ²) (hd : d ∈ D) : y ∉ line[ℝ,r,d] := fun h =>
    hyB (mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hyV, h⟩⟩)
  refine ⟨mem_sdiff.mpr ⟨hyV, fun h => away y h (right_mem_affineSpan_pair ..)⟩,
    ?_, away, ?_⟩
  · obtain ⟨d, hd⟩ := ne
    rintro rfl
    exact away d hd (left_mem_affineSpan_pair ..)
  · intro z hz h
    have hrz : r ≠ z := fun e => off (e.symm ▸ hz)
    have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) h hrz
    apply away z hz
    rw [eq]
    exact right_mem_affineSpan_pair ..

open PencilChart

private theorem pencil_slopes (T : Finset ℝ²) (w : ℝ²)
    (D : Finset (AffineSubspace ℝ ℝ²))
    (hd : ∀ L ∈ D, w ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∃ M : Finset ℝ, D.card ≤ M.card + 1 ∧
      ∀ m ∈ M, 4 ≤ (T.filter (fun q => q 1 - w 1 = m * (q 0 - w 0))).card := by
  have pair (L) (hL : L ∈ D) : ∃ x : ℝ², w ≠ x ∧ L = line[ℝ,w,x] := by
    obtain ⟨hw, ⟨a, _, b, _, hab, rfl⟩, _⟩ := hd L hL
    by_cases e : w = a
    · subst w
      exact ⟨b, hab, rfl⟩
    · exact ⟨a, e, (affineSpan_pair_eq_of_mem_of_mem_of_ne hw
        (left_mem_affineSpan_pair ..) e).symm⟩
  choose! x ne line_eq using pair
  let V := D.filter (fun L => x L 0 = w 0)
  have vertical : V.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro L hL N hN
    obtain ⟨hl, el⟩ := mem_filter.mp hL
    obtain ⟨hn, en⟩ := mem_filter.mp hN
    have hit : x L ∈ line[ℝ,w,x N] := by
      rw [line_test (ne N hn)]
      simp [area, el, en]
    exact (line_eq L hl).trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ..) hit (ne L hl)).trans (line_eq N hn).symm)
  let A := D \ V
  let slope (L : AffineSubspace ℝ ℝ²) := (x L 1 - w 1) / (x L 0 - w 0)
  have test (L) (hL : L ∈ A) (q : ℝ²) :
      q ∈ L ↔ q 1 - w 1 = slope L * (q 0 - w 0) := by
    obtain ⟨hl, nv⟩ := mem_sdiff.mp hL
    have nz : x L 0 - w 0 ≠ 0 :=
      sub_ne_zero.mpr fun e => nv (mem_filter.mpr ⟨hl, e⟩)
    conv_lhs => rw [line_eq L hl, line_test (ne L hl)]
    unfold area slope
    rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff nz, mul_comm (q 1 - w 1)]
  have inj : Set.InjOn slope ↑A := by
    intro L hL N hN e
    ext q
    rw [test L hL, test N hN, e]
  refine ⟨A.image slope, ?_, ?_⟩
  · have sub : V ⊆ D := filter_subset _ _
    rw [card_image_of_injOn inj]
    unfold A
    rw [card_sdiff_of_subset sub]
    omega
  · intro m hm
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hm
    have tr : (↑(T.filter (fun q => q 1 - w 1 = slope L * (q 0 - w 0))) : Set ℝ²) =
        (L : Set ℝ²) ∩ ↑T := by
      ext q
      simp [test L hL, and_comm]
    rw [← Set.ncard_coe_finset, tr]
    exact ((hd L (mem_sdiff.mp hL).1).2.2).ge

private theorem radial_chart (V D : Finset ℝ²) (r y : ℝ²) (f : ℝ² → ℝ²)
    (hr : r ∈ V \ D) (hy : y ∈ V \ D) (ne : r ≠ y)
    (off : ∀ z ∈ D, z ∉ line[ℝ,r,y])
    (rich : line[ℝ,r,y] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (inj : Set.InjOn f (↑(V \ D) : Set ℝ²)) (origin : f r = 0)
    (pres : line[ℝ,r,y] ∈ linesWithPointsFor 4 (↑(V \ D) : Set ℝ²) →
      line[ℝ,f r,f y] ∈ linesWithPointsFor 4 (↑((V \ D).image f) : Set ℝ²)) :
    (((V \ D).image f).filter (fun q => q 1 * f y 0 = q 0 * f y 1)).card = 4 := by
  have retained : line[ℝ,r,y] ∈ linesWithPointsFor 4 (↑(V \ D) : Set ℝ²) := by
    refine ⟨⟨r, hr, y, hy, ne, rfl⟩, ?_⟩
    have trace : (line[ℝ,r,y] : Set ℝ²) ∩ ↑(V \ D) = (line[ℝ,r,y] : Set ℝ²) ∩ ↑V := by
      ext z
      constructor
      · exact fun h => ⟨h.1, (mem_sdiff.mp h.2).1⟩
      · exact fun h => ⟨h.1, mem_sdiff.mpr ⟨h.2, fun hd => off z hd h.1⟩⟩
    rw [trace]
    exact rich.2
  have pair : f r ≠ f y := fun h => ne (inj hr hy h)
  have ray (q : ℝ²) : q ∈ line[ℝ,f r,f y] ↔ q 1 * f y 0 = q 0 * f y 1 := by
    rw [line_test pair, origin]
    simp only [area, PiLp.zero_apply, sub_zero, sub_eq_zero]
    rw [mul_comm (f y 0), mul_comm (f y 1)]
  let T := (V \ D).image f
  have trace : (↑(T.filter (fun q => q 1 * f y 0 = q 0 * f y 1)) : Set ℝ²) =
      (line[ℝ,f r,f y] : Set ℝ²) ∩ ↑T := by
    ext q
    change q ∈ T.filter _ ↔ q ∈ line[ℝ,f r,f y] ∧ q ∈ T
    rw [mem_filter, ray, and_comm]
  rw [← Set.ncard_coe_finset, trace]
  exact (pres retained).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1.H1 := by
  intro S W a b p A d cap sub ha hb hpS triple rich marked
  let D := S.filter fun x => x ∈ line[ℝ,a,b]
  let U := S \ D
  have hpa : p ≠ a := by
    rintro rfl
    exact triple (by simpa [Set.insert_comm] using collinear_pair ℝ b p)
  have off : b ∉ line[ℝ,p,a] := by
    intro h
    apply triple
    have col : Collinear ℝ (line[ℝ,p,a] : Set ℝ²) := by
      rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ p a
    apply col.subset
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨right_mem_affineSpan_pair .., h, left_mem_affineSpan_pair ..⟩

  have hab : a ≠ b := by
    rintro rfl
    exact off (right_mem_affineSpan_pair ..)
  have hp : area a b p ≠ 0 := by
    have e : area a b p = area p a b := by unfold area; ring
    rw [e]
    exact fun h => off ((line_test hpa).mpr h)
  have away (x) (hx : x ∈ U) : x ∉ line[ℝ,a,b] := by
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hn (Finset.mem_filter.mpr ⟨hs, h⟩)
  have nz (x) (hx : x ∈ U) : area a b x ≠ 0 :=
    fun h => away x hx ((line_test hab).mpr h)
  let f := chart p a b
  have coord (i : Fin 2) (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      f y i = f x i ↔ y ∈ line[ℝ,pole a b i,x] := by
    have hr : pole a b i ∈ line[ℝ,a,b] := by
      unfold pole
      split
      · exact left_mem_affineSpan_pair ..
      · exact right_mem_affineSpan_pair ..
    have hne : pole a b i ≠ x := fun h => away x hx (h ▸ hr)
    rw [line_test hne, ← sub_eq_zero]
    have eq := difference p a b x y (nz x hx) (nz y hy) i
    exact (mul_eq_zero_iff_right (mul_ne_zero (nz y hy) (nz x hx))).symm.trans
      ((congrArg (· = 0) eq).to_iff.trans (mul_eq_zero_iff_left hp))
  have inj : Set.InjOn f (U : Set ℝ²) := by
    intro x hx y hy eq
    by_contra hne
    have left : y ∈ line[ℝ,a,x] := (coord 0 x hx y hy).mp (by rw [eq])
    have right : y ∈ line[ℝ,b,x] := (coord 1 x hx y hy).mp (by rw [eq])
    have same : line[ℝ,a,x] = line[ℝ,b,x] :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) left hne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) right hne)
    have hb' : b ∈ line[ℝ,a,x] := same.symm ▸ left_mem_affineSpan_pair ℝ b x
    apply away x hx
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a x) hb' hab]
    exact right_mem_affineSpan_pair ..
  have inc (x) (hx : x ∈ U) (y) (hy : y ∈ U) (z) (hz : z ∈ U) :
      f z ∈ line[ℝ,f x,f y] ↔ z ∈ line[ℝ,x,y] := by
    by_cases h : x = y
    · subst y
      simp only [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton]
      exact inj.eq_iff hz hx
    rw [line_test (show f x ≠ f y from fun e => h (inj hx hy e)), line_test h]
    have eq := transform p a b x y z (nz x hx) (nz y hy) (nz z hz)
    have nonzero := mul_ne_zero (mul_ne_zero (nz y hy) (nz x hx))
      (mul_ne_zero (nz z hz) (nz x hx))
    exact (mul_eq_zero_iff_right nonzero).symm.trans ((congrArg (· = 0) eq).to_iff.trans
      (mul_eq_zero_iff_left (mul_ne_zero (pow_ne_zero 2 hp) (nz x hx))))
  have small : NonCollinearFor 5 (U : Set ℝ²) :=
    fun Y hY => cap Y (fun _ h => (Finset.mem_sdiff.mp (hY h)).1)
  obtain ⟨bound, joins⟩ := preserve19 U f small inj inc
  have first := pencil19 S a b a f 0 ha (left_mem_affineSpan_pair ..) cap inj (coord 0)
  have second := pencil19 S a b b f 1 hb (right_mem_affineSpan_pair ..) cap inj (coord 1)

  have hD : D.card ≤ 4 := cap19 S cap a b
  have aD : a ∈ D := mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩
  have bD : b ∈ D := mem_filter.mpr ⟨hb,right_mem_affineSpan_pair ..⟩
  have pD : p ∉ D := fun h => hp ((line_test hab).mp (mem_filter.mp h).2)
  have pu : p ∈ U := mem_sdiff.mpr ⟨hpS,pD⟩
  have ori : f p = 0 := by
    ext i
    fin_cases i <;> simp [f, chart, area, mul_comm]
  have loss : S.card ≤ U.card + 4 := by
    have subD : D ⊆ S := filter_subset _ _
    unfold U
    rw [card_sdiff_of_subset subD]
    omega
  obtain ⟨Y,hY,countY,good⟩ := many_away S W D p cap sub hD ⟨a,aD⟩ pD
  have yu : Y ⊆ U := fun y hy => (good y hy).1
  let T := U.image f
  refine ⟨T,Y.image f,?_,card_image_le.trans (card_le_card sdiff_subset),?_,
    image_subset_image yu,?_,bound,?_⟩
  · unfold T
    rwa [card_image_of_injOn inj]
  · rw [card_image_of_injOn (inj.mono (show (↑Y : Set ℝ²) ⊆ ↑U from yu))]
    exact countY
  · exact mem_image.mpr ⟨p,pu,ori⟩
  intro w hw
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  obtain ⟨hyu,py,noRay,noPoint⟩ := good y hy
  obtain ⟨lines,dense⟩ := marked y (hY hy)
  have hline (q : ℝ²) (hq : q ∈ ({a,b,p} : Finset ℝ²)) (ne : q ≠ y) :
      line[ℝ,q,y] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    obtain ⟨L,hL,hqL,hyL⟩ := lines q hq
    have M := rich L hL
    obtain ⟨x,_,z,_,_,eq⟩ := M.1
    subst L
    rwa [affineSpan_pair_eq_of_mem_of_mem_of_ne hqL hyL ne]
  have n0 : f y 0 ≠ 0 := by
    intro h
    have v := (coord 0 p pu y hyu).mp (by rw [h,ori]; rfl)
    exact noRay a aD (by rw [Set.pair_comm]; exact v)
  have n1 : f y 1 ≠ 0 := by
    intro h
    have v := (coord 1 p pu y hyu).mp (by rw [h,ori]; rfl)
    exact noRay b bD (by rw [Set.pair_comm]; exact v)
  have ay : a ≠ y := fun h => (mem_sdiff.mp hyu).2 (h ▸ aD)
  have by' : b ≠ y := fun h => (mem_sdiff.mp hyu).2 (h ▸ bD)
  refine ⟨n0,n1,first.2 y hyu (hline a (by simp) ay),
    second.2 y hyu (hline b (by simp) by'),
    radial_chart S D p y f pu hyu py noPoint (hline p (by simp) py) inj ori (joins p pu y hyu),?_⟩
  obtain ⟨F,fc,fr⟩ := map_pencil S U f sdiff_subset loss inc joins y hyu
    (A.filter fun L => y ∈ L) (fun L hl => ⟨(mem_filter.mp hl).2,rich L (mem_filter.mp hl).1⟩)
  obtain ⟨M,mc,ms⟩ := pencil_slopes T (f y) F fr
  refine ⟨M,dense.trans ?_,ms⟩
  exact_mod_cast (show (A.filter fun L => y ∈ L).card ≤ M.card + 5 by omega)
