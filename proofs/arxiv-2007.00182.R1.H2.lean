import OMAReductions.R_arxiv_2007_00182_R1

-- Credit: @zy32tang
/-
Split closed walks at repeated vertices. Once circulation vanishes on
closed walks, integrate to one chosen root in each component. The common
return walk cancels, so we do not need a separate reversal formula.
-/

open SimpleGraph

namespace EdgePrimitive

variable {V A : Type} [AddCommGroup A] {G : SimpleGraph V}

def wt (d : V → V → A) {x y : V} (w : G.Walk x y) : A :=
  ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1))

lemma wt_nil (d : V → V → A) (x : V) : wt d (Walk.nil : G.Walk x x) = 0 := by
  simp [wt]

lemma wt_cons (d : V → V → A) {x y z : V} (h : G.Adj x y) (p : G.Walk y z) :
    wt d (.cons h p) = d x y + wt d p := by
  unfold wt
  rw [Walk.length_cons, Finset.sum_range_succ']
  rw [add_comm]
  simp only [Walk.getVert_cons_succ, Walk.getVert_zero]

lemma wt_append (d : V → V → A) {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    wt d (p.append q) = wt d p + wt d q := by
  induction p with
  | nil => rw [Walk.nil_append, wt_nil, zero_add]
  | cons h p ih => rw [Walk.cons_append, wt_cons, wt_cons, ih, add_assoc]

lemma wt_closed (d : V → V → A) (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cycles : ∀ x (w : G.Walk x x), w.IsCycle → wt d w = 0)
    (x : V) (w : G.Walk x x) : wt d w = 0 := by
  generalize hw : w.length = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases w with
    | nil => exact wt_nil d _
    | cons h p =>
      by_cases path : p.IsPath
      · by_cases long : 3 ≤ (Walk.cons h p).length
        · apply cycles
          refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, long⟩
          rw [Walk.tail_cons]
          exact (Walk.isPath_copy p _ _).mpr path
        · -- A short return along a path must retrace the first edge.
          rw [Walk.length_cons] at long
          have retrace : p = h.symm.toWalk :=
            Walk.eq_of_length_le_one (by omega) (by simp)
          rw [retrace, wt_cons, Adj.toWalk, wt_cons, wt_nil, add_zero, anti _ _ h,
            neg_add_cancel]
      · -- Excise a nonempty closed subwalk of the tail. Both walks get shorter.
        rw [Walk.isPath_iff_isSubwalk_imp_nil] at path
        push Not at path
        obtain ⟨v, u, ⟨a, b, rfl⟩, hu⟩ := path
        have pos := Walk.not_nil_iff_lt_length.mp hu
        simp only [Walk.length_cons, Walk.length_append] at hw
        have inner := ih u.length (by omega) v u rfl
        have outer := ih (Walk.cons h (a.append b)).length
          (by rw [Walk.length_cons, Walk.length_append]; omega) x (Walk.cons h (a.append b)) rfl
        simpa only [wt_cons, wt_append, inner, add_zero] using outer

end EdgePrimitive

namespace EdgePrimitive

private theorem potential {V A : Type} [AddCommGroup A] (G : SimpleGraph V)
    (d : V → V → A) (anti : ∀ x y, G.Adj x y → d x y = -d y x)
    (cycles : ∀ x (w : G.Walk x x), w.IsCycle → wt d w = 0) :
    ∃ f : V → A, ∀ x y, G.Adj x y → f x - f y = d x y := by
  classical
  choose root hroot using fun c : G.ConnectedComponent => c.exists_rep
  let r (x : V) := root (G.connectedComponentMk x)
  have path (x : V) : Nonempty (G.Walk x (r x)) :=
    ConnectedComponent.exact (hroot (G.connectedComponentMk x)).symm
  let w (x : V) := Classical.choice (path x)
  refine ⟨fun x => wt d (w x), ?_⟩
  intro x y h
  have compare {a b : V} (ha : a = b) (p : G.Walk x a) (q : G.Walk y b) :
      wt d p - wt d q = d x y := by
    subst b
    have first := wt_closed d anti cycles x (p.append p.reverse)
    have second := wt_closed d anti cycles x ((Walk.cons h q).append p.reverse)
    rw [wt_append] at first
    rw [wt_append, wt_cons] at second
    apply sub_eq_iff_eq_add.mpr
    exact add_right_cancel (first.trans second.symm)
  exact compare (congrArg root (ConnectedComponent.connectedComponentMk_eq_of_adj h)) (w x) (w y)

end EdgePrimitive

theorem OMA.solution : OMA.R_arxiv_2007_00182_R1.H2 := by
  intro m V _ G d anti cycles
  exact EdgePrimitive.potential G d anti cycles
