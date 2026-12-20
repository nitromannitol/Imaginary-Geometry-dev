import IGBlueprint.Lib.N6_3Box

/-!
# Node 6.3: the changed interval before a remote root, compared by one box

IG.tex 2369-2389: "alter the short interval before a remote integer root". The altered word
`pairWord w (y - e) y a` adds an increment `a` at `y - e` and `-a` at `y` on the right, so its
cumulative heights differ from those of `w` exactly on `[y - e, y)`. One box `B̄(y - e/2, 2e)`
holds both new marks at distance `e/2 = r/4` from its center and no mark of `w`, as soon as all
marks of `w` lie at or below `y - 3e`. So node 6.1 applies with `δ = 1/4`
(`comparison_pair`), and the chord laws of the two words are equivalent on curves missing that
box (`chordal_pair_equiv`). A curve whose trace avoids `realPt y` misses all such boxes with `e`
small (`miss_of_not_mem`), which is the form in which the cover of node 6.3 uses the comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Pair

open IGBlueprint IGBlueprint.Lib.N6_3Box

/-- The single box `B̄(c, r)`. -/
def oneBox (c r : ℝ) : Boxes := ⟨1, fun _ => c, fun _ => r⟩

/-- The word `w` with the right increments `a` at `p` and `-a` at `q` appended. -/
def pairWord (w : Word) (p q a : ℝ) : Word := ⟨w.left, w.right ++ [(p, a), (q, -a)]⟩

theorem right_pair (w : Word) (p q a : ℝ) :
    (pairWord w p q a).right = w.right ++ [(p, a), (q, -a)] := rfl

theorem sum_get (l : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum :=
  Fin.sum_univ_fun_getElem l f

theorem cum_eq (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = ((w.atSide s).map fun e => if |e.1| ≤ r then e.2 else 0).sum := by
  show (∑ i : Fin (w.atSide s).length,
    (fun e : ℝ × ℝ => if |e.1| ≤ r then e.2 else 0) ((w.atSide s).get i)) = _
  exact sum_get (w.atSide s) (fun e => if |e.1| ≤ r then e.2 else 0)

theorem atSide_left_pair (w : Word) (p q a : ℝ) :
    (pairWord w p q a).atSide .left = w.atSide .left := by
  simp [Word.atSide, Side.select, pairWord]

theorem atSide_right_pair (w : Word) (p q a : ℝ) :
    (pairWord w p q a).atSide .right = w.atSide .right ++ [(p, a), (q, -a)] := by
  simp [Word.atSide, Side.select, pairWord]

theorem cum_pair_left (w : Word) (p q a r : ℝ) :
    (pairWord w p q a).cum .left r = w.cum .left r := by
  rw [cum_eq, cum_eq, atSide_left_pair]

theorem cum_pair_right (w : Word) (p q a r : ℝ) :
    (pairWord w p q a).cum .right r =
      w.cum .right r + ((if |p| ≤ r then a else 0) + (if |q| ≤ r then -a else 0)) := by
  rw [cum_eq, cum_eq, atSide_right_pair, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem mem_range_xR {w : Word} {x : ℝ} : x ∈ range w.xR ↔ ∃ b, (x, b) ∈ w.right := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(w.right.get i).2, List.get_mem w.right i⟩
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb
    exact ⟨i, show (w.right.get i).1 = x by rw [hi]⟩

theorem mem_marks {w : Word} {x : ℝ} :
    x ∈ w.marks ↔ x = 0 ∨ x ∈ range w.xL ∨ x ∈ range w.xR := by
  simp only [Word.marks, InteractingSLE.forceJumpSet, mem_insert_iff, mem_union]

theorem mem_right_pair {w : Word} {p q a x b : ℝ} :
    (x, b) ∈ (pairWord w p q a).right ↔
      (x, b) ∈ w.right ∨ (x, b) = (p, a) ∨ (x, b) = (q, -a) := by
  rw [right_pair]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]

theorem mem_marks_pair {w : Word} {p q a x : ℝ} :
    x ∈ (pairWord w p q a).marks ↔ x ∈ w.marks ∨ x = p ∨ x = q := by
  rw [mem_marks, mem_marks, mem_range_xR, mem_range_xR]
  have hl : range (pairWord w p q a).xL = range w.xL := rfl
  rw [hl]
  constructor
  · rintro (h | h | ⟨b, hb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · rcases mem_right_pair.1 hb with h | h | h
      · exact Or.inl (Or.inr (Or.inr ⟨b, h⟩))
      · exact Or.inr (Or.inl (Prod.mk.inj h).1)
      · exact Or.inr (Or.inr (Prod.mk.inj h).1)
  · rintro ((h | h | ⟨b, hb⟩) | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨b, mem_right_pair.2 (Or.inl hb)⟩)
    · exact Or.inr (Or.inr ⟨a, mem_right_pair.2 (Or.inr (Or.inl rfl))⟩)
    · exact Or.inr (Or.inr ⟨-a, mem_right_pair.2 (Or.inr (Or.inr rfl))⟩)

theorem monotone_xR_iff {w : Word} :
    Monotone w.xR ↔ w.right.Pairwise (fun e f => e.1 ≤ f.1) := by
  constructor
  · intro h
    exact List.pairwise_iff_getElem.2 fun i j hi hj hij =>
      h (Fin.mk_le_mk.2 hij.le : (⟨i, hi⟩ : Fin w.right.length) ≤ ⟨j, hj⟩)
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact List.pairwise_iff_getElem.1 h i.1 j.1 i.2 j.2 hlt
    · rw [heq]

/-- The weight of the right marks of `w` at the position `z`, as a list sum. -/
theorem sum_filter_right (w : Word) (z : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => w.xR i = z), w.ρR i) =
      (w.right.map fun e => if e.1 = z then e.2 else 0).sum := by
  rw [Finset.sum_filter]
  exact sum_get w.right (fun e => if e.1 = z then e.2 else 0)

/-- **The altered word is ready** when the new marks are positive, in order, and beyond the right
marks of `w`. -/
theorem ready_pair {w : Word} (hw : w.ready) {p q a : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hle : ∀ x ∈ range w.xR, x ≤ p) : (pairWord w p q a).ready := by
  obtain ⟨⟨hL1, hL2, hR1, hR2⟩, hth⟩ := hw
  refine ⟨⟨hL1, hL2, ?_, ?_⟩, ?_⟩
  · rw [monotone_xR_iff, right_pair, List.pairwise_append]
    refine ⟨monotone_xR_iff.1 hR1, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact hpq
    · intro e he f hf
      have hep : e.1 ≤ p := hle _ (mem_range_xR.2 ⟨e.2, he⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact hep
      · exact hep.trans hpq
  · intro i
    obtain ⟨b, hb⟩ := mem_range_xR.1 (⟨i, rfl⟩ : (pairWord w p q a).xR i ∈ range _)
    rcases mem_right_pair.1 hb with h | h | h
    · obtain ⟨j, hj⟩ := mem_range_xR.2 ⟨b, h⟩
      rw [← hj]
      exact hR2 j
    · rw [(Prod.mk.inj h).1]; exact hp.le
    · rw [(Prod.mk.inj h).1]; exact hp.le.trans hpq
  · rintro (h | h)
    · exact hth (Or.inl h)
    · refine hth (Or.inr ?_)
      rw [sum_filter_right] at h ⊢
      rw [right_pair, List.map_append, List.sum_append] at h
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ite_eq_right hp.ne', ite_eq_right (hp.trans_le hpq).ne'] at h
      exact h

theorem valid_oneBox {c r : ℝ} (hr : 0 < r) (hrc : r < c) : (oneBox c r).valid := by
  refine ⟨fun i => ⟨hr, ?_⟩, fun i j hij => absurd (Fin.ext ?_) hij⟩
  · show r < |c|
    rw [abs_of_pos (hr.trans hrc)]
    exact hrc
  · have h1 := i.2
    have h2 := j.2
    simp only [oneBox] at h1 h2
    omega

/-- A real point lies in the union of one box exactly when it is within the radius. -/
theorem realPt_mem_union {c r x : ℝ} : realPt x ∈ (oneBox c r).union ↔ |x - c| ≤ r := by
  constructor
  · rintro ⟨-, -, i, hi⟩
    change ‖((x : ℂ)) - ((c : ℝ) : ℂ)‖ ≤ r at hi
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hi
  · intro h
    refine ⟨N2_9.realPt_mem_closure_half x, OnePoint.coe_ne_infty _, ⟨0, by simp [oneBox]⟩, ?_⟩
    show ‖((x : ℂ)) - ((c : ℝ) : ℂ)‖ ≤ r
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h

/-- **The box comparison of node 6.1** between `w` and the altered word, with `δ = 1/4`. -/
theorem comparison_pair {w : Word} (hw : w.ready) {c r p q a : ℝ} (hr : 0 < r) (hrc : r < c)
    (hmk : ∀ x ∈ w.marks, x < c - r) (hp : |p - c| ≤ r / 4) (hq : |q - c| ≤ r / 4)
    (hpq : p ≤ q) : (oneBox c r).comparison w (pairWord w p q a) (1/4) := by
  have hpl := (abs_le.1 hp).1
  have hph := (abs_le.1 hp).2
  have hql := (abs_le.1 hq).1
  have hqh := (abs_le.1 hq).2
  have h0 : (0 : ℝ) < c - r := hmk 0 (mem_marks.2 (Or.inl rfl))
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hfar : ∀ x ∈ w.marks, ¬ |x - c| ≤ r := fun x hx h => by
    have := hmk x hx
    have := (abs_le.1 h).1
    linarith
  refine ⟨valid_oneBox hr hrc, by norm_num, le_rfl, hw,
    ready_pair hw hp0 hpq fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have := hmk x (mem_marks.2 (Or.inr (Or.inr hx)))
    linarith
  · intro x hx i h
    exact absurd h (hfar x hx)
  · intro x hx i h
    change |x - c| ≤ r at h
    change |x - c| ≤ 1/4 * r
    rcases mem_marks_pair.1 hx with hx | rfl | rfl
    · exact absurd h (hfar x hx)
    · linarith
    · linarith
  · intro s
    cases s
    · rw [cum_pair_left]
    · rw [cum_pair_right, abs_of_pos hp0, abs_of_pos hq0, ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
      ring
  · intro s x hx hxU
    cases s
    · rw [cum_pair_left]
    · have hx0 : 0 < x := by
        have : 0 < Side.right.sign * x := hx
        simpa [Side.sign] using this
      have hxr : r < |x - c| := lt_of_not_ge fun h => hxU (realPt_mem_union.2 h)
      rw [cum_pair_right, abs_of_pos hx0, abs_of_pos hp0, abs_of_pos hq0]
      rcases lt_abs.1 hxr with h | h
      · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
        ring
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        ring

/-- **The interval comparison of node 6.3**: altering the interval `[y - e, y)` beyond all marks
of `w` keeps the chord law up to equivalence on curves missing the box `B̄(y - e/2, 2e)`. -/
theorem chordal_pair_equiv {k : ℝ}
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {y e : ℝ} (he : 0 < e) (hmk : ∀ x ∈ w.marks, x + 3 * e ≤ y)
    (a : ℝ) :
    Equivalent ((chordal k w).restrict (Miss (oneBox (y - e / 2) (2 * e))))
      ((chordal k (pairWord w (y - e) y a)).restrict (Miss (oneBox (y - e / 2) (2 * e)))) := by
  have h0 := hmk 0 (mem_marks.2 (Or.inl rfl))
  refine chordal_restrict_equiv hcomp (comparison_pair hw (by linarith) (by linarith)
    (fun x hx => by have := hmk x hx; linarith) ?_ ?_ (by linarith))
  · rw [show y - e - (y - e / 2) = -(e / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  · rw [show y - (y - e / 2) = e / 2 by ring, abs_of_pos (by linarith)]
    linarith

/-- **The interval comparison on a piece**: on an event inside the box-miss set the original chord
law is absolutely continuous with respect to the chord law of the altered word (the form used
by `N6_3MergeAC.MergeCouplingAC`). -/
theorem restrict_ac_pair {k : ℝ}
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} (hw : w.ready) {y e : ℝ} (he : 0 < e) (hmk : ∀ x ∈ w.marks, x + 3 * e ≤ y)
    (a : ℝ) {E : Set Curve} (hE : E ⊆ Miss (oneBox (y - e / 2) (2 * e))) :
    (chordal k w).restrict E ≪ chordal k (pairWord w (y - e) y a) :=
  (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hE le_rfl)).trans
    ((chordal_pair_equiv hcomp hw he hmk a).1.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

/-- **Small boxes are missed**: a curve whose trace avoids `realPt y` misses the box
`B̄(y - e/2, 2e)` for all small `e`. -/
theorem miss_of_not_mem {c : Curve} {y : ℝ} (hy : realPt y ∉ c.trace) :
    ∃ ε > 0, ∀ e, 0 < e → e < ε → c ∈ Miss (oneBox (y - e / 2) (2 * e)) := by
  have hcl : IsClosed c.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hopen : IsOpen (pt ⁻¹' c.traceᶜ) :=
    hcl.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (y : ℂ) hy
  refine ⟨ε / 3, by positivity, fun e he heε => ?_⟩
  refine Set.disjoint_left.2 fun p hp hpU => ?_
  obtain ⟨-, hpole, i, hi⟩ := hpU
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpole
  change ‖z - ((y - e / 2 : ℝ) : ℂ)‖ ≤ 2 * e at hi
  have hz : z ∈ Metric.ball (y : ℂ) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - (y : ℂ)‖ = ‖(z - ((y - e / 2 : ℝ) : ℂ)) + ((-(e / 2) : ℝ) : ℂ)‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖z - ((y - e / 2 : ℝ) : ℂ)‖ + ‖((-(e / 2) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * e + e / 2 := by
          gcongr
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      _ < ε := by linarith
  exact hball hz hp

end IGBlueprint.Lib.N6_3Pair
