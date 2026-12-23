import IGBlueprint.Lib.N47_2FinWalAt

/-!
# Node 47.2, the two walks: one advance along the real line

`At.walk`: a walk at a real point beyond which the reading is at most `-2` advances to the first jump of `b` beyond
the point, or along the whole ray if there is no such jump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_2Fin.Wal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open InteractingSLE (Chart)
open IGBlueprint.Lib.N47_2FinTip (Cht)
open InteractingSLE.PiecewiseConstantBoundaryData (jumpSet leftLim rightLim)

variable {k : ℝ} {b : Steps} {s e : Side} {f : HField} {c : Outward} {ch : Chart} {A : Set ℂ} {p : ℝ}
  {u : BoundaryPlan} {i : BoundaryTurn} {θ : ℝ}

/-- The interval from `p` to `q` on the side `s`. -/
def seg (s : Side) (p q : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' {x | s.sign * p ≤ s.sign * x ∧ s.sign * x ≤ s.sign * q}

/-- The ray from `p` on the side `s`. -/
def tail (s : Side) (p : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' {x | s.sign * p ≤ s.sign * x}

/-- The active pieces of a log with their durations. -/
def acts (l : WordLog) : List (Stage × ℝ≥0∞) := l.filterMap fun e => e.active.map fun a => (a, e.duration)

theorem acts_none (l : WordLog) {e : WordEvent} (h : e.active = none) : acts (l ++ [e]) = acts l := by
  unfold acts
  rw [List.filterMap_append]
  simp [h]

theorem acts_some (l : WordLog) {e : WordEvent} {a : Stage} (h : e.active = some a) :
    acts (l ++ [e]) = acts l ++ [(a, e.duration)] := by
  unfold acts
  rw [List.filterMap_append]
  simp [h]

theorem mem_jump (hb : b.valid) {x : ℝ} : x ∈ jumpSet b.value b.changes ↔ leftLim b.value x ≠ rightLim b.value x := by
  unfold jumpSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hn
  exact h ((N5_2Fin.lim_eq_of_notMem hb hn).1.trans (N5_2Fin.lim_eq_of_notMem hb hn).2.symm)

theorem mark_of_site {w : Word} {x : ℝ} (h : x ∈ w.sites s) : x ∈ w.marks := by
  obtain ⟨r, hr⟩ := h
  rw [N7_1H.mem_marks]
  cases s
  · exact Or.inr (Or.inl ⟨_, hr, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, hr, rfl⟩)

/-- The order of the visible points. -/
theorem At.lt_iff (h : At k b s f c ch A p) (hg : Geo c.state.chart c.state.past) {y y' x x' : ℝ} (hy : y ∈ s.ray)
    (hy' : y' ∈ s.ray) (h1 : c.state.chart (realPt y) = realPt x) (h2 : c.state.chart (realPt y') = realPt x') :
    s.sign * y < s.sign * y' ↔ s.sign * x < s.sign * x' := by
  have key : ∀ {y y' x x' : ℝ}, y ∈ s.ray → c.state.chart (realPt y) = realPt x → c.state.chart (realPt y') = realPt x' →
      s.sign * y < s.sign * y' → s.sign * x < s.sign * x' := by
    intro y y' x x' hy h1 h2 hlt
    obtain ⟨z, -, h3, h4⟩ := h.inn y hy
    obtain rfl := N7_3Fin.realPt_inj (h1.symm.trans h3)
    exact hg.mono' hy hlt h1 h4 h2
  refine ⟨key hy h1 h2, fun hlt => ?_⟩
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h3 | h3
  · have h4 : y' = y := by
      rcases mul_eq_mul_left_iff.1 h3 with h5 | h5
      · exact h5
      · exact absurd h5 (N7_3Fin.sign_ne s)
    subst h4
    rw [N7_3Fin.realPt_inj (h1.symm.trans h2)] at hlt
    exact lt_irrefl _ hlt
  · exact lt_asymm hlt (key hy' h2 h1 h3)

theorem At.inj (h : At k b s f c ch A p) (hg : Geo c.state.chart c.state.past) {y y' x : ℝ} (hy : y ∈ s.ray)
    (hy' : y' ∈ s.ray) (h1 : c.state.chart (realPt y) = realPt x) (h2 : c.state.chart (realPt y') = realPt x) : y = y' := by
  have h3 : ¬ s.sign * y < s.sign * y' := fun h4 => lt_irrefl _ ((h.lt_iff hg hy hy' h1 h2).1 h4)
  have h5 : ¬ s.sign * y' < s.sign * y := fun h4 => lt_irrefl _ ((h.lt_iff hg hy' hy h2 h1).1 h4)
  exact mul_left_cancel₀ (N7_3Fin.sign_ne s) (le_antisymm (not_lt.1 h5) (not_lt.1 h3))

/-- The finite image of an interval of the real line. -/
theorem At.img_seg (h : At k b s f c ch A p) (hg : Geo c.state.chart c.state.past) {y q : ℝ} (hy : y ∈ s.ray)
    (h1 : c.state.chart (realPt y) = realPt q) {z : ℂ} :
    pt z ∈ c.state.chart '' (linePiece 0 y).trace ↔ z ∈ seg s p q := by
  have hy0 : 0 ≤ s.sign * y := le_of_lt hy
  have hq : q ∈ far s p := by
    obtain ⟨z, h2, h3, -⟩ := h.inn y hy
    rwa [N7_3Fin.realPt_inj (h1.symm.trans h3)]
  rw [linePiece_trace hy0]
  constructor
  · rintro ⟨_, ⟨x, ⟨h2, h3⟩, rfl⟩, h4⟩
    rcases h2.eq_or_lt with h5 | h5
    · have h6 : x = 0 := (mul_eq_zero.1 h5.symm).resolve_left (N7_3Fin.sign_ne s)
      subst h6
      rw [N7_3Fin.realPt_zero, h.tip] at h4
      exact ⟨p, ⟨le_rfl, le_of_lt hq⟩, OnePoint.coe_injective h4⟩
    · obtain ⟨x', h6, h7, -⟩ := h.inn x h5
      refine ⟨x', ⟨le_of_lt h6, ?_⟩, OnePoint.coe_injective (h7.symm.trans h4)⟩
      by_contra h8
      exact absurd ((h.lt_iff hg hy h5 h1 h7).2 (not_le.1 h8)) (not_lt.2 h3)
  · rintro ⟨x, ⟨h2, h3⟩, rfl⟩
    rcases h2.eq_or_lt with h5 | h5
    · have h6 : p = x := mul_left_cancel₀ (N7_3Fin.sign_ne s) h5
      subst h6
      exact ⟨realPt 0, ⟨0, by simpa using hy0, rfl⟩, by rw [N7_3Fin.realPt_zero, h.tip]; rfl⟩
    · obtain ⟨y', h6, -, h7⟩ := h.out x h5
      refine ⟨realPt y', ⟨y', ⟨le_of_lt h6, ?_⟩, rfl⟩, h7⟩
      by_contra h8
      exact absurd ((h.lt_iff hg hy h6 h1 h7).1 (not_le.1 h8)) (not_lt.2 h3)

theorem At.img_tail (h : At k b s f c ch A p) (hg : Geo c.state.chart c.state.past) {z : ℂ} :
    pt z ∈ c.state.chart '' (alongRay s).trace ↔ z ∈ tail s p := by
  rw [N7_3Fin.alongRay_trace]
  constructor
  · rintro ⟨_, rfl | ⟨x, h2, rfl⟩, h4⟩
    · rw [hg.inf] at h4
      exact absurd h4.symm (OnePoint.coe_ne_infty z)
    · rcases (show 0 ≤ s.sign * x from h2).eq_or_lt with h5 | h5
      · have h6 : x = 0 := (mul_eq_zero.1 h5.symm).resolve_left (N7_3Fin.sign_ne s)
        subst h6
        rw [N7_3Fin.realPt_zero, h.tip] at h4
        exact ⟨p, le_refl (s.sign * p), OnePoint.coe_injective h4⟩
      · obtain ⟨x', h6, h7, -⟩ := h.inn x h5
        exact ⟨x', (show s.sign * p < s.sign * x' from h6).le, OnePoint.coe_injective (h7.symm.trans h4)⟩
  · rintro ⟨x, h2, rfl⟩
    rcases (show s.sign * p ≤ s.sign * x from h2).eq_or_lt with h5 | h5
    · have h6 : p = x := mul_left_cancel₀ (N7_3Fin.sign_ne s) h5
      subst h6
      exact ⟨realPt 0, Or.inr ⟨0, by simp, rfl⟩, by rw [N7_3Fin.realPt_zero, h.tip]; rfl⟩
    · obtain ⟨y', h6, -, h7⟩ := h.out x h5
      exact ⟨realPt y', Or.inr ⟨y', (show 0 < s.sign * y' from h6).le, rfl⟩, h7⟩

/-- The chart and the field after an advance. -/
theorem cht_shift {c d : SwitchState} (h : Cht k c ch f) (y : ℝ) (h1 : d.chart = c.chart ∘ translate (y : ℂ))
    (h2 : d.h = pullAdd hWin (fun z => z + (y : ℂ)) (fun _ => 0) c.h) : Cht k d (ch.recenter y) f := by
  have hm : ∀ z ∈ IGBlueprint.H, z + (y : ℂ) ∈ IGBlueprint.H := fun z hz => by
    show 0 < (z + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz
  refine ⟨h.conf.recenter y, Chart.continuousOn_recenter_lift h.lift, fun z hz => ?_, ?_⟩
  · rw [h1]
    exact h.map _ (hm z hz)
  · have hl : ContinuousOn (fun z => chi k * ch.2.2 (ch.2.1 z)) IGBlueprint.H := continuousOn_const.mul h.lift
    rw [h2, h.fld, (N47_2FinTip.conf_inv h.conf).pullAdd_comp (conf_shift y) hl continuousOn_const f]
    refine pullAdd_congr (fun z _ => rfl) (fun z _ => ?_) f
    show chi k * ch.2.2 (ch.2.1 (z + (y : ℂ))) + 0 = _
    rw [add_zero]
    rfl

/-- The marks after an advance. -/
theorem At.marks_shift (h : At k b s f c ch A p) (hk : 0 < k) (hb : b.valid)
    (hf : Fit k b u c.state.chart c.state.past c.state.w c.state.last) (θ : ℝ) {y₀ y x : ℝ} (hy : y ∈ s.ray)
    (hy' : y + y₀ ∈ s.ray) (h1 : c.state.chart (realPt (y + y₀)) = realPt x) :
    y ∈ ((c.state.turn k θ).atNewRoot k y₀).marks ↔ x ∈ jumpSet b.value b.changes := by
  have key : ∀ e : Side, ∀ᶠ z in 𝓝[far e (y + y₀)] (y + y₀),
      (c.state.turn k θ).heights k z = outLim b e x + (c.state.last * chi k + (θ - c.state.last) * chi k) := fun e => by
    filter_upwards [h.hts hb hf (e := e) (Or.inr ⟨hy', h1⟩),
      nhdsWithin_le_nhds ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hy')] with z h2 h3
    replace h3 : z ∈ s.ray := h3
    rw [turn_eq, turnW_heights hk _ _ (ray_ne h3), h2, add_assoc]
  have h2 := key .left
  have h3 := key .right
  rw [far_left] at h2
  rw [far_right] at h3
  rw [mem_jump hb]
  unfold Word.atNewRoot
  rw [N5_2Fin.word_marks (breaks_valid k _), N5_2Fin.limL_eq h2, N5_2Fin.limR_eq h3]
  simp only [ray_ne hy, false_or, ne_eq, add_left_inj]
  rfl

theorem side_of_dead (hc : (c.state.turn k θ).cum s 0 ≤ -2) : wside c k (foreverTurn θ s) = s := by
  unfold wside Outward.forward
  exact ite_eq_left hc

/-- **One advance.** -/
theorem At.walk (hk : flowing k) (hb : b.valid) (h : At k b s f c ch A p) (hst : St k b [foreverTurn θ s] c)
    (hbad : outRead k b θ s p ≤ -2) :
    ((∀ x ∈ far s p, x ∉ jumpSet b.value b.changes) ∧ (c.step k [foreverTurn θ s]).state.done = true ∧
      (c.step k [foreverTurn θ s]).state.past.finiteTrace = A ∪ tail s p ∧
      acts (c.step k [foreverTurn θ s]).log = acts c.log) ∨
    ∃ q ∈ far s p, q ∈ jumpSet b.value b.changes ∧
      (∀ x ∈ far s p, x ∈ jumpSet b.value b.changes → s.sign * q ≤ s.sign * x) ∧
      At k b s f (c.step k [foreverTurn θ s]) (ch.recenter (ch.1 q).re) (A ∪ seg s p q) q ∧
      (∀ᶠ y in 𝓝[far s.opp 0] (0 : ℝ), (c.step k [foreverTurn θ s]).state.chart (realPt y) ∈
        (c.step k [foreverTurn θ s]).state.past.trace) ∧
      acts (c.step k [foreverTurn θ s]).log = acts c.log := by
  set i := foreverTurn θ s with hi
  obtain ⟨hf, -⟩ := hst.live h.live
  have hg := hf.geo
  have hcum : (c.state.turn k i.θ).cum s 0 ≤ -2 := (h.read hk.1 hb hf θ).trans_le hbad
  have hv : (c.state.turn k i.θ).ordered := turnW_ordered hf.ord _
  have hr : ¬ c.state.runs k i.θ := fun h1 => absurd ((ready_iff.1 h1.2).2 s) (not_lt.2 hcum)
  have he : ¬ c.ended [i] := by
    rintro (h1 | h1)
    · rw [h.live] at h1; exact Bool.noConfusion h1
    · rw [h.idx] at h1; exact absurd h1 (by simp)
  have hidx : [i][c.index]? = some i := by rw [h.idx]; rfl
  have hs : wside c k i = s := side_of_dead hcum
  have hsite : ∀ x ∈ far s p, x ∈ jumpSet b.value b.changes → ∃ y ∈ s.ray, ch.1 x = y ∧
      c.state.chart (realPt y) = realPt x ∧ y ∈ (c.state.turn k i.θ).sites s := fun x hx hj => by
    obtain ⟨y, h1, h2, h3⟩ := h.out x hx
    exact ⟨y, h1, h2, h3, site_of_mark hv h1 (by rw [turn_eq, turnW_marks]; exact (h.mks y h1 x h3).2 hj)⟩
  rw [step_walk he hidx hr]
  rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
  · right
    have hn : ¬ i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) := fun h1 => by
      have h2 : (⊤ : ℝ≥0∞) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i) := h1
      unfold wtime at ht
      rw [top_le_iff.1 h2, min_top_right] at ht
      exact lt_irrefl _ ht
    obtain ⟨h1, h2⟩ := wend_site ht hn
    set y₀ := wend c k i with hy₀
    rw [hs] at h1 h2
    obtain ⟨q, h3, h4, h5⟩ := h.inn y₀ h2
    have h6 : ch.1 q = y₀ := by
      obtain ⟨y, h7, h8, h9⟩ := h.out q h3
      rw [h8, h.inj hg h7 h2 h9 h4]
    have h7 : (ch.1 q).re = y₀ := by rw [h6]; rfl
    have hy0 : 0 ≤ s.sign * y₀ := le_of_lt h2
    obtain ⟨hf', htr⟩ := walk_fit hk (u := [i]) (fun a ha a' ha' => by
        rw [List.mem_singleton.1 ha, List.mem_singleton.1 ha', sub_self, abs_zero]; exact Real.pi_pos.le) hf
      (List.mem_singleton_self i) hcum hy0 fun x hx hx' => by
        have h8 := wend_free (c := c) (k := k) (i := i) (x := x) (by rw [hs]; exact hx) (by rw [hs]; exact hx')
        rw [hs] at h8
        exact h8
    rw [walk_fin ht, ← hy₀]
    have hadd : ∀ y ∈ s.ray, y + y₀ ∈ s.ray := fun y hy => by
      show 0 < s.sign * (y + y₀)
      rw [mul_add]
      exact add_pos_of_pos_of_nonneg hy hy0
    have htp : ∀ y : ℝ, translate (y₀ : ℂ) (realPt y) = realPt (y + y₀) := fun y => by
      show pt ((y : ℂ) + (y₀ : ℂ)) = pt ((y + y₀ : ℝ) : ℂ)
      rw [Complex.ofReal_add]
    refine ⟨q, h3, (h.mks y₀ h2 q h4).1 (by have h8 := mark_of_site h1; rwa [turn_eq, turnW_marks] at h8), fun x hx hj => ?_, ?_, ?_,
      acts_none _ rfl⟩
    · obtain ⟨y, h8, -, h9, h10⟩ := hsite x hx hj
      have h11 := wend_free (c := c) (k := k) (i := i) (x := y) (by rw [hs]; exact h10) (by rw [hs]; exact h8)
      rw [hs, ← hy₀] at h11
      by_contra h12
      exact absurd ((h.lt_iff hg h8 h2 h9 h4).2 (not_le.1 h12)) (not_lt.2 h11)
    · rw [h7]
      refine ⟨rfl, ?_, cht_shift h.cht y₀ rfl rfl, ?_, ?_, fun x hx => ?_, fun y hy => ?_, fun y hy x hx => ?_⟩
      · show (if _ then _ else _) = 0
        rw [ite_eq_right hn]
        exact h.idx
      · show (c.state.past.join ((linePiece 0 y₀).map c.state.chart)).finiteTrace = _
        unfold Curve.finiteTrace
        rw [htr, preimage_union]
        congr 1
        · exact h.set
        · ext z
          exact h.img_seg hg h2 h4
      · show c.state.chart (translate (y₀ : ℂ) (pt 0)) = _
        rw [← N7_3Fin.realPt_zero, htp, zero_add, h4]
      · have hx' : x ∈ far s p := lt_trans (show s.sign * p < s.sign * q from h3) hx
        obtain ⟨y, h8, h9, h10⟩ := h.out x hx'
        have h11 : s.sign * y₀ < s.sign * y := (h.lt_iff hg h2 h8 h4 h10).2 hx
        refine ⟨y - y₀, ?_, ?_, ?_⟩
        · show 0 < s.sign * (y - y₀)
          rw [mul_sub]
          linarith
        · show ch.1 x - (y₀ : ℂ) = _
          rw [h9, Complex.ofReal_sub]
        · show c.state.chart (translate (y₀ : ℂ) (realPt (y - y₀))) = _
          rw [htp, sub_add_cancel, h10]
      · obtain ⟨x, h8, h9, h10⟩ := h.inn (y + y₀) (hadd y hy)
        have h11 : x ∈ far s q := (h.lt_iff hg h2 (hadd y hy) h4 h9).1 (by rw [mul_add]; linarith [show 0 < s.sign * y from hy])
        refine ⟨x, h11, ?_, ?_⟩
        · show c.state.chart (translate (y₀ : ℂ) (realPt y)) = _
          rw [htp, h9]
        · show realPt x ∉ (c.state.past.join ((linePiece 0 y₀).map c.state.chart)).trace
          rw [htr]
          rintro (h12 | h12)
          · exact h10 h12
          · obtain ⟨x', ⟨-, h13⟩, h14⟩ := (h.img_seg hg h2 h4 (z := (x : ℂ))).1 h12
            rw [Complex.ofReal_injective h14] at h13
            exact absurd h11 (not_lt.2 h13)
      · refine h.marks_shift hk.1 hb hf θ hy (hadd y hy) ?_
        rw [← htp]
        exact hx
    · have h8 : Ioo (-|y₀|) |y₀| ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos (abs_pos.2 (ray_ne h2))) (abs_pos.2 (ray_ne h2))
      filter_upwards [nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with y h9 h10
      show c.state.chart (translate (y₀ : ℂ) (realPt y)) ∈
        (c.state.past.join ((linePiece 0 y₀).map c.state.chart)).trace
      rw [htr, htp]
      refine Or.inr ⟨_, (mem_linePiece hy0 _).2 ?_, rfl⟩
      have h11 : s.opp.sign * 0 < s.opp.sign * y := h10
      rw [N7_3Fin.sign_opp] at h11
      rw [abs_ray h2] at h9
      cases s <;> simp only [Side.sign] at h9 h11 ⊢ <;> constructor <;> linarith [h9.1, h9.2]
  · left
    have hno : ∀ x ∈ far s p, x ∉ jumpSet b.value b.changes := fun x hx hj => by
      obtain ⟨y, h1, -, -, h2⟩ := hsite x hx hj
      have h3 := wtime_le (c := c) (k := k) (i := i) (x := y) (by rw [hs]; exact h2) (by rw [hs]; exact h1)
      rw [ht] at h3
      exact absurd h3 (not_le.2 ENNReal.ofReal_lt_top)
    obtain ⟨-, -, h1⟩ := walk_ray hk hf (List.mem_singleton_self i) hcum fun x hx hx' => by
      have h3 := wtime_le (c := c) (k := k) (i := i) (x := x) (by rw [hs]; exact hx) (by rw [hs]; exact hx')
      rw [ht] at h3
      exact absurd h3 (not_le.2 ENNReal.ofReal_lt_top)
    rw [walk_top ht]
    refine ⟨hno, rfl, ?_, acts_none _ rfl⟩
    show (c.state.past.join ((alongRay (wside c k i)).map c.state.chart)).finiteTrace = _
    rw [hs]
    unfold Curve.finiteTrace
    rw [h1, preimage_union]
    congr 1
    · exact h.set
    · ext z
      exact h.img_tail hg

end IGBlueprint.Lib.N47_2Fin.Wal
