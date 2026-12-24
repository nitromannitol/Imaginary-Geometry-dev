import IGBlueprint.Lib.N72_4FinUseRst
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.4, `ProbeStep`: the contacts of a wall near an accumulation

The contacts of the cell `j` are the contacts with the closed cell (`vis_of`). `off_btw`, `off_aft`, `off_right`: points of the real line which are off the wall.
`exc`: excursions near an accumulation. `not_run`: the wall does not run along the real line, if the probes from the rationals join it and avoid the other rationals.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Prb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N60_4Fin (run_cont)

variable {p : ConeProfile} {u : DiskPair} {d : ConeCollision} {s : Side} {j : ℕ}

/-- A contact with the closed cell is a contact with the open cell. -/
theorem vis_of (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {r y : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hy : y ∈ Icc ((j:ℝ) - 1) (j + d.foot))
    (e : (d.walls s).run r = realPt y) : r ∈ d.trueVisits s j := by
  have hf := h.root.foot
  rcases h.root.real s r hr ⟨y, e.symm⟩ with ⟨j', -, y', hy', e'⟩ | ⟨h1, h2, h3⟩
  · obtain rfl : y' = y := N43_3Fin.realPt_injective (e'.trans e)
    have a1 : (j' : ℝ) < j + 1 := by linarith [hy'.1, hy.2, hf.2]
    have a2 : (j : ℝ) < j' + 1 := by linarith [hy'.2, hy.1, hf.2]
    have a3 : j' < j + 1 := by exact_mod_cast a1
    have a4 : j < j' + 1 := by exact_mod_cast a2
    obtain rfl : j' = j := by omega
    exact ⟨hr, y', hy', e'⟩
  · subst h2
    have hg' : 0 < (j:ℝ) * p.r - p.a₀ := hg
    have hj1 : j ≠ 1 := by
      rintro rfl
      rw [h1] at hg'; simp at hg'
    have hj2 : (2:ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    rw [e] at h3
    have h4 : (value (realPt y)).re = y := by show (value (pt (y : ℂ))).re = y; rw [N59_2Fin.value_pt]; simp
    rw [h4] at h3
    linarith [h3.2, hy.1, hf.2]

theorem cell {t : ℝ} (ht : t ∈ d.trueVisits s j) : d.reading s t ∈ Ioo ((j:ℝ) - 1) (j + d.foot) := by
  obtain ⟨y, hy, e⟩ := ht.2
  rw [visit_real ht] at e
  exact N43_3Fin.realPt_injective e ▸ hy

/-- The closed set of the contacts with the closed cell. -/
theorem cell_closed (d : ConeCollision) (s : Side) (j : ℕ) : IsClosed ((d.walls s).run ⁻¹' (realPt '' Icc ((j:ℝ) - 1) (j + d.foot))) :=
  ((isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed).preimage (run_cont _)

theorem vis_cell {t : ℝ} (ht : t ∈ d.trueVisits s j) : t ∈ (d.walls s).run ⁻¹' (realPt '' Icc ((j:ℝ) - 1) (j + d.foot)) := by
  obtain ⟨y, hy, e⟩ := ht.2
  exact ⟨y, Ioo_subset_Icc_self hy, e⟩

/-- The reading is continuous at a contact. -/
theorem read_cont {t : ℝ} (ht : t ∈ d.trueVisits s j) : ContinuousAt (d.reading s) t := by
  have h1 : ContinuousAt value ((d.walls s).run t) := by
    rw [visit_real ht]
    exact (OnePoint.continuousAt_coe (f := value)).2 (by exact continuousAt_id)
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp h1 (run_cont _).continuousAt)

theorem read_near {t : ℝ} (ht : t ∈ d.trueVisits s j) {δ : ℝ} (hδ : 0 < δ) : ∃ c < t, ∀ r ∈ Ioc c t, |d.reading s r - d.reading s t| < δ := by
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 (read_cont ht) δ hδ
  refine ⟨t - η, by linarith, fun r hr => ?_⟩
  have := h (x := r) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rwa [Real.dist_eq] at this

/-- Near a contact the wall is in the half-plane or has a contact in the same cell. -/
theorem window (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {t : ℝ} (ht : t ∈ d.trueVisits s j) :
    ∃ c < t, 0 < c ∧ ∀ r ∈ Icc c t, r ∈ d.trueVisits s j ∨ (d.walls s).run r ∈ half := by
  set O : Set Sph := pt '' {z : ℂ | z.re ∈ Ioo ((j:ℝ) - 1) (j + d.foot)} with hO
  have hOo : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)
  have htO : (d.walls s).run t ∈ O := by
    obtain ⟨y, hy, e⟩ := ht.2
    exact ⟨(y:ℂ), by simpa using hy, e⟩
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 (hOo.preimage (run_cont (d.walls s))) t htO
  refine ⟨max (t - η/2) (t/2), max_lt (by linarith) (by linarith [ht.1.1]), lt_max_of_lt_right (by linarith [ht.1.1]), fun r hr => ?_⟩
  have hr0 : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ht.1.1, (le_max_right _ _).trans hr.1], hr.2.trans_lt ht.1.2⟩
  obtain ⟨z, hz, e⟩ := hb (show r ∈ Metric.ball t η by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [(le_max_left _ _).trans hr.1], by linarith [hr.2]⟩)
  have hz0 : 0 ≤ z.im := N10_8Fin.mem_closed.1 (e ▸ wall_sub h s ⟨r, Ioo_subset_Icc_self hr0, rfl⟩)
  rcases hz0.eq_or_lt with h0 | h0
  · left
    refine vis_of h hj hg hr0 (Ioo_subset_Icc_self hz) (e.symm.trans ?_)
    show pt z = pt _
    congr 1; exact Complex.ext (by simp) (by simp [← h0])
  · right; rw [← e]; exact ⟨z, h0, rfl⟩

/-- A real point of the cell on the wall is a contact. -/
theorem on_vis (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {y : ℝ} (hy : y ∈ Ioo ((j:ℝ) - 1) (j + d.foot)) (hm : realPt y ∈ (d.walls s).trace) :
    ∃ r ∈ d.trueVisits s j, d.reading s r = y ∧ (d.walls s).run r = realPt y := by
  obtain ⟨r, hr, e⟩ := hm
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hrv : r ∈ d.trueVisits s j := by
    refine vis_of h hj hg ⟨lt_of_le_of_ne hr.1 fun h0 => ?_, lt_of_le_of_ne hr.2 fun h1 => ?_⟩ (Ioo_subset_Icc_self hy) e
    · rw [← h0, show (d.walls s).run 0 = pole from (h.root.walls s).1] at e
      exact OnePoint.infty_ne_coe _ e
    · obtain ⟨q, hq, hqe⟩ := wall_end h s
      rw [h1, show (d.walls s).run 1 = realPt q from hqe] at e
      linarith [N43_3Fin.realPt_injective e, hy.1]
  exact ⟨r, hrv, N43_3Fin.realPt_injective ((visit_real hrv).symm.trans e), e⟩

/-- **Below an excursion the real line is off the wall.** -/
theorem off_btw (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {a b : ℝ} (ha : a ∈ d.trueVisits s j) (hb : b ∈ d.trueVisits s j)
    (ho : ∀ r ∈ Ioo a b, (d.walls s).run r ∈ half) {y : ℝ} (hy : y ∈ Ioo (d.reading s b) (d.reading s a)) : realPt y ∉ (d.walls s).trace := by
  intro hm
  obtain ⟨r, hr, e, e'⟩ := on_vis h hj hg ⟨(cell hb).1.trans hy.1, hy.2.trans (cell ha).2⟩ hm
  rcases le_or_gt r a with h1 | h1
  · have := (anti h s hj).antitoneOn hr ha h1
    linarith [hy.2]
  rcases le_or_gt b r with h2 | h2
  · have := (anti h s hj).antitoneOn hb hr h2
    linarith [hy.1]
  · exact N7_3Fin.realPt_not_half y (e' ▸ ho r ⟨h1, h2⟩)

/-- **Right of a contact after an excursion the real line is off the wall.** -/
theorem off_aft (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {t q : ℝ} (ht : t ∈ d.trueVisits s j) (_hq : 0 ≤ q) (hqt : q < t)
    (ho : ∀ r ∈ Ioo q t, (d.walls s).run r ∈ half) : ∃ δ > 0, ∀ y ∈ Ioo (d.reading s t) (d.reading s t + δ), realPt y ∉ (d.walls s).trace := by
  have hx := cell ht
  have hK : IsClosed ((d.walls s).run '' Icc 0 q) := (isCompact_Icc.image (run_cont _)).isClosed
  have hxK : realPt (d.reading s t) ∉ (d.walls s).run '' Icc 0 q := by
    rintro ⟨r, hr, e⟩
    rw [← visit_real ht] at e
    have := (h.root.walls s).2.1 ⟨hr.1, hr.2.trans (hqt.le.trans ht.1.2.le)⟩ ⟨ht.1.1.le, ht.1.2.le⟩ e
    linarith [hr.2]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt)) _ hxK
  refine ⟨min δ (j + d.foot - d.reading s t), lt_min hδ (by linarith [hx.2]), fun y hy hm => ?_⟩
  have h1 : y < d.reading s t + δ := hy.2.trans_le (by linarith [min_le_left δ (j + d.foot - d.reading s t)])
  have h2 : y < j + d.foot := hy.2.trans_le (by linarith [min_le_right δ (j + d.foot - d.reading s t)])
  obtain ⟨r, hr, e, e'⟩ := on_vis h hj hg ⟨hx.1.trans hy.1, h2⟩ hm
  rcases le_or_gt r q with h3 | h3
  · exact hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith⟩) ⟨r, ⟨hr.1.1.le, h3⟩, e'⟩
  rcases le_or_gt t r with h4 | h4
  · have := (anti h s hj).antitoneOn ht hr h4
    linarith [hy.1]
  · exact N7_3Fin.realPt_not_half y (e' ▸ ho r ⟨h3, h4⟩)

/-- The next contact after a time off the real line. -/
theorem next (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {t q c : ℝ} (ht : t ∈ d.trueVisits s j) (hc : 0 < c) (hcq : c ≤ q) (hqt : q ≤ t)
    (hw : ∀ r ∈ Icc c t, r ∈ d.trueVisits s j ∨ (d.walls s).run r ∈ half) (hq : q ∉ d.trueVisits s j) :
    ∃ b ∈ d.trueVisits s j, b ∈ Ioc q t ∧ ∀ r ∈ Ico q b, (d.walls s).run r ∈ half := by
  obtain ⟨b, hb, hm⟩ := ((isCompact_Icc (a := q) (b := t)).inter_right (cell_closed d s j)).exists_isLeast ⟨t, ⟨hqt, le_rfl⟩, vis_cell ht⟩
  have hv : ∀ r ∈ Icc q t, r ∈ (d.walls s).run ⁻¹' (realPt '' Icc ((j:ℝ) - 1) (j + d.foot)) → r ∈ d.trueVisits s j := fun r hr ⟨y, hy, e⟩ =>
    vis_of h hj hg ⟨by linarith [hr.1], hr.2.trans_lt ht.1.2⟩ hy e.symm
  have hbv := hv b hb.1 hb.2
  refine ⟨b, hbv, ⟨lt_of_le_of_ne hb.1.1 fun e => hq (e ▸ hbv), hb.1.2⟩, fun r hr => ?_⟩
  refine (hw r ⟨hcq.trans hr.1, hr.2.le.trans hb.1.2⟩).resolve_left fun hrv => ?_
  exact absurd (hm ⟨⟨hr.1, hr.2.le.trans hb.1.2⟩, vis_cell hrv⟩) (not_le.2 hr.2)

/-- **Rational points off the wall right of a contact and near it.** -/
theorem off_right (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {t : ℝ} (ht : t ∈ d.trueVisits s j) (hn : ∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j)
    {δ : ℝ} (hδ : 0 < δ) : ∃ y : ℚ, (y:ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) ∧ realPt y ∉ (d.walls s).trace := by
  obtain ⟨c₁, h1, h2⟩ := read_near ht (half_pos hδ)
  obtain ⟨c, hc, hc0, hw⟩ := window h hj hg ht
  obtain ⟨q, hq, hqv⟩ := hn (max c₁ c) (max_lt h1 hc)
  have hcq : c < q := (le_max_right _ _).trans_lt hq.1
  obtain ⟨b, hb, hbt, ho⟩ := next h hj hg ht hc0 hcq.le hq.2.le hw hqv
  obtain ⟨η, hη, hoff⟩ := off_aft h hj hg hb (hc0.trans hcq).le hbt.1 fun r hr => ho r ⟨hr.1.le, hr.2⟩
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show d.reading s b < d.reading s b + min η (δ/2) by linarith [lt_min hη (half_pos hδ)])
  have h3 := (anti h s hj).antitoneOn hb ht hbt.2
  have h4 := (abs_lt.1 (h2 b ⟨((le_max_left _ _).trans_lt hq.1).trans hbt.1, hbt.2⟩)).2
  exact ⟨y, ⟨h3.trans_lt hy1, by linarith [min_le_right η (δ/2)]⟩, hoff _ ⟨hy1, hy2.trans_le (by linarith [min_le_left η (δ/2)])⟩⟩

/-- **Excursions near an accumulation.** -/
theorem exc (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j) {t : ℝ} (ht : t ∈ d.trueVisits s j) (hn : ∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j)
    (hcl : t ∈ closure (d.trueVisits s j ∩ Iio t)) {c₀ : ℝ} (hc₀ : c₀ < t) :
    ∃ a b, c₀ < a ∧ a < b ∧ b < t ∧ a ∈ d.trueVisits s j ∧ b ∈ d.trueVisits s j ∧ ∀ r ∈ Ioo a b, (d.walls s).run r ∈ half := by
  obtain ⟨c, hc, hc0, hw⟩ := window h hj hg ht
  have acc : ∀ c < t, ∃ r ∈ Ioo c t, r ∈ d.trueVisits s j := fun c hc => by
    obtain ⟨r, hr, h1, h2⟩ := mem_closure_iff.1 hcl _ isOpen_Ioi (show t ∈ Ioi c from hc)
    exact ⟨r, ⟨hr, h2⟩, h1⟩
  obtain ⟨r₁, h1, hv1⟩ := acc (max c₀ c) (max_lt hc₀ hc)
  obtain ⟨q, hq, hqv⟩ := hn r₁ h1.2
  obtain ⟨r₂, h2, hv2⟩ := acc q hq.2
  have hcr : c < r₁ := (le_max_right _ _).trans_lt h1.1
  obtain ⟨b, hb, hbt, ho⟩ := next h hj hg hv2 hc0 (hcr.trans hq.1).le h2.1.le (fun r hr => hw r ⟨hr.1, hr.2.trans h2.2.le⟩) hqv
  obtain ⟨a, ha, hm⟩ := ((isCompact_Icc (a := r₁) (b := q)).inter_right (cell_closed d s j)).exists_isGreatest ⟨r₁, ⟨le_rfl, hq.1.le⟩, vis_cell hv1⟩
  obtain ⟨y, hy, e⟩ := ha.2
  have hav : a ∈ d.trueVisits s j := vis_of h hj hg ⟨(hc0.trans hcr).trans_le ha.1.1, (ha.1.2.trans_lt hq.2).trans ht.1.2⟩ hy e.symm
  refine ⟨a, b, ((le_max_left _ _).trans_lt h1.1).trans_le ha.1.1, ha.1.2.trans_lt hbt.1, hbt.2.trans_lt h2.2, hav, hb, fun r hr => ?_⟩
  rcases le_or_gt q r with h3 | h3
  · exact ho r ⟨h3, hr.2⟩
  · refine (hw r ⟨hcr.le.trans (ha.1.1.trans hr.1.le), h3.le.trans hq.2.le⟩).resolve_left fun hrv => ?_
    exact absurd (hm ⟨⟨ha.1.1.trans hr.1.le, h3.le⟩, vis_cell hrv⟩) (not_le.2 hr.1)

/-- **The wall does not run along the real line.** -/
theorem not_run (h : Fut p u d) (hj : 1 ≤ j) (hg : 0 < gap p s j)
    (hJ : ∀ t ∈ d.trueVisits s j, ∃ δ > 0, ∀ y : ℚ, (y:ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) → realPt y ∉ (d.walls s).trace →
      ∃ (D : Set Sph) (b : ℝ), t < b ∧ (∀ r ∈ Icc t b, (d.walls s).run r ∈ D) ∧ ∀ q : ℚ, q ≠ y → realPt q ∉ D)
    {t : ℝ} (ht : t ∈ d.trueVisits s j) : ∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hct, hcV⟩ := hcon
  set S : Set ℝ := {c | 0 ≤ c ∧ c < t ∧ ∀ r ∈ Ioo c t, r ∈ d.trueVisits s j} with hS
  have hSn : S.Nonempty := ⟨max c 0, le_max_right _ _, max_lt hct ht.1.1, fun r hr => hcV r ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩⟩
  have hSb : BddBelow S := ⟨0, fun c hc => hc.1⟩
  set c₀ := sInf S with hc₀
  have h0 : 0 ≤ c₀ := le_csInf hSn fun c hc => hc.1
  have h1 : c₀ < t := by obtain ⟨c, hc⟩ := hSn; exact (csInf_le hSb hc).trans_lt hc.2.1
  have hV : ∀ r ∈ Ioc c₀ t, r ∈ d.trueVisits s j := fun r hr => by
    rcases hr.2.eq_or_lt with e | hlt
    · rwa [e]
    · obtain ⟨c, hc, hcr⟩ := exists_lt_of_csInf_lt hSn hr.1
      exact hc.2.2 r ⟨hcr, hlt⟩
  have hcell : c₀ ∈ (d.walls s).run ⁻¹' (realPt '' Icc ((j:ℝ) - 1) (j + d.foot)) := by
    refine (cell_closed d s j).closure_subset_iff.2 (fun r hr => vis_cell (hV r hr)) ?_
    rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩
  obtain ⟨y, hy, e⟩ := hcell
  have h0' : 0 < c₀ := lt_of_le_of_ne h0 fun h2 => by
    rw [← h2, show (d.walls s).run 0 = pole from (h.root.walls s).1] at e
    exact OnePoint.coe_ne_infty _ e
  have hv0 : c₀ ∈ d.trueVisits s j := vis_of h hj hg ⟨h0', h1.trans ht.1.2⟩ hy e.symm
  have hn : ∀ c < c₀, ∃ q ∈ Ioo c c₀, q ∉ d.trueVisits s j := fun c hc => by
    by_contra hcon
    push Not at hcon
    obtain ⟨c', hc1, hc2⟩ := exists_between (max_lt hc h0')
    refine absurd (csInf_le hSb (show c' ∈ S from ⟨((le_max_right _ _).trans_lt hc1).le, hc2.trans h1, fun r hr => ?_⟩)) (not_le.2 hc2)
    rcases lt_trichotomy r c₀ with h3 | h3 | h3
    · exact hcon r ⟨((le_max_left _ _).trans_lt hc1).trans hr.1, h3⟩
    · rwa [h3]
    · exact hV r ⟨h3, hr.2.le⟩
  obtain ⟨δ, hδ, hD⟩ := hJ c₀ hv0
  obtain ⟨y', hy1, hy2⟩ := off_right h hj hg hv0 hn hδ
  obtain ⟨D, b, hb, hbD, hrat⟩ := hD y' hy1 hy2
  have h3 : c₀ < min b t := lt_min hb h1
  have hVm : ∀ r ∈ Icc c₀ (min b t), r ∈ d.trueVisits s j := fun r hr => by
    rcases hr.1.eq_or_lt with e | hlt
    · rwa [← e]
    · exact hV r ⟨hlt, hr.2.trans (min_le_right _ _)⟩
  have h4 := anti h s hj hv0 (hVm _ ⟨h3.le, le_rfl⟩) h3
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h4
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' h3.le (fun r hr => (read_cont (hVm r hr)).continuousWithinAt) ⟨hq1.le, hq2.le⟩
  refine hrat q (fun h5 => ?_) (e ▸ visit_real (hVm r hr) ▸ hbD r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
  rw [h5] at hq2
  linarith [hy1.1]

end IGBlueprint.Lib.N72_4Fin.Prb
