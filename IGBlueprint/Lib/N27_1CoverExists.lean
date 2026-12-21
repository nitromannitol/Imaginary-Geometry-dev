import IGBlueprint.Lib.N27_1CoverGeom

/-! Node 27.1 (board draft, igc-c2): **a canonical cover whose event contains every regular stop
datum with tip inside the windows.**

Templates and targets are enumerated by rational data `Idx`: the template centre `a + b i`, the
sign of the mark position, and a closed target ball with rational centre and radius. The cap scale
`R` is fixed by the nest. A template that is not small is replaced by a fixed small one, and a ball
that leaves `V ∩ U` by `∅`. So the cover is valid (`cover_valid`), and its word sets are exactly
`wordSet ∩ farSet` (`hG` of `DatumFiber`).

`mem_event`: if the stop datum is regular, continuous, has its tip in `V ∩ U` and has its angle in
`(0, 2π)`, it lies in the cover event. Choose a rational ball around the tip inside `V ∩ U`, and the
tip continuity modulus `δ` (`CoverGeom.exists_delta_tip`). Then choose the template high enough:
`Im z > 8R` (small), `6R / Im z < δ` (the chart tests, `CoverGeom.mem_test_of_near`), and
`Im z · sin (g/2)` beyond the outer flat and `2R` (location and far-set, `CoverGeom.le_abs_loc`).
Take `Re z ∈ {0, 1}` off the pivot, and the mark sign from the side of the pivot.

So **cover-event membership at a stop reduces to "tip in `V ∩ U` and angle in `(0, 2π)`"**, plus
regularity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverExists

open CapSelect CoverWords

/-- Rational template and target data. -/
abbrev Idx := (ℚ × ℚ × Bool) × (ℚ × ℚ × ℚ)

/-- The point with rational coordinates `(a, b)`. -/
def qpt (a b : ℚ) : ℂ := ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I

theorem qpt_re (a b : ℚ) : (qpt a b).re = a := by simp [qpt]

theorem qpt_im (a b : ℚ) : (qpt a b).im = b := by simp [qpt]

/-- The signed mark position at cap scale `R`. -/
def sgnX (R : ℝ) (s : Bool) : ℝ := cond s (7 / 4 * R) (-(7 / 4 * R))

theorem abs_sgnX {R : ℝ} (hR : 0 < R) (s : Bool) : |sgnX R s| = 7 / 4 * R := by
  cases s
  · show |-(7 / 4 * R)| = 7 / 4 * R
    rw [abs_neg, abs_of_pos (by linarith)]
  · show |7 / 4 * R| = 7 / 4 * R
    rw [abs_of_pos (by linarith)]

theorem sgnX_pos {R : ℝ} (hR : 0 < R) {p : Prop} [Decidable p] (h : p) :
    0 < sgnX R (decide p) := by
  rw [decide_eq_true h]
  show 0 < 7 / 4 * R
  linarith

theorem sgnX_neg {R : ℝ} (hR : 0 < R) {p : Prop} [Decidable p] (h : ¬ p) :
    sgnX R (decide p) < 0 := by
  rw [decide_eq_false h]
  show -(7 / 4 * R) < 0
  linarith

/-- The raw template of an index at cap scale `R`. -/
def rawT (R : ℝ) (j : Idx) : CapOpening.Template := ⟨qpt j.1.1 j.1.2.1, R, sgnX R j.1.2.2⟩

/-- The default template. -/
def defT (R : ℝ) : CapOpening.Template := ⟨((9 * R : ℝ) : ℂ) * Complex.I, R, 7 / 4 * R⟩

open Classical in
/-- The template of an index: the raw one when small, else the default. -/
def tmpl (N : Nest) (R : ℝ) (j : Idx) : CapOpening.Template :=
  if CapOpening.Small N (rawT R j) then rawT R j else defT R

open Classical in
/-- The target of an index: its rational closed ball when inside both windows, else `∅`. -/
def target (V U : Window) (j : Idx) : Set ℂ :=
  if closedBall (qpt j.2.1 j.2.2.1) (j.2.2.2 : ℝ) ⊆ points V ∩ points U then
    closedBall (qpt j.2.1 j.2.2.1) (j.2.2.2 : ℝ) else ∅

/-- **The canonical cover**, enumerated by `φ`, with countable dense cap subsets `KO`, `KM`. -/
def cover (N : Nest) (V U : Window) (R : ℝ) (φ : ℕ → Idx) (KO KM : Set ℂ) : Cover where
  T i := tmpl N R (φ i)
  CV i := target V U (φ i)
  CU i := target V U (φ i)
  KO := KO
  KM := KM
  G i := wordSet (tmpl N R (φ i)) ∩ CapChainBare.farSet N (tmpl N R (φ i))

theorem small_defT {N : Nest} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R)) :
    CapOpening.Small N (defT R) := by
  refine ⟨hR, ?_, hNo⟩
  show 8 * R < (((9 * R : ℝ) : ℂ) * Complex.I).im
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith

theorem small_tmpl {N : Nest} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R)) (j : Idx) :
    CapOpening.Small N (tmpl N R j) := by
  unfold tmpl
  split_ifs with h
  · exact h
  · exact small_defT hR hNo

theorem isCompact_target (V U : Window) (j : Idx) : IsCompact (target V U j) := by
  unfold target
  split_ifs
  · exact isCompact_closedBall _ _
  · exact isCompact_empty

theorem target_subset (V U : Window) (j : Idx) : target V U j ⊆ points V ∩ points U := by
  unfold target
  split_ifs with h
  · exact h
  · exact empty_subset _

/-- **The canonical cover is valid.** -/
theorem cover_valid {N : Nest} {V U : Window} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R)) (φ : ℕ → Idx)
    {KO KM : Set ℂ} (hkoC : KO.Countable) (hkmC : KM.Countable)
    (hko : KO ⊆ closure (points N.outer.inside))
    (hkod : closure (points N.outer.inside) ⊆ closure KO)
    (hkm : KM ⊆ points N.middle.inside) (hkmd : points N.middle.inside ⊆ closure KM) :
    (cover N V U R φ KO KM).Valid N V U :=
  { small := fun i => small_tmpl hR hNo (φ i)
    cv := fun i => isCompact_target V U (φ i)
    cu := fun i => isCompact_target V U (φ i)
    cvV := fun i => (target_subset V U (φ i)).trans inter_subset_left
    cuU := fun i => (target_subset V U (φ i)).trans inter_subset_right
    koC := hkoC
    kmC := hkmC
    ko := hko
    kod := hkod
    km := hkm
    kmd := hkmd
    gm := fun i => (measurableSet_wordSet _).inter (CapChainBare.measurableSet_farSet N _) }

/-- One of the real parts `0`, `1` puts the template centre off the pivot. -/
theorem exists_off_pivot {b : ℚ} (hb : (0 : ℝ) < b) (θ : ℝ) :
    ∃ a : ℚ, θ ≠ 2 * Complex.arg (qpt a b) := by
  by_cases h0 : θ = 2 * Complex.arg (qpt 0 b)
  · refine ⟨1, fun h1 => ?_⟩
    have ha0 : Complex.arg (qpt 0 b) = π / 2 :=
      Complex.arg_eq_pi_div_two_iff.2 ⟨by rw [qpt_re, Rat.cast_zero], by rw [qpt_im]; exact hb⟩
    have ha1 : Complex.arg (qpt 1 b) = π / 2 := by linarith
    have h := (Complex.arg_eq_pi_div_two_iff.1 ha1).1
    rw [qpt_re, Rat.cast_one] at h
    exact one_ne_zero h
  · exact ⟨0, h0⟩

/-- **Cover-event membership** of a regular stop datum with tip in `V ∩ U` and angle in
`(0, 2π)`. -/
theorem mem_event {N : Nest} {V U : Window} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R))
    (hH : ∀ d ∈ closure (points N.outer.inside), 0 ≤ d.im)
    (hmo : points N.middle.inside ⊆ closure (points N.outer.inside))
    {φ : ℕ → Idx} (hφ : Function.Surjective φ) {KO KM : Set ℂ}
    (hko : KO ⊆ closure (points N.outer.inside)) (hkm : KM ⊆ points N.middle.inside)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ)
    (hW : IsOpen (points V ∩ points U)) {x : ℝ × PlaneRay} (hreg : RadCap.Reg x)
    (hx : x.2 ∈ N20_0.planeCont) (htip : x.2.η x.1 ∈ points V ∩ points U)
    (hang : angle x ∈ Ioo 0 (2 * π)) :
    x ∈ (cover N V U R φ KO KM).event Gc ρ := by
  -- the target ball around the tip
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW _ htip
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨c1, hc1a, hc1b⟩ := exists_rat_btwn
    (show (x.2.η x.1).re - r / 4 < (x.2.η x.1).re + r / 4 by linarith)
  obtain ⟨c2, hc2a, hc2b⟩ := exists_rat_btwn
    (show (x.2.η x.1).im - r / 4 < (x.2.η x.1).im + r / 4 by linarith)
  have hctr : ‖qpt c1 c2 - x.2.η x.1‖ < r / 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (qpt c1 c2 - x.2.η x.1)
    rw [Complex.sub_re, Complex.sub_im, qpt_re, qpt_im] at h
    have h1 : |(c1 : ℝ) - (x.2.η x.1).re| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have h2 : |(c2 : ℝ) - (x.2.η x.1).im| < r / 4 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    linarith
  have hctr' : ‖x.2.η x.1 - qpt c1 c2‖ < r / 2 := by rwa [norm_sub_rev]
  have hballW : closedBall (qpt c1 c2) (r : ℝ) ⊆ points V ∩ points U := by
    intro v hv
    apply hεW
    rw [mem_closedBall, dist_eq_norm] at hv
    rw [mem_ball, dist_eq_norm]
    calc ‖v - x.2.η x.1‖ = ‖(v - qpt c1 c2) + (qpt c1 c2 - x.2.η x.1)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖v - qpt c1 c2‖ + ‖qpt c1 c2 - x.2.η x.1‖ := norm_add_le _ _
      _ < ε := by linarith
  have hOC : ball (x.2.η x.1) ((r : ℝ) / 2) ⊆ closedBall (qpt c1 c2) (r : ℝ) := by
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv
    rw [mem_closedBall, dist_eq_norm]
    calc ‖v - qpt c1 c2‖ = ‖(v - x.2.η x.1) + (x.2.η x.1 - qpt c1 c2)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖v - x.2.η x.1‖ + ‖x.2.η x.1 - qpt c1 c2‖ := norm_add_le _ _
      _ ≤ r := by linarith
  -- the tip continuity modulus
  obtain ⟨δ, hδ, hδt⟩ := CoverGeom.exists_delta_tip hreg ρ isOpen_ball
    (mem_ball_self (show (0 : ℝ) < r / 2 by linarith))
  -- the template height
  have hg0 : 0 < 2 * π - angle x := by linarith [hang.2]
  have hg1 : 2 * π - angle x < 2 * π := by linarith [hang.1]
  have hsin : 0 < Real.sin ((2 * π - angle x) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨b, hb⟩ := exists_rat_gt (max (8 * R) (max (6 * R / δ)
    ((2 * R + |N.outer.l| + |N.outer.r|) / Real.sin ((2 * π - angle x) / 2))))
  have hb8 : 8 * R < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hbδ : 6 * R / δ < b :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hb
  have hbL : (2 * R + |N.outer.l| + |N.outer.r|) / Real.sin ((2 * π - angle x) / 2) < b :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨a, ha⟩ := exists_off_pivot hb0 (angle x)
  have hzim : (qpt a b).im = b := qpt_im a b
  have hzpos : 0 < (qpt a b).im := by rw [hzim]; exact hb0
  -- the index
  obtain ⟨i, hi⟩ := hφ ((a, b, decide (angle x < 2 * Complex.arg (qpt a b))), (c1, c2, r))
  have hsmall : CapOpening.Small N
      (rawT R ((a, b, decide (angle x < 2 * Complex.arg (qpt a b))), (c1, c2, r))) :=
    ⟨hR, by show 8 * R < (qpt a b).im; rw [hzim]; exact hb8, hNo⟩
  have hT : tmpl N R (φ i) =
      rawT R ((a, b, decide (angle x < 2 * Complex.arg (qpt a b))), (c1, c2, r)) := by
    rw [hi]
    exact if_pos hsmall
  have hC : target V U (φ i) = closedBall (qpt c1 c2) (r : ℝ) := by
    rw [hi]
    exact if_pos hballW
  -- location bounds
  have hsin0 := CoverGeom.sin_ne_zero_of_pivot hzpos hang.1 hang.2 ha
  have hloc := CoverGeom.le_abs_loc hzpos hg0 hg1 hsin0
  rw [hzim] at hloc
  have hbig : 2 * R + |N.outer.l| + |N.outer.r| <
      |CoverWords.loc (qpt a b) (2 * π - angle x)| := by
    rw [div_lt_iff₀ hsin] at hbL
    linarith
  have hl0 := abs_nonneg N.outer.l
  have hr0' := abs_nonneg N.outer.r
  have hKO : ∀ d ∈ KO, 0 ≤ d.im ∧ ‖d‖ ≤ 3 * R := fun d hd => by
    refine ⟨hH d (hko hd), ?_⟩
    have h := hNo (hko hd)
    rwa [mem_closedBall, dist_zero_right] at h
  have hKM : ∀ d ∈ KM, 0 ≤ d.im ∧ ‖d‖ ≤ 3 * R := fun d hd => by
    refine ⟨hH d (hmo (hkm hd)), ?_⟩
    have h := hNo (hmo (hkm hd))
    rwa [mem_closedBall, dist_zero_right] at h
  have hsm : 2 * (3 * R) /
      (rawT R ((a, b, decide (angle x < 2 * Complex.arg (qpt a b))), (c1, c2, r))).z.im < δ := by
    show 2 * (3 * R) / (qpt a b).im < δ
    rw [hzim, div_lt_iff₀ hb0]
    rw [div_lt_iff₀ hδ] at hbδ
    linarith
  have hz' : 0 < (rawT R ((a, b, decide (angle x < 2 * Complex.arg (qpt a b))),
      (c1, c2, r))).z.im := hzpos
  -- membership
  refine mem_iUnion.2 ⟨i, ?_⟩
  show x ∈ CapSelect.test Gc ρ (tmpl N R (φ i)) KO (target V U (φ i)) ∩
      CapSelect.test Gc ρ (tmpl N R (φ i)) KM (target V U (φ i)) ∩
      {x | x.2 ∈ N20_0.planeCont} ∩
      (wordSet (tmpl N R (φ i)) ∩ CapChainBare.farSet N (tmpl N R (φ i)))
  rw [hT, hC]
  refine ⟨⟨⟨?_, ?_⟩, hx⟩, ?_, ?_⟩
  · exact CoverGeom.mem_test_of_near hGc hz' hKO hOC hreg hx hδt hsm
  · exact CoverGeom.mem_test_of_near hGc hz' hKM hOC hreg hx hδt hsm
  · refine ⟨hx, hang, ha, fun h => sgnX_neg hR (not_lt.2 h.le), fun h => sgnX_pos hR h,
      fun h => ?_, ?_⟩
    · have h2 := abs_sgnX hR (decide (angle x < 2 * Complex.arg (qpt a b)))
      have h3 : |CoverWords.loc (qpt a b) (2 * π - angle x)| = 7 / 4 * R := by
        rw [← h2]
        exact congrArg abs h
      linarith
    · show |sgnX R (decide (angle x < 2 * Complex.arg (qpt a b)))| ∈ Ioo (3 * R / 2) (2 * R)
      rw [abs_sgnX hR]
      exact ⟨by linarith, by linarith⟩
  · show CoverWords.loc (qpt a b) (2 * π - angle x) ∉ Ioo N.outer.l N.outer.r
    rintro ⟨h1, h2⟩
    have h3 : |CoverWords.loc (qpt a b) (2 * π - angle x)| < |N.outer.l| + |N.outer.r| :=
      abs_lt.2 ⟨by linarith [neg_abs_le N.outer.l], by linarith [le_abs_self N.outer.r]⟩
    linarith

/-- **Existence of a valid cover catching every good stop datum.** -/
theorem exists_cover {N : Nest} {V U : Window} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R))
    (hH : ∀ d ∈ closure (points N.outer.inside), 0 ≤ d.im)
    (hmo : points N.middle.inside ⊆ closure (points N.outer.inside))
    (hW : IsOpen (points V ∩ points U)) :
    ∃ cv : Cover, cv.Valid N V U ∧
      (∀ i, cv.G i = wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i)) ∧
      ∀ {Gc : Curve × ℂ → Sph}, FieldRead.PrefixChartRead Gc → ∀ (ρ : ℝ) (x : ℝ × PlaneRay),
        RadCap.Reg x → x.2 ∈ N20_0.planeCont → x.2.η x.1 ∈ points V ∩ points U →
        angle x ∈ Ioo 0 (2 * π) → x ∈ cv.event Gc ρ := by
  obtain ⟨φ, hφ⟩ := exists_surjective_nat Idx
  obtain ⟨KO, hkoC, hko, hkod⟩ :=
    TopologicalSpace.exists_countable_dense_subset (closure (points N.outer.inside))
  obtain ⟨KM, hkmC, hkm, hkmd⟩ :=
    TopologicalSpace.exists_countable_dense_subset (points N.middle.inside)
  exact ⟨cover N V U R φ KO KM, cover_valid hR hNo φ hkoC hkmC hko hkod hkm hkmd,
    fun _ => rfl, fun hGc ρ x hreg hx htip hang =>
      mem_event hR hNo hH hmo hφ hko hkm hGc ρ hW hreg hx htip hang⟩

end CoverExists

end IGBlueprint.Lib.N27_1
