import IGBlueprint.Lib.N27_1CoverDeg
import IGBlueprint.Lib.N27_1CoverStop

/-! Node 27.1 (board draft, igc-c2): **a canonical cover catching every pre-exit stop, with no
angle condition.**

The canonical cover of `CoverExists` with word sets `CoverDeg.wordSetD` in place of
`wordSet ∩ farSet` (`coverC`) is valid (`coverC_valid`), and its event contains every regular,
continuous stop datum with tip in `V ∩ U` (`mem_eventC`):

* regularity gives `X(s) ∈ [0, 2π]` (`geometricTo`), so the datum is in the closed word set;
* for `X(s) ∈ (0, 2π)` this is `CoverExists.mem_event`, through the inclusion of the old event;
* for `X(s) ∈ {0, 2π}` the same rational template and target ball work. The mark sits at the
  tip, so the far-set height condition is not needed.

So every pre-exit stop of a generated, continuous ray lies in the event (`stops_mem_eventC`).
`CoverStop.AngleInterior` is no longer an input. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CoverDegExists

open CapSelect CoverWords CoverExists CoverDeg

/-- The force angle of a regular stop datum is in `[0, 2π]`. -/
theorem angle_mem_of_reg {x : ℝ × PlaneRay} (hreg : RadCap.Reg x)
    (hx : x.2 ∈ N20_0.planeCont) : angle x ∈ Icc 0 (2 * π) := by
  obtain ⟨e, hg, -, he⟩ := hreg
  rw [angle_eq hx, he, StopAgree.absolute_X_of_le le_rfl]
  exact ((hg x.1).2.2.2 x.1 le_rfl).1

/-- **The canonical cover with the closed word sets.** -/
def coverC (N : Nest) (V U : Window) (R : ℝ) (φ : ℕ → Idx) (KO KM : Set ℂ) : Cover where
  T i := tmpl N R (φ i)
  CV i := target V U (φ i)
  CU i := target V U (φ i)
  KO := KO
  KM := KM
  G i := wordSetD N (tmpl N R (φ i))

theorem coverC_valid {N : Nest} {V U : Window} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R)) (φ : ℕ → Idx)
    {KO KM : Set ℂ} (hkoC : KO.Countable) (hkmC : KM.Countable)
    (hko : KO ⊆ closure (points N.outer.inside))
    (hkod : closure (points N.outer.inside) ⊆ closure KO)
    (hkm : KM ⊆ points N.middle.inside) (hkmd : points N.middle.inside ⊆ closure KM) :
    (coverC N V U R φ KO KM).Valid N V U :=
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
    gm := fun i => measurableSet_wordSetD N _ }

/-- The old canonical event lies in the new one. -/
theorem event_subset (N : Nest) (V U : Window) (R : ℝ) (φ : ℕ → Idx) (KO KM : Set ℂ)
    (Gc : Curve × ℂ → Sph) (ρ : ℝ) :
    (cover N V U R φ KO KM).event Gc ρ ⊆ (coverC N V U R φ KO KM).event Gc ρ := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨i, ⟨hi.1, wordSet_far_subset N _ hi.2⟩⟩

/-- **Cover-event membership** of a regular, continuous stop datum with tip in `V ∩ U`. -/
theorem mem_eventC {N : Nest} {V U : Window} {R : ℝ} (hR : 0 < R)
    (hNo : closure (points N.outer.inside) ⊆ closedBall 0 (3 * R))
    (hH : ∀ d ∈ closure (points N.outer.inside), 0 ≤ d.im)
    (hmo : points N.middle.inside ⊆ closure (points N.outer.inside))
    {φ : ℕ → Idx} (hφ : Function.Surjective φ) {KO KM : Set ℂ}
    (hko : KO ⊆ closure (points N.outer.inside)) (hkm : KM ⊆ points N.middle.inside)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ)
    (hW : IsOpen (points V ∩ points U)) {x : ℝ × PlaneRay} (hreg : RadCap.Reg x)
    (hx : x.2 ∈ N20_0.planeCont) (htip : x.2.η x.1 ∈ points V ∩ points U) :
    x ∈ (coverC N V U R φ KO KM).event Gc ρ := by
  have hang := angle_mem_of_reg hreg hx
  by_cases hI : angle x ∈ Ioo 0 (2 * π)
  · exact event_subset N V U R φ KO KM Gc ρ
      (mem_event hR hNo hH hmo hφ hko hkm hGc ρ hW hreg hx htip hI)
  have hdeg : angle x = 0 ∨ angle x = 2 * π := by
    by_contra h
    push_neg at h
    exact hI ⟨lt_of_le_of_ne hang.1 (Ne.symm h.1), lt_of_le_of_ne hang.2 h.2⟩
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
  -- the template height: small and fine enough for the tests
  obtain ⟨b, hb⟩ := exists_rat_gt (max (8 * R) (6 * R / δ))
  have hb8 : 8 * R < b := lt_of_le_of_lt (le_max_left _ _) hb
  have hbδ : 6 * R / δ < b := lt_of_le_of_lt (le_max_right _ _) hb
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
      {x | x.2 ∈ N20_0.planeCont} ∩ wordSetD N (tmpl N R (φ i))
  rw [hT, hC]
  refine ⟨⟨⟨?_, ?_⟩, hx⟩, ⟨hx, hang, ha, fun h => sgnX_neg hR (not_lt.2 h.le),
    fun h => sgnX_pos hR h, fun h => ?_, ?_⟩, Or.inr hdeg⟩
  · exact CoverGeom.mem_test_of_near hGc hz' hKO hOC hreg hx hδt hsm
  · exact CoverGeom.mem_test_of_near hGc hz' hKM hOC hreg hx hδt hsm
  · have h2 := abs_sgnX hR (decide (angle x < 2 * Complex.arg (qpt a b)))
    have h3 : |CoverWords.loc (qpt a b) (2 * π - angle x)| = 7 / 4 * R := by
      rw [← h2]
      exact congrArg abs h
    rw [loc_deg (qpt a b) hdeg, abs_zero] at h3
    linarith
  · show |sgnX R (decide (angle x < 2 * Complex.arg (qpt a b)))| ∈ Ioo (3 * R / 2) (2 * R)
    rw [abs_sgnX hR]
    exact ⟨by linarith, by linarith⟩

/-- **A valid cover with the closed word sets catching every regular stop datum in the
windows.** -/
theorem exists_coverC {N : Nest} (hN : N.valid) (V U : Window) :
    ∃ cv : Cover, cv.Valid N V U ∧ (∀ i, cv.G i = wordSetD N (cv.T i)) ∧
      ∀ {Gc : Curve × ℂ → Sph}, FieldRead.PrefixChartRead Gc → ∀ (ρ : ℝ) (x : ℝ × PlaneRay),
        RadCap.Reg x → x.2 ∈ N20_0.planeCont → x.2.η x.1 ∈ points V ∩ points U →
        x ∈ cv.event Gc ρ := by
  obtain ⟨R, hR, hNo⟩ := CoverNest.exists_cap_scale hN.2.2.1
  have hH := CoverNest.closure_im_nonneg hN.2.2.1
  have hmo := CoverNest.middle_subset_closure_outer hN
  obtain ⟨φ, hφ⟩ := exists_surjective_nat Idx
  obtain ⟨KO, hkoC, hko, hkod⟩ :=
    TopologicalSpace.exists_countable_dense_subset (closure (points N.outer.inside))
  obtain ⟨KM, hkmC, hkm, hkmd⟩ :=
    TopologicalSpace.exists_countable_dense_subset (points N.middle.inside)
  exact ⟨coverC N V U R φ KO KM, coverC_valid hR hNo φ hkoC hkmC hko hkod hkm hkmd,
    fun _ => rfl, fun hGc ρ x hreg hx htip =>
      mem_eventC hR hNo hH hmo hφ hko hkm hGc ρ (V.isOpen.inter U.isOpen) hreg hx htip⟩

/-- The cover property with no angle condition. -/
abbrev CatchesC (cv : CapSelect.Cover) (V U : Window) : Prop :=
  ∀ {Gc : Curve × ℂ → Sph}, FieldRead.PrefixChartRead Gc → ∀ (ρ : ℝ) (x : ℝ × PlaneRay),
    RadCap.Reg x → x.2 ∈ N20_0.planeCont → x.2.η x.1 ∈ points V ∩ points U →
    x ∈ cv.event Gc ρ

/-- **Every pre-exit frozen state lies in the cover event.** -/
theorem frz_mem_eventC {V U : Window} {cv : CapSelect.Cover} (hcv : CatchesC cv V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ) (hVU : exitWindow V U)
    {a : PlaneRay} (hg : a.generated) (hc : a ∈ N20_0.planeCont) {s : ℝ}
    (hs : s < a.exitTime V) :
    (s, a.absolute s) ∈ cv.event Gc ρ := by
  have hcs : a.absolute s ∈ N20_0.planeCont := absolute_mem_planeCont hc s
  refine hcv hGc ρ _ ⟨a, hg, hc, rfl⟩ hcs ?_
  have h := ExitChainStep.eta_mem_of_lt_exitTime hg hVU.1 hs
  show (a.absolute s).η s ∈ points V ∩ points U
  rw [StopAgree.absolute_eta_of_le le_rfl]
  exact ⟨h, hVU.2.2.2 (subset_closure h)⟩

/-- **Every pre-exit stop of a generated, continuous ray is in the cover event**, with no angle
condition. -/
theorem stops_mem_eventC {V U : Window} {cv : CapSelect.Cover} (hcv : CatchesC cv V U)
    {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) (ρ : ℝ) (hVU : exitWindow V U)
    {σ : ℕ → PlaneRay → ℝ} {a : PlaneRay} (hg : a.generated) (hc : a ∈ N20_0.planeCont)
    (n : ℕ) (hs : σ n a < a.exitTime V) :
    RadStop.frz (σ n) a ∈ cv.event Gc ρ :=
  frz_mem_eventC hcv hGc ρ hVU hg hc hs

/-- The closed canonical cover catches, for any valid nest. -/
theorem exists_catching_coverC {N : Nest} (hN : N.valid) (V U : Window) :
    ∃ cv : CapSelect.Cover, cv.Valid N V U ∧ (∀ i, cv.G i = wordSetD N (cv.T i)) ∧
      CatchesC cv V U :=
  exists_coverC hN V U

end CoverDegExists

end IGBlueprint.Lib.N27_1
