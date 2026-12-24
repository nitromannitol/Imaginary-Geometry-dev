import IGBlueprint.Lib.N80_5FinMlfCnv
import IGBlueprint.Lib.N21_2FinTime
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Node 80.5, `MeanLimitF`: the exterior means at times which decrease to `t`

`mean_lim`: if the times decrease to `t` and the gaps converge to the gap at `t`, the exterior means converge uniformly on compact subsets of the
exterior at `t`. The gap needs no continuity elsewhere.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N80_5FinMlf

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A continuous function with given values along a sequence which tends to `t`. -/
theorem exists_cont {X : ℝ → ℝ} {t : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 t))
    (hX : Tendsto (fun n => X (u n)) atTop (𝓝 (X t))) :
    ∃ Y : ℝ → ℝ, Continuous Y ∧ Y t = X t ∧ ∀ n, Y (u n) = X (u n) := by
  set S : Set ℝ := insert t (range u) with hS
  have hSc : IsClosed S := hu.isCompact_insert_range.isClosed
  have hc : ContinuousOn X S := by
    intro s hs
    by_cases hst : s = t
    · subst hst
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hX ε hε)
      have hfin : (u '' (Iio n0) \ {s}).Finite := ((finite_Iio n0).image u).subset sdiff_subset
      have hnb : (u '' (Iio n0) \ {s})ᶜ ∈ 𝓝 s := hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, self_mem_nhdsWithin] with w hw hwS
      rcases hwS with rfl | ⟨n, rfl⟩
      · simpa using hε
      · by_cases h : n0 ≤ n
        · exact hn0 n h
        · by_cases h2 : u n = s
          · rw [h2]; simpa using hε
          · exact absurd ⟨⟨n, not_le.1 h, rfl⟩, h2⟩ hw
    · -- the other points are isolated
      set d := |s - t| / 2 with hd
      have hd0 : 0 < d := by have := abs_pos.2 (sub_ne_zero.2 hst); positivity
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hu d hd0)
      have hfin : (u '' (Iio n0) \ {s}).Finite := ((finite_Iio n0).image u).subset sdiff_subset
      have hnb : (u '' (Iio n0) \ {s})ᶜ ∈ 𝓝 s := hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      refine (continuousWithinAt_const (b := X s)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnb, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hd0),
        self_mem_nhdsWithin] with w hw hwb hwS
      have hw2 : ¬ dist w t < d := fun h => by
        have h1 := dist_triangle s w t
        rw [mem_ball, dist_comm] at hwb
        rw [Real.dist_eq s t] at h1
        rw [hd] at h hwb
        linarith
      rcases hwS with rfl | ⟨n, rfl⟩
      · exact absurd (by simpa using hd0) hw2
      · by_cases h2 : u n = s
        · rw [h2]
        · by_cases h : n0 ≤ n
          · exact absurd (hn0 n h) hw2
          · exact absurd ⟨⟨n, not_le.1 h, rfl⟩, h2⟩ hw
  obtain ⟨Y, hY⟩ := ContinuousMap.exists_restrict_eq hSc ⟨S.domRestrict X, continuousOn_iff_continuous_domRestrict.1 hc⟩
  have hY' : ∀ s ∈ S, Y s = X s := fun s hs => congrArg (fun f : C(S, ℝ) => f ⟨s, hs⟩) hY
  exact ⟨Y, Y.continuous, hY' t (mem_insert _ _), fun n => hY' _ (mem_insert_of_mem _ ⟨n, rfl⟩)⟩

/-- A nonnegative test of mass one in a small ball. -/
theorem exists_mollifier (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : Test (win (ball z δ)), (∀ w, 0 ≤ φ w) ∧ ∫ w, φ w = 1 ∧ ∀ w ∉ ball z δ, φ w = 0 := by
  let b : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hs : tsupport (b.normed volume) = closedBall z (δ / 2) := b.tsupport_normed_eq
  have hsub : closedBall z (δ / 2) ⊆ ball z δ := closedBall_subset_ball (by linarith)
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩, fun w => b.nonneg_normed w,
    b.integral_normed, fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (hsub (hs ▸ h))⟩
  rw [hs]
  exact hsub.trans (subset_of_eq isOpen_ball.interior_eq.symm)

theorem mean_lim_cont {e : PlaneRay} (he : e.generated) (hX : Continuous e.X) {p : Seed} (hq : 0 < p.q) {t : ℝ} {u : ℕ → ℝ}
    (htu : ∀ n, t ≤ u n) (hu : Tendsto u atTop (𝓝 t)) {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ e.exterior t) :
    TendstoUniformlyOn (fun n => e.extMean p (u n)) (e.extMean p t) atTop C := by
  obtain ⟨r, hr, hrΩ⟩ := hC.exists_cthickening_subset_open (N21_2Fin.isOpen_exterior he t) hCt
  -- one later time at which the neighbourhood is still in the exterior
  have h1n : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  obtain ⟨n1, hn1⟩ := (Root80_5.domain_exhaust he (fun n : ℕ => le_add_of_nonneg_right (by positivity)) h1n (hC.cthickening (r := r)) hrΩ).exists
  set T : ℝ≥0 := ⟨1 / ((n1 : ℝ) + 1), by positivity⟩ with hT
  have hT0 : 0 < (T : ℝ) := by show 0 < 1 / ((n1 : ℝ) + 1); positivity
  have hext : ∀ s ∈ Icc t (t + T), cthickening r C ⊆ e.exterior s := fun s hs =>
    (show cthickening r C ⊆ e.exterior (t + T) from hn1).trans (N21_2Fin.exterior_anti e hs.2)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  set L := N21_2Fin.lipA p / r with hL
  have hL0 : 0 ≤ L := div_nonneg (N21_2Fin.lipA_nonneg p) hr.le
  set δ := min (r / 4) (ε / (8 * (L + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hLδ : L * (2 * δ) ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * (L + 1)) := min_le_right _ _
    have h2 : (L + 1) * (2 * δ) ≤ ε / 4 := by
      calc (L + 1) * (2 * δ) ≤ (L + 1) * (2 * (ε / (8 * (L + 1)))) := by gcongr
        _ = ε / 4 := by field_simp; ring
    nlinarith
  obtain ⟨F, hFC, hF⟩ := hC.elim_nhds_subcover (fun z => ball z δ) fun z _ => ball_mem_nhds z hδ0
  choose φ hφ0 hφ1 hφs using fun z : ℂ => exists_mollifier z hδ0
  have hpts : ∀ z : ℂ, points (win (ball z δ)) = ball z δ := fun z => isOpen_ball.interior_eq
  have hbr : ∀ z ∈ C, ball z r ⊆ cthickening r C := fun z hz =>
    (ball_subset_thickening hz r).trans (thickening_subset_cthickening r C)
  have hbδ : ∀ z : ℂ, ball z δ ⊆ ball z (r / 2) := fun z => ball_subset_ball (by linarith)
  -- the value and the tested value are close
  have hclose : ∀ s ∈ Icc t (t + T), ∀ z ∈ C, ∀ w ∈ ball z δ,
      |e.extMean p s w - ∫ y, e.extMean p s y * φ z y| ≤ ε / 4 := by
    intro s hs z hz w hw
    have hbs : ball z r ⊆ e.exterior s := (hbr z hz).trans (hext s hs)
    have hφt : tsupport (φ z) ⊆ ball z δ := (φ z).tsupport_subset.trans (subset_of_eq (hpts z))
    have hi : Integrable fun y => e.extMean p s y * φ z y :=
      int_mul (N21_2Fin.isOpen_exterior he s) (harm_cont (N21_2Fin.extMean_harmonic he p s)) (φ z)
        (hφt.trans ((hbδ z).trans ((ball_subset_ball (by linarith)).trans hbs)))
    have hφi : Integrable (φ z) := (φ z).continuous.integrable_of_hasCompactSupport (φ z).hasCompactSupport
    have e1 : e.extMean p s w - ∫ y, e.extMean p s y * φ z y = ∫ y, (e.extMean p s w - e.extMean p s y) * φ z y := by
      simp only [sub_mul]
      rw [integral_sub (hφi.const_mul _) hi, integral_const_mul, hφ1, mul_one]
    rw [e1]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y, |(e.extMean p s w - e.extMean p s y) * φ z y| ≤ ∫ y, ε / 4 * φ z y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (hφi.const_mul _)
            (Eventually.of_forall fun y => ?_)
          show |(e.extMean p s w - e.extMean p s y) * φ z y| ≤ ε / 4 * φ z y
          rw [abs_mul, abs_of_nonneg (hφ0 z y)]
          by_cases hy : y ∈ ball z δ
          · refine mul_le_mul_of_nonneg_right ?_ (hφ0 z y)
            refine (N21_2Fin.extMean_lip he p hr hbs (hbδ z hw) (hbδ z hy)).trans (le_trans ?_ hLδ)
            refine mul_le_mul_of_nonneg_left ?_ hL0
            rw [← dist_eq_norm]
            have h3 := dist_triangle_right w y z
            rw [mem_ball] at hw hy
            linarith
          · rw [hφs z y hy, mul_zero, mul_zero]
      _ = ε / 4 := by rw [integral_const_mul, hφ1, mul_one]
  have htest : ∀ z ∈ F, ∀ᶠ n in atTop,
      |(∫ y, e.extMean p (u n) y * φ z y) - ∫ y, e.extMean p t y * φ z y| < ε / 4 := by
    intro z hz
    have hzC := hFC z hz
    have hc := N21_2Fin.tested_cont he hX hq t T (W := win (ball z δ))
      (by rw [hpts]; exact ((hbδ z).trans ((ball_subset_ball (by linarith)).trans (hbr z hzC))).trans
            (hext _ ⟨by linarith, le_rfl⟩)) (φ z)
    have h2 : Tendsto u atTop (𝓝[Icc t (t + T)] t) := tendsto_nhdsWithin_iff.2 ⟨hu, by
      filter_upwards [hu.eventually (gt_mem_nhds (show t < t + T by linarith))] with n hn using ⟨htu n, hn.le⟩⟩
    have h3 := (hc t ⟨le_rfl, by linarith⟩).tendsto.comp h2
    filter_upwards [Metric.tendsto_nhds.1 h3 _ (show 0 < ε / 4 by positivity)] with n hn
    rw [Real.dist_eq] at hn; exact hn
  filter_upwards [(eventually_all_finset F).2 htest,
    hu.eventually (gt_mem_nhds (show t < t + T by linarith))] with n hn hnT z hz
  obtain ⟨z0, hz0, hzb⟩ := mem_iUnion₂.1 (hF hz)
  have h1 := abs_le.1 (hclose (u n) ⟨htu n, hnT.le⟩ z0 (hFC z0 hz0) z hzb)
  have h2 := abs_le.1 (hclose t ⟨le_rfl, by linarith⟩ z0 (hFC z0 hz0) z hzb)
  have h3 := abs_lt.1 (hn z0 hz0)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The exterior means converge uniformly on compact sets** when the times decrease to `t` and the gaps converge. -/
theorem mean_lim {e : PlaneRay} (he : e.generated) {p : Seed} (hq : 0 < p.q) {t : ℝ} {u : ℕ → ℝ}
    (htu : ∀ n, t ≤ u n) (hu : Tendsto u atTop (𝓝 t)) (hX : Tendsto (fun n => e.X (u n)) atTop (𝓝 (e.X t)))
    {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ e.exterior t) :
    TendstoUniformlyOn (fun n => e.extMean p (u n)) (e.extMean p t) atTop C := by
  obtain ⟨Z, hZ, hZt, hZu⟩ := exists_cont hu hX
  have hI : ∀ s, e.X s ∈ Icc 0 fullTurn := fun s => ((he s).2.2.2 s le_rfl).1
  have hT0 : (0 : ℝ) ≤ fullTurn := (hI t).1.trans (hI t).2
  set Y : ℝ → ℝ := fun s => max 0 (min fullTurn (Z s)) with hYd
  have hY : Continuous Y := continuous_const.max (continuous_const.min hZ)
  have hcl : ∀ s, Z s = e.X s → Y s = e.X s := fun s h => by
    show max 0 (min fullTurn (Z s)) = _
    rw [h, min_eq_right (hI s).2, max_eq_right (hI s).1]
  have hYt := hcl t hZt
  have hYu : ∀ n, Y (u n) = e.X (u n) := fun n => hcl _ (hZu n)
  set f : PlaneRay := ⟨e.U, Y, e.η⟩ with hf
  have hV : ∀ s, Y s = e.X s → f.extMean p s = e.extMean p s := fun s hs => by
    have h1 : f.V s = e.V s := by show e.U s + Y s = e.U s + e.X s; rw [hs]
    unfold PlaneRay.extMean PlaneRay.lifted
    rw [h1]; rfl
  have hfg : f.generated := fun T => ⟨(he T).1, (he T).2.1, (he T).2.2.1, fun s hs =>
    ⟨⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩, ((he T).2.2.2 s hs).2.1, ((he T).2.2.2 s hs).2.2.1, ((he T).2.2.2 s hs).2.2.2⟩⟩
  have h := mean_lim_cont (e := f) hfg hY hq htu hu hC hCt
  rw [hV t hYt] at h
  refine h.congr (Eventually.of_forall fun n z _ => ?_)
  show f.extMean p (u n) z = _
  rw [hV _ (hYu n)]

end IGBlueprint.Lib.N80_5FinMlf
