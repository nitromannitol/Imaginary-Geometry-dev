import IGBlueprint.Lib.N56_3FinDefs
import IGBlueprint.Lib.ExtMillerWuBd
import IGBlueprint.Lib.ExtMillerWuSc
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N15_3Side
import IGBlueprint.Lib.N43_3FinSym
import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N42_1FinVisit
import IGBlueprint.Lib.N7_2FinLife

/-!
# Node 56.3, step 1: the real points of a strand

`strandDim`: the theorem of Miller and Wu on the real points of a chord with one weight gives the dimension on the half-line. The
law is invariant under dilations and the dimension is a measurable function of the curve, so the dimension near the origin is the
same. The other side follows by reflection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N56_3Fin

open IGBlueprint IGBlueprint.Lib.N4_7Meas IGBlueprint.Lib.N27_4Fin

/-- The positive real points of the curve below `r`. -/
def near0 (c : Curve) (r : ℝ) : Set ℝ := c.realTrace ∩ Ioo 0 r

/-- The curves for which these points have dimension at most `d`. -/
def Low (d r : ℝ) : Set Curve := {c | dimH (near0 c r) ≤ ENNReal.ofReal d}

theorem measurableSet_Low (d r : ℝ) : MeasurableSet (Low d r) := by
  set K : ℕ → Set ℂ := fun n => (fun x : ℝ => (x : ℂ)) '' Icc (1 / ((n : ℝ) + 1)) (r - 1 / ((n : ℝ) + 1)) with hK
  have hKc : ∀ n, IsCompact (K n) := fun n => isCompact_Icc.image Complex.continuous_ofReal
  have hcov : ∀ c : Curve, (fun x : ℝ => (x : ℂ)) '' near0 c r = ⋃ n, K n ∩ c.finiteTrace := by
    intro c
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, ⟨hx, h0, hr⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h0 (sub_pos.2 hr))
      have h1 := hn.trans_le (min_le_left _ _)
      have h2 := hn.trans_le (min_le_right _ _)
      exact ⟨n, ⟨x, ⟨h1.le, by linarith⟩, rfl⟩, hx⟩
    · rintro ⟨n, ⟨x, hx, rfl⟩, hz⟩
      have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨x, ⟨hz, h1.trans_le hx.1, by linarith [hx.2]⟩, rfl⟩
  have e : Low d r = ⋂ m : ℕ, ⋂ q : ℚ, ⋂ (_ : max d 0 < (q : ℝ)), ⋂ n : ℕ, ⋃ t : Finset (ℕ × ℚ),
      {c : Curve | K m ∩ c.finiteTrace ⊆ cover t} ∩ {_c : Curve | Small q n t} := by
    ext c
    simp only [Low, mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    rw [← Complex.isometry_ofReal.dimH_image, hcov c, dimH_iUnion, iSup_le_iff]
    exact forall_congr' fun m => dimH_le_iff ((hKc m).inter_right (isClosed_finiteTrace c)) d
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun q => MeasurableSet.iInter
    fun _ => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t => ?_
  exact (measurableSet_sub (hKc m) (isOpen_cover t)).inter (MeasurableSet.const _)

theorem near0_dil (c : Curve) {r : ℝ} (hr : 0 < r) (R : ℝ) : near0 (c.map (dilation r)) (r * R) = (fun x => r * x) '' near0 c R := by
  have h1 : (c.map (dilation r)).realTrace = (fun x => r * x) '' c.realTrace := by
    ext x
    have h2 := Set.ext_iff.1 (ExtMillerWu.ft_dil c hr) (x : ℂ)
    refine h2.trans ⟨?_, ?_⟩
    · rintro ⟨w, hw, he⟩
      have h3 : w = ((x / r : ℝ) : ℂ) := by
        push_cast
        rw [eq_div_iff (Complex.ofReal_ne_zero.2 hr.ne'), mul_comm]; exact he
      rw [h3] at hw
      exact ⟨x / r, hw, mul_div_cancel₀ x hr.ne'⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y : ℂ), hy, by push_cast; rfl⟩
  unfold near0
  rw [h1]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h2, h3⟩
    exact ⟨y, ⟨hy, pos_of_mul_pos_right h2 hr.le, lt_of_mul_lt_mul_left h3 hr.le⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h2, h3⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, mul_pos hr h2, mul_lt_mul_of_pos_left h3 hr⟩

theorem Low_dil (c : Curve) {r : ℝ} (hr : 0 < r) (d R : ℝ) : c.map (dilation r) ∈ Low d (r * R) ↔ c ∈ Low d R := by
  show dimH _ ≤ _ ↔ dimH _ ≤ _
  rw [near0_dil c hr]
  have h1 : dimH ((fun x : ℝ => r * x) '' near0 c R) = dimH (near0 c R) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 r hr.ne')).dimH_image _
  rw [h1]

theorem Low_anti (d : ℝ) {r r' : ℝ} (h : r ≤ r') : Low d r' ⊆ Low d r := fun _ hc =>
  (dimH_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right h))).trans hc

theorem borel_curve : StandardBorelSpace Curve := by
  have := ExtMillerWu.borel_cpath
  infer_instance

/-- **The dimension near the origin.** -/
theorem ae_right {k m : ℝ} (hk : flowing k) (h1 : -2 < m) (h2 : m < k / 2 - 2) :
    ∀ᵐ c ∂chordal k (Word.one .right 0 m), HitDim .right (ENNReal.ofReal (1 - (m + 2) * (m + 4 - k / 2) / k)) c.realTrace := by
  have hl : (Word.one .right 0 m).legal := one_legal h1
  set μ := chordal k (Word.one .right 0 m) with hμ
  have : IsProbabilityMeasure μ := StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
  set D := ENNReal.ofReal (1 - (m + 2) * (m + 4 - k / 2) / k) with hD
  have hdim : ∀ᵐ c ∂μ, dimH (c.realTrace ∩ Ioi 0) = D :=
    ExtMillerWu.boundary_intersection_dimH k hk.1 m h1 (by linarith [hk.2]) h2
  -- the probability does not depend on the size
  have hself : ∀ r : ℝ, 0 < r → μ = μ.map fun A => A.map (dilation r) := fun r hr => by
    have h3 := N61_1.chordal_wdil' (w := Word.one .right 0 m) hk.1 hl.1 hr
    have h4 : N61_1.wdil r (Word.one .right 0 m) = Word.one .right 0 m := by
      show (⟨_, _⟩ : Word) = ⟨[], [(0, m)]⟩
      simp [Word.one, Side.select]
    rwa [h4] at h3
  have hconst : ∀ d r : ℝ, 0 < r → μ (Low d r) = μ (Low d 1) := fun d r hr => by
    conv_lhs => rw [hself r hr]
    rw [Measure.map_apply_of_aemeasurable (N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')).aemeasurable
      (measurableSet_Low d r)]
    congr 1
    ext c
    have := Low_dil c hr d 1
    rw [mul_one] at this
    exact this
  have hzero : ∀ q : ℚ, ENNReal.ofReal q < D → μ (Low q 1) = 0 := fun q hq => by
    have h3 : Tendsto (fun n : ℕ => μ (Low q ((n : ℝ) + 1))) atTop (𝓝 (μ (⋂ n : ℕ, Low q ((n : ℝ) + 1)))) :=
      tendsto_measure_iInter_atTop (fun n => (measurableSet_Low _ _).nullMeasurableSet)
        (fun a b hab => Low_anti _ (by gcongr)) ⟨0, measure_ne_top _ _⟩
    have h4 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => (hconst q _ (by positivity)).symm)
    rw [← h4]
    refine measure_mono_null ?_ (ae_iff.1 hdim)
    intro c hc h5
    have h6 : c.realTrace ∩ Ioi 0 = ⋃ n : ℕ, near0 c ((n : ℝ) + 1) := by
      ext x
      simp only [mem_iUnion]
      refine ⟨fun h => ?_, fun ⟨n, h⟩ => ⟨h.1, h.2.1⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, h.1, h.2, by linarith⟩
    rw [h6, dimH_iUnion] at h5
    have h7 : (⨆ n : ℕ, dimH (near0 c ((n : ℝ) + 1))) ≤ ENNReal.ofReal q := iSup_le fun n => mem_iInter.1 hc n
    rw [h5] at h7
    exact absurd hq (not_lt.2 h7)
  have hall : ∀ᵐ c ∂μ, ∀ (q : ℚ) (n : ℕ), ENNReal.ofReal q < D → c ∉ Low q (1 / ((n : ℝ) + 1)) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun n => ?_
    by_cases hq : ENNReal.ofReal q < D
    · have h3 := (hconst q (1 / ((n : ℝ) + 1)) (by positivity)).trans (hzero q hq)
      exact (measure_eq_zero_iff_ae_notMem.1 h3).mono fun c hc _ => hc
    · exact ae_of_all _ fun c h => absurd h hq
  have hray : Side.ray .right = Ioi (0 : ℝ) := by
    ext x; show 0 < 1 * x ↔ 0 < x; rw [one_mul]
  filter_upwards [hdim, hall] with c h3 h4
  refine ⟨by rw [hray]; exact h3.le, fun r hr => ?_⟩
  rw [hray]
  by_contra h5
  obtain ⟨q, -, h6, h7⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 h5)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  refine h4 q n h7 (le_trans (dimH_mono ?_) h6.le)
  rintro x ⟨hx, h8, h9⟩
  refine ⟨⟨hx, h8⟩, ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h8]; linarith

theorem HitDim.flip {D : ℝ≥0∞} {N : Set ℝ} (h : HitDim .right D N) : HitDim .left D (Neg.neg ⁻¹' N) := by
  have h1 : ∀ S : Set ℝ, dimH (Neg.neg ⁻¹' S : Set ℝ) = dimH S := fun S => by
    rw [← (isometry_neg (G := ℝ)).dimH_image (Neg.neg ⁻¹' S), image_preimage_eq _ neg_surjective]
  have h2 : Neg.neg ⁻¹' N ∩ Side.ray .left = Neg.neg ⁻¹' (N ∩ Side.ray .right) := by
    ext x
    show _ ∧ 0 < -1 * x ↔ _ ∧ 0 < 1 * -x
    rw [neg_one_mul, one_mul]; rfl
  refine ⟨by rw [h2, h1]; exact h.up, fun r hr => ?_⟩
  have h3 : Neg.neg ⁻¹' N ∩ Side.ray .left ∩ ball 0 r = Neg.neg ⁻¹' (N ∩ Side.ray .right ∩ ball 0 r) := by
    rw [h2]
    ext x
    show _ ∧ x ∈ ball 0 r ↔ _ ∧ -x ∈ ball 0 r
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_neg]; rfl
  rw [h3, h1]; exact h.low r hr

theorem realTrace_mirror (c : Curve) : (N1_1.cmap N1_1.iso_mirror c).realTrace = Neg.neg ⁻¹' c.realTrace := by
  ext x
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [N1_3.run_cmap] at h
    show c.run t = realPt (-x)
    rw [← N43_3Fin.mirror_realPt, ← h, N1_1.mirror_mirror]
  · exact fun h => N15_3.realTrace_cmap (I := c.realTrace) Subset.rfl h

theorem ae_curve {k m : ℝ} (hk : flowing k) (h1 : -2 < m) (h2 : m < k / 2 - 2) (e : Side) :
    ∀ᵐ c ∂chordal k (Word.one e 0 m), HitDim e (ENNReal.ofReal (1 - (m + 2) * (m + 4 - k / 2) / k)) c.realTrace := by
  cases e
  swap
  · exact ae_right hk h1 h2
  · have hl : (Word.one .right 0 m).legal := one_legal h1
    have h3 := N15_3.chordal_swap hk.1 hl.1
    have h4 : (Word.one .right 0 m).swap = Word.one .left 0 m := by
      show (⟨_, _⟩ : Word) = ⟨[(0, m)], []⟩
      simp [Word.one, Side.select]
    rw [h4] at h3
    rw [h3]
    have := borel_curve
    have : IsProbabilityMeasure (chordal k (Word.one .right 0 m)) := StageLaw.isProbabilityMeasure_chordal hk.1 hl.1
    refine ExtMillerWu.ae_map_of_ae (N1_1.measurable_cmap N1_1.iso_mirror) ?_
    filter_upwards [ae_right hk h1 h2] with c hc
    rw [realTrace_mirror]
    exact hc.flip

theorem hits_eq {a : Stage} (h : a.generated) : hits a = a.path.realTrace := by
  ext x
  constructor
  · rintro ⟨s, hs⟩
    have h1 := N42_1Fin.mem_path h s
    rw [hs] at h1
    exact h1
  · intro hx
    have h1 : realPt x ∈ a.path.trace := hx
    rw [N9_2Path.trace_path h] at h1
    obtain ⟨u, hu, h2⟩ := h1
    unfold Stage.fromTime at h2
    split_ifs at h2 with h3
    · exact ⟨_, OnePoint.coe_injective h2⟩
    · unfold Stage.endPoint at h2
      split_ifs at h2 with h4
      · exact absurd h2 (OnePoint.infty_ne_coe _)
      · exact ⟨_, OnePoint.coe_injective h2⟩

/-- **Step 1.** -/
theorem strandDim {k : ℝ} (hk : flowing k) : StrandDim k := by
  intro e m h1 h2
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hl : (Word.one e 0 m).legal := one_legal h1
  have hp : AEMeasurable Stage.path (stageLaw k (Word.one e 0 m)) := PathMeasurable.aemeasurable_path hk.1 hl.1
  filter_upwards [ae_of_ae_map hp (ae_curve hk h1 h2 e), N7_2Fin.ae_facts hko (N5_2.ready_of_legal hl)] with a h3 h4
  rw [hits_eq h4.2.1]
  exact h3

end IGBlueprint.Lib.N56_3Fin
