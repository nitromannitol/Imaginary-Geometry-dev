import IGBlueprint.Lib.N71_2FinRdb
import IGBlueprint.Lib.N35_4FinRes

/-!
# Node 71.2: null tips of a radial window

`DT T η`: off a null set of times the points of `η` on `[0,T]` are in the disk and form a null set.
`dt_of_window`: a chart window with null chordal tips has null radial tips.
`Cov T W` is a Borel version of `DT`: finite rational covers.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib SW
open IGBlueprint.Lib.N35_4FinRes (clip)
open IGBlueprint.Lib.N20_1T (tipM tipM_eq)

/-- Off a null set of times the points on `[0,T]` are in the disk, and form a null set. -/
def DT (T : ℝ≥0) (η : ℝ≥0 → ℂ) : Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ (∀ t ≤ T, (t : ℝ) ∉ N → η t ∈ D) ∧ volume (η '' {t | t ≤ T ∧ (t : ℝ) ∉ N}) = 0

/-- The preimage of a null set under a clock is null. -/
theorem null_preimage {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (h : IsWindow W T θ A C u) {N : Set ℝ} (hN : volume N = 0) :
    volume (Icc 0 T ∩ u ⁻¹' N) = 0 := by
  set M := toMeasurable volume N
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hs : MeasurableSet (Icc 0 T ∩ u ⁻¹' M) := by
    have h1 := (measurableSet_Icc (a := (0 : ℝ)) (b := T)).subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 h.continuousOn_u).measurable hM)
    refine (congrArg MeasurableSet ?_).mp h1
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  refine measure_mono_null (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable volume N))) ?_
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun x hx => (h.u_deriv x hx.1).mono inter_subset_left) (h.strictMonoOn_u.injOn.mono inter_subset_left) (fun _ => 1)
  have h2 : ∫⁻ _ in u '' (Icc 0 T ∩ u ⁻¹' M), (1 : ℝ≥0∞) = 0 := by
    rw [setLIntegral_one]
    refine measure_mono_null ?_ (show volume M = 0 by rw [measure_toMeasurable]; exact hN)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  rw [h2] at h1
  have h3 := (lintegral_eq_zero_iff' (((((h.continuousOn_udot.mono inter_subset_left).abs).aemeasurable hs).ennreal_ofReal).mul_const _)).1 h1.symm
  have h4 : ∀ᵐ x ∂volume.restrict (Icc 0 T ∩ u ⁻¹' M), False := by
    filter_upwards [h3, ae_restrict_mem hs] with x h5 hx
    rw [mul_one] at h5
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 (h.udot_pos hx.1).ne')).ne' h5
  rw [ae_iff] at h4
  simpa using h4

/-- **The window read in the disk.** -/
theorem dt_of_window {W : Angle} {T : ℝ≥0} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
    (hc0 : chordDriver A C θ W u T 0 = 0) {η : ℝ → ℂ} (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) (ht : RT (u T) η) : DT T (radialTip W) := by
  obtain ⟨N, h1, h2, h3⟩ := ht
  have hA := hw.A_pos 0 ⟨le_rfl, T.2⟩
  have hu : ∀ t ≤ T, u t ∈ Icc 0 (u T) := fun t ht =>
    SW.clock_mem T.2 hw.strictMonoOn_u hw.u_zero ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  have hd : DifferentiableOn ℂ (mobInv (A 0) (C 0) (cis (θ 0))) QuantumZipper.H := fun z hz => by
    have hz' : (z - C 0) / A 0 + Complex.I ≠ 0 := q_add_I_ne hA hz
    unfold mobInv
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - C 0) / A 0) z := by fun_prop
    exact (((h1.sub_const _).div (h1.add_const _) hz').const_mul _).differentiableWithinAt
  have hE : η '' (Icc 0 (u T) \ N) ⊆ QuantumZipper.H := by
    rintro _ ⟨v, hv, rfl⟩; exact h2 v hv.1 hv.2
  refine ⟨Icc 0 (T : ℝ) ∩ u ⁻¹' N, null_preimage hw h1, fun t ht hN => ?_, measure_mono_null ?_ (null_image hd hE h3)⟩
  · rw [hw.radialTip_eq hc0 hη hηc (NNReal.coe_le_coe.2 ht)]
    have h4 := norm_mobInv_lt (C := C 0) hA (SW.norm_cis' (θ 0)) (h2 _ (hu t ht) fun h => hN ⟨⟨t.2, NNReal.coe_le_coe.2 ht⟩, h⟩)
    simpa [D, Metric.mem_ball, dist_zero_right] using h4
  · rintro _ ⟨t, ⟨ht, hN⟩, rfl⟩
    exact ⟨_, ⟨u t, ⟨hu t ht, fun h => hN ⟨⟨t.2, NNReal.coe_le_coe.2 ht⟩, h⟩⟩, rfl⟩,
      (hw.radialTip_eq hc0 hη hηc (NNReal.coe_le_coe.2 ht)).symm⟩

/-- A finite union of rational intervals. -/
def gaps (S : Finset (ℚ × ℚ)) : Set ℝ := ⋃ p ∈ S, Ioo (p.1 : ℝ) p.2

/-- A finite union of rational disks. -/
def bal (C : Finset (ℚ × ℚ × ℚ)) : Set ℂ := ⋃ c ∈ C, Metric.closedBall (⟨(c.1 : ℝ), (c.2.1 : ℝ)⟩ : ℂ) (c.2.2 : ℝ)

theorem gaps_open (S : Finset (ℚ × ℚ)) : IsOpen (gaps S) := isOpen_biUnion fun _ _ => isOpen_Ioo
theorem bal_closed (C : Finset (ℚ × ℚ × ℚ)) : IsClosed (bal C) :=
  C.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall

theorem gaps_union (S T : Finset (ℚ × ℚ)) : gaps (S ∪ T) = gaps S ∪ gaps T := Finset.set_biUnion_union S T _
theorem bal_union (S T : Finset (ℚ × ℚ × ℚ)) : bal (S ∪ T) = bal S ∪ bal T := Finset.set_biUnion_union S T _

theorem exists_gaps {K V : Set ℝ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) : ∃ S, K ⊆ gaps S ∧ gaps S ⊆ V := by
  refine hK.induction_on (p := fun K => ∃ S, K ⊆ gaps S ∧ gaps S ⊆ V) ⟨∅, empty_subset _, by simp [gaps]⟩
    (fun s t hst ⟨S, h1, h2⟩ => ⟨S, hst.trans h1, h2⟩)
    (fun s t ⟨S, h1, h2⟩ ⟨S', h3, h4⟩ => ⟨S ∪ S', ?_, ?_⟩) fun x hx => ?_
  · rw [gaps_union]; exact union_subset_union h1 h3
  · rw [gaps_union]; exact union_subset h2 h4
  · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hV x (hKV hx)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    refine ⟨Ioo (a : ℝ) b, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha2 hb1), {(a, b)}, by simp [gaps], ?_⟩
    simp only [gaps, Finset.mem_singleton, iUnion_iUnion_eq_left]
    intro y hy
    exact hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])

theorem exists_bal {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) : ∃ C, K ⊆ interior (bal C) ∧ bal C ⊆ V := by
  refine hK.induction_on (p := fun K => ∃ C, K ⊆ interior (bal C) ∧ bal C ⊆ V) ⟨∅, empty_subset _, by simp [bal]⟩
    (fun s t hst ⟨S, h1, h2⟩ => ⟨S, hst.trans h1, h2⟩)
    (fun s t ⟨S, h1, h2⟩ ⟨S', h3, h4⟩ => ⟨S ∪ S', ?_, ?_⟩) fun x hx => ?_
  · rw [bal_union]; exact (union_subset_union h1 h3).trans subset_interior_union
  · rw [bal_union]; exact union_subset h2 h4
  · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hV x (hKV hx)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.re < x.re + δ / 8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.im < x.im + δ / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    set c : ℂ := ⟨a, b⟩
    have hd : dist x c < δ / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : (x - c).re = x.re - a := rfl
      have e2 : (x - c).im = x.im - b := rfl
      rw [e1, e2, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    have hB : bal {(a, b, r)} = Metric.closedBall c r := by simp [bal, c]
    refine ⟨Metric.ball c r, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (hd.trans hr1)), {(a, b, r)}, ?_, ?_⟩
    · rw [hB]; exact Metric.ball_subset_interior_closedBall
    · rw [hB]
      intro y hy
      refine hb ?_
      have := dist_triangle y c x
      rw [Metric.mem_closedBall] at hy
      rw [dist_comm] at hd
      rw [Metric.mem_ball]; linarith

/-- The data of one cover: small loss of time, small area, inside the disk. -/
def Good (T : ℝ≥0) (n : ℕ) (S : Finset (ℚ × ℚ)) (C : Finset (ℚ × ℚ × ℚ)) : Prop :=
  volume (Icc 0 (T : ℝ) \ gaps S) ≤ (2 : ℝ≥0∞)⁻¹ ^ n ∧ bal C ⊆ D ∧ volume (bal C) ≤ (2 : ℝ≥0∞)⁻¹ ^ n

/-- The Borel version of null tips. -/
def Cov (T : ℝ≥0) (W : Angle) : Prop :=
  ∀ n : ℕ, ∃ S C, Good T n S C ∧ ∀ u : ℚ, ((clip T u : ℝ≥0) : ℝ) ∈ gaps S → tipM (clip T u) W ∈ bal C

theorem measurable_cov (T : ℝ≥0) : Measurable fun r : Radial => Cov T r.W := by
  refine Measurable.forall fun n => Measurable.exists fun S => Measurable.exists fun C => measurable_const.and
    (Measurable.forall fun u => measurable_const.imp ?_)
  exact measurableSet_setOfPred.1 (((N20_1T.measurable_tipM (clip T u)).comp N20_1T.measurable_W) (bal_closed C).measurableSet)

theorem clip_mem (T : ℝ≥0) (u : ℚ) : clip T u ∈ Icc 0 T := ⟨bot_le, min_le_left _ _⟩

theorem cov_of_dt {T : ℝ≥0} {W : Angle} (hc : ContinuousOn (radialTip W) (Icc 0 T)) (he : ∀ t ≤ T, tipM t W = radialTip W t)
    (h : DT T (radialTip W)) : Cov T W := by
  intro n
  obtain ⟨N, h1, h2, h3⟩ := h
  set M := toMeasurable volume N
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hNM : N ⊆ M := subset_toMeasurable volume N
  have hM0 : volume M = 0 := by rw [measure_toMeasurable]; exact h1
  have hε : (2 : ℝ≥0∞)⁻¹ ^ n ≠ 0 := by simp
  obtain ⟨K, hKs, hK, hKv⟩ := (measurableSet_Icc.diff hM : MeasurableSet (Icc 0 (T : ℝ) \ M)).exists_isCompact_sdiff_lt
    (μ := volume) (ne_top_of_le_ne_top (by simp) (measure_mono sdiff_subset)) hε
  let g : ℝ → ℂ := fun s => radialTip W (min T s.toNNReal)
  have hg : Continuous g := hc.comp_continuous (continuous_const.min continuous_real_toNNReal) fun s => ⟨bot_le, min_le_left _ _⟩
  have hgt : ∀ t ≤ T, g t = radialTip W t := fun t ht => by simp only [g, Real.toNNReal_coe, min_eq_right ht]
  have hgK : ∀ s ∈ K, s.toNNReal ≤ T ∧ ((s.toNNReal : ℝ≥0) : ℝ) = s := fun s hs =>
    ⟨Real.toNNReal_le_iff_le_coe.2 (hKs hs).1.2, Real.coe_toNNReal _ (hKs hs).1.1⟩
  have hsub : g '' K ⊆ radialTip W '' {t | t ≤ T ∧ (t : ℝ) ∉ N} := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a1, a2⟩ := hgK s hs
    refine ⟨s.toNNReal, ⟨a1, fun h => (hKs hs).2 (hNM (a2 ▸ h))⟩, ?_⟩
    rw [← hgt _ a1, a2]
  obtain ⟨V, hKV, hV, hVv⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) (g '' K) ((2 : ℝ≥0∞)⁻¹ ^ n)
    (by rw [measure_mono_null hsub h3]; exact pos_iff_ne_zero.2 hε)
  have hKD : g '' K ⊆ V ∩ D := fun x hx => ⟨hKV hx, by
    obtain ⟨t, ⟨a1, a2⟩, rfl⟩ := hsub hx; exact h2 t a1 a2⟩
  obtain ⟨C, hC1, hC2⟩ := exists_bal (hK.image hg) (hV.inter Metric.isOpen_ball) hKD
  obtain ⟨S, hS1, hS2⟩ := exists_gaps hK (isOpen_interior.preimage hg) (image_subset_iff.1 hC1)
  refine ⟨S, C, ⟨?_, hC2.trans inter_subset_right, (measure_mono (hC2.trans inter_subset_left)).trans hVv.le⟩, fun u hu => ?_⟩
  · calc volume (Icc 0 (T : ℝ) \ gaps S) ≤ volume ((Icc 0 (T : ℝ) \ M) \ K ∪ M) := by
          refine measure_mono fun x hx => ?_
          by_cases hxM : x ∈ M
          · exact .inr hxM
          · exact .inl ⟨⟨hx.1, hxM⟩, fun hxK => hx.2 (hS1 hxK)⟩
      _ ≤ volume ((Icc 0 (T : ℝ) \ M) \ K) + volume M := measure_union_le _ _
      _ ≤ _ := by rw [hM0, add_zero]; exact hKv.le
  · have h4 : g (clip T u : ℝ≥0) ∈ bal C := interior_subset (hS2 hu)
    rwa [hgt _ (clip_mem T u).2, ← he _ (clip_mem T u).2] at h4

theorem dt_of_cov {T : ℝ≥0} {W : Angle} (hc : ContinuousOn (radialTip W) (Icc 0 T)) (he : ∀ t ≤ T, tipM t W = radialTip W t)
    (h : Cov T W) : DT T (radialTip W) := by
  choose S C hG hu using h
  let g : ℝ → ℂ := fun s => radialTip W (min T s.toNNReal)
  have hg : Continuous g := hc.comp_continuous (continuous_const.min continuous_real_toNNReal) fun s => ⟨bot_le, min_le_left _ _⟩
  have hall : ∀ n, ∀ t ≤ T, (t : ℝ) ∈ gaps (S n) → radialTip W t ∈ bal (C n) := fun n t ht hS => by
    have hmc : Continuous fun s : ℝ => ((min T s.toNNReal : ℝ≥0) : ℝ) := NNReal.continuous_coe.comp (continuous_const.min continuous_real_toNNReal)
    have hO := (gaps_open (S n)).preimage hmc
    have h1 : (t : ℝ) ∈ (fun s : ℝ => ((min T s.toNNReal : ℝ≥0) : ℝ)) ⁻¹' gaps (S n) := by
      simpa only [mem_preimage, Real.toNNReal_coe, min_eq_right ht] using hS
    have h2 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter hO h1
    have h3 : (t : ℝ) ∈ g ⁻¹' bal (C n) := by
      refine closure_minimal ?_ ((bal_closed _).preimage hg) h2
      rintro _ ⟨hx, ⟨u, rfl⟩⟩
      have := hu n u hx
      rwa [he _ (clip_mem T u).2] at this
    simpa only [mem_preimage, g, Real.toNNReal_coe, min_eq_right ht] using h3
  have hsum : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
  have hev : ∀ t ≤ T, (t : ℝ) ∉ limsup (fun n => Icc 0 (T : ℝ) \ gaps (S n)) atTop → ∀ᶠ n in atTop, radialTip W t ∈ bal (C n) := by
    intro t ht hN
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hN
    filter_upwards [hN] with n hn
    exact hall n t ht (by_contra fun h => hn ⟨⟨t.2, NNReal.coe_le_coe.2 ht⟩, h⟩)
  refine ⟨limsup (fun n => Icc 0 (T : ℝ) \ gaps (S n)) atTop,
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => (hG n).1)), fun t ht hN => ?_,
    measure_mono_null (t := limsup (fun n => bal (C n)) atTop) ?_
      (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun n => (hG n).2.2)))⟩
  · obtain ⟨n, hn⟩ := (hev t ht hN).exists
    exact (hG n).2.1 hn
  · rintro _ ⟨t, ⟨ht, hN⟩, rfl⟩
    rw [mem_limsup_iff_frequently_mem]
    exact (hev t ht hN).frequently

end IGBlueprint.Lib.N71_2Fin
