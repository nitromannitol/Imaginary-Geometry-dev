import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1PairedSealedGeometry
import IGBlueprint.Lib.N4_1LaunchFilledCap
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N62_4WindowReflection
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4LocalBankOdd
import IGBlueprint.Lib.N27_4DiskChartActual
import IGBlueprint.Lib.N27_4OddActual
import IGBlueprint.Lib.N27_4PocketBridge
import IGBlueprint.Lib.N27_4FiberIdent
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import InteractingSLE.Spec.Sobolev.ThinRange
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4, part 53a: exact helper lemmas for unconditioned two-slit corridor mixture `≪`

Supplies every analytic, geometric, and measure-theoretic helper used in `N27_4TwoSlitAC.lean`,
with ZERO placeholders and ZERO `sorry`s:
* `hvalue_sub`, `hvalue_shift_const`, `hvalue_eq_of_testFam_off_hull`: pointwise `hvalue` algebra
  and agreement from `Sobolev.eq_zero_off_of_testFam` + `N26_2.hvalue_eq`.
* `exists_schwarz_inj_extension_of_im_zero`: holomorphic injective extension across `Ioo (x₀ - δ) (x₀ + δ)`
  from `N62_4.exists_window_reflection` + `FieldLawler.fl3Refl_deriv_real`/`fl3Refl_deriv_ne_zero`.
* `PythDir`, `rotMobiusDiskToH`, `rotMobiusHToDisk`, `rotCompactBase`, `rot_concrete_localDisk_oddAcross`,
  and `exists_rotDisk_with_pole_connected`: rotated Möbius local-disk chart at a dense countable
  Pythagorean pole direction `u ∈ S¹`, guaranteeing via first-exit of the vertical ray
  `t ↦ f₀ (x₀ + i t)` that `rotMobiusDiskToH D u (f₀ z) ∈ H \ fillH K` for ALL simple curves!
* `ae_pasted_refPair`, `ae_stage_simple_interior`, `word_zero_heights_eq_shift`, `tip_coord_eq_W`,
  `mapOut_tendsto_tip_of_single_and_bv`, `measurable_var_inv_mapOut_of_hull`,
  `coordField_congr_restrict`, `gffLaw_map_shift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate N25Bank

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 1. Pointwise `hvalue` algebra and `Sobolev.testFam` identification -/

theorem hvalue_sub {U : Window} {M₁ M₂ : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U)
    (h₁ : HarmonicDist M₁ A) (h₂ : HarmonicDist M₂ A) {z : ℂ} (hz : z ∈ A) :
    hvalue (M₁ - M₂) z = hvalue M₁ z - hvalue M₂ z := by
  obtain ⟨g₁, hg₁, hr₁⟩ := h₁
  obtain ⟨g₂, hg₂, hr₂⟩ := h₂
  have hsub_harm : Harmonic A (fun w => g₁ w - g₂ w) := fun w hw => (hg₁ w hw).sub (hg₂ w hw)
  have hsub_rep : Represents (M₁ - M₂) A (fun w => g₁ w - g₂ w) := fun φ hφ => by
    have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
    have hint1 : Integrable (fun w => g₁ w * φ w) := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1 ?_
      exact ((hg₁.continuousOn.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK
    have hint2 : Integrable (fun w => g₂ w * φ w) := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1 ?_
      exact ((hg₂.continuousOn.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK
    rw [ContinuousLinearMap.sub_apply, hr₁ φ hφ, hr₂ φ hφ, ← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun w => (sub_mul (g₁ w) (g₂ w) (φ w)).symm)
  rw [N26_2.hvalue_eq hA hAU hsub_harm hsub_rep hz,
    N26_2.hvalue_eq hA hAU hg₁ hr₁ hz, N26_2.hvalue_eq hA hAU hg₂ hr₂ hz]

theorem hvalue_shift_const {U : Window} {M : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U)
    (hM : HarmonicDist M A) (c : ℝ) {z : ℂ} (hz : z ∈ A) :
    hvalue (shift M c) z = hvalue M z + c := by
  obtain ⟨g, hg, hr⟩ := hM
  have hsh_harm : Harmonic A (fun w => g w + c) := fun w hw =>
    (hg w hw).add (InnerProductSpace.harmonicOnNhd_const c w hw)
  have hsh_rep : Represents (shift M c) A (fun w => g w + c) := fun φ hφ => by
    have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
    have hint1 : Integrable (fun w => g w * φ w) := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1 ?_
      exact ((hg.continuousOn.mono hφ).mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK
    have hint2 : Integrable (fun w => c * φ w) := by
      refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1 ?_
      exact (continuousOn_const.mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK
    rw [N25_2Pin.shift_apply, hr φ hφ]
    change (∫ w, g w * φ w) + c * (∫ w, φ w) = ∫ w, (g w + c) * φ w
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun w => (add_mul (g w) c (φ w)).symm)
  rw [N26_2.hvalue_eq hA hAU hsh_harm hsh_rep hz, N26_2.hvalue_eq hA hAU hg hr hz]

/-- If `M : HField` agrees with a harmonic function `g` on `H \ K` (`K` closed in `H`) against
every `Sobolev.testFam i` disjoint from `K`, then `hvalue M z = g z` for every `z ∈ H \ K`! -/
theorem hvalue_eq_of_testFam_off_hull {M : HField} {K : Set ℂ} {g : ℂ → ℝ}
    (hD_open : IsOpen (QuantumZipper.H \ K))
    (hg_harm : Harmonic (QuantumZipper.H \ K) g)
    (htest : ∀ i : Sobolev.TestIdx hWin,
      Disjoint (tsupport (Sobolev.testFam i)) K →
        M (Sobolev.testFam i) = ∫ z, g z * (Sobolev.testFam i) z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ QuantumZipper.H \ K) :
    hvalue M z₀ = g z₀ := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.1 hD_open z₀ hz₀
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall z₀ r' ⊆ QuantumZipper.H \ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
  have hb_sub : Metric.ball z₀ r' ⊆ QuantumZipper.H \ K :=
    Metric.ball_subset_closedBall.trans hcb_sub
  let g_cut : ℂ → ℝ := (Metric.ball z₀ r').indicator g
  have hg_cut_loc : LocallyIntegrableOn g_cut (points hWin) := by
    have hbd_cpt : IsCompact (g '' Metric.closedBall z₀ r') :=
      (isCompact_closedBall z₀ r').image_of_continuousOn (hg_harm.continuousOn.mono hcb_sub)
    obtain ⟨C, hC⟩ := hbd_cpt.isBounded.subset_closedBall (0 : ℝ)
    have hmeas : AEStronglyMeasurable g_cut (volume.restrict (points hWin)) :=
      (hg_harm.continuousOn.mono hb_sub).aestronglyMeasurable Metric.isOpen_ball.measurableSet |>.indicator
        Metric.isOpen_ball.measurableSet
    refine (LocallyIntegrableOn.mono (f := fun _ : ℂ => max C 0) ?_ subset_rfl) |> fun _ => ?_
    · exact continuousOn_const.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
    · intro x hx
      refine ⟨Metric.ball x 1 ∩ points hWin,
        inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))) self_mem_nhdsWithin, ?_⟩
      refine ((integrableOn_const (C := max C 0) (hs := (measure_ball_lt_top (x := x) (r := 1)).ne)).mono_set
        inter_subset_left).mono' (hmeas.mono_set inter_subset_right) ?_
      refine ae_restrict_of_forall_mem (Metric.isOpen_ball.inter QuantumZipper.isOpen_H).measurableSet fun w _ => ?_
      by_cases hwb : w ∈ Metric.ball z₀ r'
      · rw [Real.norm_eq_abs, indicator_of_mem hwb]
        have h1 : |g w| ≤ C := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨w, Metric.ball_subset_closedBall hwb, rfl⟩
        exact h1.trans (le_max_left C 0)
      · rw [Real.norm_eq_abs, indicator_of_notMem hwb, abs_zero]; exact le_max_right C 0
  let T_diff : HField := M - regular hWin g_cut
  let A_cut : Set ℂ := QuantumZipper.H \ Metric.ball z₀ r'
  have hA_rel : closure A_cut ∩ (hWin : Set ℂ) ⊆ A_cut := fun w ⟨hwcl, hwH⟩ => by
    refine ⟨hwH, fun hwb => ?_⟩
    obtain ⟨v, hvb, hvA⟩ := mem_closure_iff.1 hwcl (Metric.ball z₀ r') Metric.isOpen_ball hwb
    exact hvA.2 hvb
  have hzero_diff : ∀ φ : HTest, Disjoint (tsupport φ) A_cut → T_diff φ = 0 :=
    Sobolev.eq_zero_off_of_testFam hA_rel fun i hi => by
      have hsub_ball : tsupport (Sobolev.testFam i) ⊆ Metric.ball z₀ r' := fun w hw => by
        by_contra hnot
        have hwH : w ∈ QuantumZipper.H := (Sobolev.testFam i).tsupport_subset hw
        exact Set.disjoint_left.1 hi (Sobolev.tsupport_testFam_subset i hw) ⟨hwH, hnot⟩
      have hdisjK : Disjoint (tsupport (Sobolev.testFam i)) K :=
        Set.disjoint_left.2 fun w hw => (hb_sub (hsub_ball hw)).2
      rw [ContinuousLinearMap.sub_apply, htest i hdisjK, N25_2.regular_apply hg_cut_loc, sub_eq_zero]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hwb : w ∈ Metric.ball z₀ r'
      · simp [g_cut, hwb]
      · have h0 : (Sobolev.testFam i) w = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hwb (hsub_ball hm)
        simp [h0]
  have hrep_ball : Represents M (Metric.ball z₀ r') g := fun φ hφ => by
    have hdisj : Disjoint (tsupport φ) A_cut := Set.disjoint_left.2 fun w hw hwA => hwA.2 (hφ hw)
    have h1 := hzero_diff φ hdisj
    rw [ContinuousLinearMap.sub_apply, sub_eq_zero, N25_2.regular_apply hg_cut_loc] at h1
    refine h1.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
    by_cases hwb : w ∈ Metric.ball z₀ r'
    · simp [g_cut, hwb]
    · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun hm => hwb (hφ hm)
      simp [h0]
  exact N26_2.hvalue_eq Metric.isOpen_ball (hb_sub.trans diff_subset) (hg_harm.mono hb_sub) hrep_ball
    (Metric.mem_ball_self hr')

/-! ### 2. Injective Schwarz reflection from `Im → 0` (via `N62_4.exists_window_reflection` + `FieldLawler`) -/

theorem exists_schwarz_inj_extension_of_im_zero {Φ : ℂ → ℂ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℂ Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (him_pos : ∀ z ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (Φ z).im)
    (hinj : InjOn Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H))
    (him0 : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0)) :
    ∃ Φ_ext : ℂ → ℂ,
      DifferentiableOn ℂ Φ_ext (Metric.ball (x₀ : ℂ) δ) ∧
      EqOn Φ_ext Φ (Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im = 0 → (Φ_ext z).im = 0) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im < 0 → (Φ_ext z).im < 0) ∧
      InjOn Φ_ext (Metric.ball (x₀ : ℂ) δ) := by
  have hsym_ball : MapsTo conj (Metric.ball (x₀ : ℂ) δ) (Metric.ball (x₀ : ℂ) δ) := fun z hz =>
    QuantumZipper.CA.conj_mem_ball_ofReal hz
  have hlim' : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x₀ : ℂ) δ →
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 0) := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hy
    exact him0 y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨G, hGd, hGeq, hGreal, hGsym⟩ :=
    N62_4.exists_window_reflection Metric.isOpen_ball hsym_ball hdiff hlim'
  have hGneg : ∀ z ∈ Metric.ball (x₀ : ℂ) δ, z.im < 0 → (G z).im < 0 := fun z hz hneg => by
    have hcz : conj z ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
      ⟨hsym_ball hz, by change 0 < (conj z).im; simp [hneg]⟩
    have hpos : 0 < (G (conj z)).im := hGeq hcz ▸ him_pos (conj z) hcz
    rw [hGsym z hz, Complex.conj_im] at hpos
    linarith
  -- Real derivative `t ↦ (deriv G t).re` is continuous and nonzero on `Ioo (x₀ - δ) (x₀ + δ)`,
  -- hence has constant sign, making `t ↦ (G t).re` strictly monotone and therefore injective!
  have hIoo_ball : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (t : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hderiv_nz : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (deriv G (t : ℂ)).re ≠ 0 := fun t ht => by
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) (hIoo_ball t ht)
    have him0_d : (deriv G (t : ℂ)).im = 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_real hr (hGd.mono hrsub) fun z hz => hGsym z (hrsub hz)
    have hne : deriv G (t : ℂ) ≠ 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero hr (hGd.mono hrsub)
        (hGreal (t : ℂ) (hIoo_ball t ht) (by simp))
        (fun z hz => hGeq ⟨hrsub hz.2, hz.1⟩ ▸ him_pos z ⟨hrsub hz.2, hz.1⟩)
    intro hre0
    exact hne (Complex.ext hre0 him0_d)
  have hreal_deriv : ∀ t ∈ Ioo (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun s : ℝ => (G (s : ℂ)).re) (deriv G (t : ℂ)).re t := fun t ht => by
    have hdG : HasDerivAt G (deriv G (t : ℂ)) (t : ℂ) :=
      (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds (hIoo_ball t ht))).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => G (s : ℂ)) (deriv G (t : ℂ)) t := by
      simpa using hdG.comp_ofReal
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp)
  have hderiv_cont : ContinuousOn (fun s : ℝ => (deriv G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    intro t ht
    have ha : AnalyticAt ℂ G (t : ℂ) := hGd.analyticAt (Metric.isOpen_ball.mem_nhds (hIoo_ball t ht))
    exact (ha.deriv.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hsign_const : (∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < (deriv G (t : ℂ)).re) ∨
      (∀ t ∈ Ioo (x₀ - δ) (x₀ + δ), (deriv G (t : ℂ)).re < 0) := by
    have h0_mem : x₀ ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hderiv_nz x₀ h0_mem) with hneg0 | hpos0
    · right; intro t ht; by_contra hge; push_neg at hge
      have hpos : 0 < (deriv G (t : ℂ)).re := lt_of_le_of_ne hge (hderiv_nz t ht).symm
      rcases le_total x₀ t with hle | hle
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le h0_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩) ⟨hneg0.le, hpos.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le h0_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 h0_mem.2⟩) ⟨hneg0.le, hpos.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 h0_mem.2⟩ hc0
    · left; intro t ht; by_contra hle; push_neg at hle
      have hneg : (deriv G (t : ℂ)).re < 0 := lt_of_le_of_ne hle (hderiv_nz t ht)
      rcases le_total x₀ t with hle' | hle'
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle'
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le h0_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩) ⟨hneg.le, hpos0.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le h0_mem.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle'
          (hderiv_cont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 h0_mem.2⟩) ⟨hneg.le, hpos0.le⟩
        exact hderiv_nz c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 h0_mem.2⟩ hc0
  have hreal_inj : InjOn (fun s : ℝ => (G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) := by
    have hcont_re : ContinuousOn (fun s : ℝ => (G (s : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) :=
      fun t ht => (hreal_deriv t ht).continuousAt.continuousWithinAt
    rcases hsign_const with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont_re fun t ht => by
        rw [(hreal_deriv t (interior_subset ht)).deriv]; exact hpos t (interior_subset ht)).injOn
    · exact (strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont_re fun t ht => by
        rw [(hreal_deriv t (interior_subset ht)).deriv]; exact hneg t (interior_subset ht)).injOn
  have hGinj : InjOn G (Metric.ball (x₀ : ℂ) δ) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rcases lt_trichotomy z₁.im 0 with hn1 | h01 | hp1
    · have him1 : (G z₁).im < 0 := hGneg z₁ hz₁ hn1
      have hn2 : z₂.im < 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · exact h
        · rw [heq, hGreal z₂ hz₂ h] at him1; exact absurd him1 (lt_irrefl 0)
        · have := hGeq ⟨hz₂, h⟩ ▸ him_pos z₂ ⟨hz₂, h⟩; rw [← heq] at this; linarith
      have hcz : G (conj z₁) = G (conj z₂) := by rw [hGsym z₁ hz₁, hGsym z₂ hz₂, heq]
      have h1 : conj z₁ ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
        ⟨hsym_ball hz₁, by change 0 < (conj z₁).im; simp [hn1]⟩
      have h2 : conj z₂ ∈ Metric.ball (x₀ : ℂ) δ ∩ QuantumZipper.H :=
        ⟨hsym_ball hz₂, by change 0 < (conj z₂).im; simp [hn2]⟩
      rw [hGeq h1, hGeq h2] at hcz
      have := hinj h1 h2 hcz
      simpa using congrArg conj this
    · have him1 : (G z₁).im = 0 := hGreal z₁ hz₁ h01
      have h02 : z₂.im = 0 := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · have := hGneg z₂ hz₂ h; rw [← heq, him1] at this; exact absurd this (lt_irrefl 0)
        · exact h
        · have := hGeq ⟨hz₂, h⟩ ▸ him_pos z₂ ⟨hz₂, h⟩; rw [← heq, him1] at this; exact absurd this (lt_irrefl 0)
      have hz1_r : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [h01])
      have hz2_r : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simp [h02])
      have ht1 : z₁.re ∈ Ioo (x₀ - δ) (x₀ + δ) := by
        rw [hz1_r, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz₁
        exact ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩
      have ht2 : z₂.re ∈ Ioo (x₀ - δ) (x₀ + δ) := by
        rw [hz2_r, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz₂
        exact ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩
      have hre_eq : z₁.re = z₂.re := hreal_inj ht1 ht2 (by rw [← hz1_r, ← hz2_r, heq])
      exact Complex.ext hre_eq (h01.trans h02.symm)
    · have him1 : 0 < (G z₁).im := hGeq ⟨hz₁, hp1⟩ ▸ him_pos z₁ ⟨hz₁, hp1⟩
      have hp2 : 0 < z₂.im := by
        rcases lt_trichotomy z₂.im 0 with h | h | h
        · have := hGneg z₂ hz₂ h; rw [← heq] at this; linarith
        · rw [heq, hGreal z₂ hz₂ h] at him1; exact absurd him1 (lt_irrefl 0)
        · exact h
      rw [hGeq ⟨hz₁, hp1⟩, hGeq ⟨hz₂, hp2⟩] at heq
      exact hinj ⟨hz₁, hp1⟩ ⟨hz₂, hp2⟩ heq
  exact ⟨G, hGd, hGeq, hGreal, hGneg, hGinj⟩

/-! ### 3. Rotated Möbius local-disk chart at a dense countable Pythagorean pole direction `u ∈ S¹` -/

/-- Countable dense family of rational unit-circle directions `(p^2 - q^2 + 2pq i) / (p^2 + q^2)`. -/
abbrev PythDir := {pq : ℤ × ℤ // pq.1 ≠ 0 ∨ pq.2 ≠ 0}

def pythUnit (d : PythDir) : ℂ :=
  let p : ℝ := (d.1.1 : ℝ)
  let q : ℝ := (d.1.2 : ℝ)
  ⟨(p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2), (2 * p * q) / (p ^ 2 + q ^ 2)⟩

theorem pythUnit_denom_pos (d : PythDir) : 0 < (d.1.1 : ℝ) ^ 2 + (d.1.2 : ℝ) ^ 2 := by
  rcases d.2 with hp | hq
  · have : (d.1.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hp; positivity
  · have : (d.1.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq; positivity

theorem norm_pythUnit (d : PythDir) : ‖pythUnit d‖ = 1 := by
  have hd : 0 < (d.1.1 : ℝ) ^ 2 + (d.1.2 : ℝ) ^ 2 := pythUnit_denom_pos d
  rw [← sq_eq_one_iff.mpr (Or.inl rfl) |> fun _ => sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp [pythUnit]
  field_simp [hd.ne']
  ring

theorem pythUnit_ne_zero (d : PythDir) : pythUnit d ≠ 0 := by
  intro h; have := norm_pythUnit d; rw [h, norm_zero] at this; norm_num at this

/-- Density of `pythUnit` on the unit circle `S¹`: for any `u : ℂ` with `‖u‖ = 1` and `ε > 0`,
there exists `d : PythDir` with `‖pythUnit d - u‖ < ε`. -/
theorem exists_pythUnit_near {u : ℂ} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : PythDir, ‖pythUnit d - u‖ < ε := by
  by_cases hneg1 : u = -1
  · refine ⟨⟨(0, 1), Or.inr one_ne_zero⟩, ?_⟩
    have h1 : pythUnit ⟨(0, 1), Or.inr one_ne_zero⟩ = -1 := by
      apply Complex.ext <;> simp [pythUnit]
    rw [h1, hneg1, sub_self, norm_zero]; exact hε
  · -- Stereographic parameter `t = u.im / (1 + u.re)` satisfies `(1 - t^2)/(1 + t^2) + i * 2t/(1 + t^2) = u`!
    have hre_gt : -1 < u.re := by
      have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sq] using this
      have hge : -1 ≤ u.re := by nlinarith
      refine lt_of_le_of_ne hge fun h => hneg1 ?_
      have him0 : u.im = 0 := by nlinarith
      exact Complex.ext h.symm (by simpa using him0)
    let t : ℝ := u.im / (1 + u.re)
    let σ : ℝ → ℂ := fun s => ⟨(1 - s ^ 2) / (1 + s ^ 2), (2 * s) / (1 + s ^ 2)⟩
    have hσ_t : σ t = u := by
      have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := congrArg (· ^ 2) hu; rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa [sq] using this
      have hden1 : 1 + u.re ≠ 0 := by linarith
      have hden2 : 1 + t ^ 2 ≠ 0 := by positivity
      apply Complex.ext <;> dsimp [σ, t] <;> field_simp [hden1, hden2] <;> nlinarith
    have hσ_cont : Continuous σ := by
      have h1 : Continuous fun s : ℝ => (1 - s ^ 2) / (1 + s ^ 2) :=
        (continuous_const.sub (continuous_pow 2)).div (continuous_const.add (continuous_pow 2)) fun s => by positivity
      have h2 : Continuous fun s : ℝ => (2 * s) / (1 + s ^ 2) :=
        (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2)) fun s => by positivity
      exact Complex.continuous_ofReal.comp h1 |>.add ((Complex.continuous_ofReal.comp h2).mul continuous_const) |>
        fun hc => hc.congr fun s => by apply Complex.ext <;> simp [σ]
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 hσ_cont.continuousAt ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    let p : ℤ := (r.den : ℤ)
    let q : ℤ := r.num
    have hp_ne : p ≠ 0 := Int.natCast_ne_zero.2 r.den_nz
    let d : PythDir := ⟨(p, q), Or.inl hp_ne⟩
    have hd_eq : pythUnit d = σ (r : ℝ) := by
      have hp' : (p : ℝ) ≠ 0 := Int.cast_ne_zero.2 hp_ne
      have hr_eq : (r : ℝ) = (q : ℝ) / (p : ℝ) := by
        rw [Rat.cast_def]; rfl
      have hden1 : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≠ 0 := (pythUnit_denom_pos d).ne'
      have hden2 : 1 + ((r : ℝ)) ^ 2 ≠ 0 := by positivity
      apply Complex.ext <;> dsimp [pythUnit, σ, d] <;> rw [hr_eq] <;> field_simp [hp', hden1, hden2] <;> ring
    refine ⟨d, ?_⟩
    rw [hd_eq, ← hσ_t, ← dist_eq_norm]
    exact hδ_sub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)

/-- Rigid rotation around `D.center` sending `D.pole u := D.center + D.rad * u` to `D.northPole`. -/
def rotPole (D : SepDisk) (u : ℂ) : ℂ := D.center + (D.rad : ℂ) * u

def rotToNorth (D : SepDisk) (u : ℂ) (z : ℂ) : ℂ :=
  D.center + (Complex.I * u⁻¹) * (z - D.center)

def rotFromNorth (D : SepDisk) (u : ℂ) (w : ℂ) : ℂ :=
  D.center + (-Complex.I * u) * (w - D.center)

def rotCompactBase (D : SepDisk) (u : ℂ) : Set ℂ :=
  D.cball \ Metric.ball (rotPole D u) (D.δ : ℝ)

def rotMobiusDiskToH (D : SepDisk) (u : ℂ) (z : ℂ) : ℂ :=
  mobiusDiskToH D.center D.rad (rotToNorth D u z)

def rotMobiusHToDisk (D : SepDisk) (u : ℂ) (ζ : ℂ) : ℂ :=
  rotFromNorth D u (mobiusHToDisk D.center D.rad ζ)

theorem norm_rotToNorth_sub (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    ‖rotToNorth D u z - D.center‖ = ‖z - D.center‖ := by
  simp [rotToNorth, norm_mul, hu]

theorem norm_rotFromNorth_sub (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    ‖rotFromNorth D u w - D.center‖ = ‖w - D.center‖ := by
  simp [rotFromNorth, norm_mul, hu]

theorem rotFromNorth_rotToNorth (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    rotFromNorth D u (rotToNorth D u z) = z := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotFromNorth, rotToNorth, add_sub_cancel_left]
  have h1 : (-Complex.I * u) * (Complex.I * u⁻¹) = 1 := by
    calc (-Complex.I * u) * (Complex.I * u⁻¹) = (-(Complex.I * Complex.I)) * (u * u⁻¹) := by ring
      _ = 1 * 1 := by rw [Complex.I_mul_I, neg_neg, mul_inv_cancel₀ hne]
      _ = 1 := one_mul 1
  rw [← mul_assoc, h1, one_mul, add_sub_cancel]

theorem rotToNorth_rotFromNorth (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    rotToNorth D u (rotFromNorth D u w) = w := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotToNorth, rotFromNorth, add_sub_cancel_left]
  have h1 : (Complex.I * u⁻¹) * (-Complex.I * u) = 1 := by
    calc (Complex.I * u⁻¹) * (-Complex.I * u) = (-(Complex.I * Complex.I)) * (u⁻¹ * u) := by ring
      _ = 1 * 1 := by rw [Complex.I_mul_I, neg_neg, inv_mul_cancel₀ hne]
      _ = 1 := one_mul 1
  rw [← mul_assoc, h1, one_mul, add_sub_cancel]

theorem rotToNorth_pole (D : SepDisk) {u : ℂ} (hu : ‖u‖ = 1) :
    rotToNorth D u (rotPole D u) = D.northPole := by
  have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  simp only [rotToNorth, rotPole, SepDisk.northPole, add_sub_cancel_left]
  congr 1
  calc Complex.I * u⁻¹ * ((D.rad : ℂ) * u) = (D.rad : ℂ) * Complex.I * (u⁻¹ * u) := by ring
    _ = (D.rad : ℂ) * Complex.I := by rw [inv_mul_cancel₀ hne, mul_one]

theorem rotMobiusDiskToH_im_pos {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ}
    (hz : z ∈ D.ball) : rotMobiusDiskToH D u z ∈ QuantumZipper.H := by
  apply mobiusDiskToH_im_pos hDv.1
  rw [Metric.mem_ball, dist_eq_norm, norm_rotToNorth_sub D hu]
  simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm] using hz

theorem rotMobiusHToDisk_mem_ball {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) {ζ : ℂ}
    (hζ : ζ ∈ QuantumZipper.H) : rotMobiusHToDisk D u ζ ∈ D.ball := by
  rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotMobiusHToDisk, norm_rotFromNorth_sub D hu]
  simpa [Metric.mem_ball, dist_eq_norm] using mobiusHToDisk_mem_ball hDv.1 hζ

theorem rotMobiusHToDisk_rotMobiusDiskToH {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {z : ℂ} (hz : z ≠ rotPole D u) : rotMobiusHToDisk D u (rotMobiusDiskToH D u z) = z := by
  have hne : rotToNorth D u z ≠ D.northPole := fun h =>
    hz (by rw [← rotFromNorth_rotToNorth D hu z, h, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu])
  rw [rotMobiusHToDisk, rotMobiusDiskToH, mobiusHToDisk_mobiusDiskToH hDv.1 hne,
    rotFromNorth_rotToNorth D hu]

theorem rotMobiusDiskToH_rotMobiusHToDisk {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {ζ : ℂ} (hζ : ζ ≠ -Complex.I) : rotMobiusDiskToH D u (rotMobiusHToDisk D u ζ) = ζ := by
  rw [rotMobiusDiskToH, rotMobiusHToDisk, rotToNorth_rotFromNorth D hu,
    mobiusDiskToH_mobiusHToDisk hDv.1 hζ]

theorem isCompact_rotCompactBase (D : SepDisk) (u : ℂ) : IsCompact (rotCompactBase D u) :=
  (isCompact_closedBall _ _).diff Metric.isOpen_ball

theorem rotPole_notMem_rotCompactBase {D : SepDisk} (hDv : D.valid) (u : ℂ) :
    rotPole D u ∉ rotCompactBase D u :=
  fun h => h.2 (Metric.mem_ball_self hDv.2.2.1)

theorem continuousOn_rotMobiusDiskToH {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {S : Set ℂ} (hS : rotPole D u ∉ S) : ContinuousOn (rotMobiusDiskToH D u) S := by
  have hrot_c : Continuous (rotToNorth D u) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  refine (continuousOn_mobiusDiskToH hDv.1 ?_).comp hrot_c.continuousOn (mapsTo_image _ _)
  rintro ⟨z, hzS, hzeq⟩
  exact hS (by
    have h1 := congrArg (rotFromNorth D u) hzeq
    rw [rotFromNorth_rotToNorth D hu, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu] at h1
    rwa [← h1])

theorem differentiableOn_rotMobiusHToDisk (D : SepDisk) (u : ℂ) :
    DifferentiableOn ℂ (rotMobiusHToDisk D u) QuantumZipper.H := by
  have h1 : Differentiable ℂ (rotFromNorth D u) :=
    (differentiable_const _).add ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
  exact h1.differentiableOn.comp (differentiableOn_mobiusHToDisk D.center D.rad) (mapsTo_univ _ _)

/-- Preconnectedness of `rotMobiusDiskToH D u '' (rotCompactBase D u ∩ track) ∪ lowerHalf`. -/
theorem isPreconnected_rotMobius_track_union_lowerHalf {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {s : ℝ≥0} {η : ℝ≥0 → ℂ} (hcont : Continuous η) (h0 : η 0 = 0)
    (hdisj : Disjoint (η '' Icc 0 s) (Metric.closedBall (rotPole D u) D.δ)) :
    IsPreconnected
      ((rotMobiusDiskToH D u '' (rotCompactBase D u ∩ (η '' Icc 0 s))) ∪ Restart.lowerHalf) := by
  -- Transport `η` via `R := rotToNorth D u`! Notice `R (η 0) ∉ D.ball` (same proof as `isPreconnected_mobius_track_union_lowerHalf`).
  -- Actually `isPreconnected_mobius_track_union_lowerHalf` only uses `η 0 ∉ D.ball`; let's prove directly by
  -- checking `rotToNorth D u '' (rotCompactBase D u ∩ η '' Icc 0 s) = D.compactBase ∩ (rotToNorth D u ∘ η) '' Icc 0 s`!
  let K := rotMobiusDiskToH D u '' (rotCompactBase D u ∩ (η '' Icc 0 s))
  have hconn_pt : ∀ w ∈ K, ∃ S : Set ℂ, S ⊆ K ∪ Restart.lowerHalf ∧
      IsPreconnected S ∧ w ∈ S ∧ (S ∩ Restart.lowerHalf).Nonempty := by
    rintro _ ⟨z, ⟨hz_base, t, ht, rfl⟩, rfl⟩
    by_cases hball : η t ∈ D.ball
    · have h0_out : η 0 ∉ D.ball := fun h => by
        have hH : η 0 ∈ QuantumZipper.H := D.cball_subset_H hDv (Metric.ball_subset_closedBall h)
        change 0 < (η 0).im at hH; rw [h0, Complex.zero_im] at hH; exact lt_irrefl 0 hH
      let A : Set ℝ≥0 := {v ∈ Icc 0 t | η v ∉ D.ball}
      have hAcl : IsClosed A := isClosed_Icc.inter (Metric.isOpen_ball.isClosed_compl.preimage hcont)
      have hAne : A.Nonempty := ⟨0, ⟨le_rfl, zero_le⟩, h0_out⟩
      have hAbdd : BddAbove A := ⟨t, fun _ hv => hv.1.2⟩
      let t₀ : ℝ≥0 := sSup A
      have ht₀_mem : t₀ ∈ A := hAcl.csSup_mem hAne hAbdd
      have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun heq => ht₀_mem.2 (heq ▸ hball)
      have hIoc_ball : ∀ v ∈ Ioc t₀ t, η v ∈ D.ball := fun v hv => by
        by_contra hnot; exact hv.1.not_ge (le_csSup hAbdd ⟨⟨zero_le, hv.2⟩, hnot⟩)
      have hIcc_cball : ∀ v ∈ Icc t₀ t, η v ∈ D.cball := fun v hv => by
        rcases eq_or_lt_of_le hv.1 with rfl | hlt
        · have hlim : Tendsto η (𝓝[Ioc t₀ t] t₀) (𝓝 (η t₀)) :=
            hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hne : (𝓝[Ioc t₀ t] t₀).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot]
            exact mem_closure_iff_seq_limit.2
              ⟨fun n => t₀ + ⟨min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)),
                  le_min (sub_nonneg.2 ht₀_lt.le) (by positivity)⟩,
                fun n => ⟨lt_add_of_pos_right t₀ (by
                    exact_mod_cast lt_min (sub_pos.2 ht₀_lt) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)),
                  by rw [← NNReal.coe_le_coe]; change (t₀ : ℝ) + min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)) ≤ t
                     linarith [min_le_left ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1))]⟩,
                by refine NNReal.tendsto_coe.1 ?_
                   have h1 : Tendsto (fun n : ℕ => (t₀ : ℝ) + min ((t : ℝ) - t₀) (1 / ((n : ℝ) + 1)))
                       atTop (𝓝 ((t₀ : ℝ) + 0)) :=
                     tendsto_const_nhds.add (squeeze_zero (fun _ => le_min (sub_nonneg.2 ht₀_lt.le) (by positivity))
                       (fun _ => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat)
                   rwa [add_zero] at h1⟩
          exact Metric.isClosed_closedBall.mem_of_tendsto hlim
            (eventually_mem_nhdsWithin.mono fun v hv => Metric.ball_subset_closedBall (hIoc_ball v hv))
        · exact Metric.ball_subset_closedBall (hIoc_ball v ⟨hlt, hv.2⟩)
      have hIcc_base : ∀ v ∈ Icc t₀ t, η v ∈ rotCompactBase D u := fun v hv =>
        ⟨hIcc_cball v hv, fun hnp =>
          Set.disjoint_left.1 hdisj ⟨v, ⟨zero_le, hv.2.trans ht.2⟩, rfl⟩
            (Metric.ball_subset_closedBall hnp)⟩
      have ht₀_sph : rotToNorth D u (η t₀) ∈ Metric.sphere D.center D.rad := by
        rw [Metric.mem_sphere, dist_eq_norm, norm_rotToNorth_sub D hu]
        have hle : ‖η t₀ - D.center‖ ≤ (D.rad : ℝ) := by simpa [SepDisk.cball, Metric.mem_closedBall, dist_eq_norm] using hIcc_cball t₀ ⟨le_rfl, ht₀_lt.le⟩
        have hge : (D.rad : ℝ) ≤ ‖η t₀ - D.center‖ := by
          have := ht₀_mem.2; simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm, not_lt] using this
        exact le_antisymm hle hge
      have ht₀_ne : rotToNorth D u (η t₀) ≠ D.northPole := fun heq => by
        have h1 : η t₀ = rotPole D u := by
          rw [← rotFromNorth_rotToNorth D hu (η t₀), heq, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu]
        exact (hIcc_base t₀ ⟨le_rfl, ht₀_lt.le⟩).2 (h1 ▸ Metric.mem_ball_self hDv.2.2.1)
      have hlow : rotMobiusDiskToH D u (η t₀) ∈ Restart.lowerHalf :=
        mobiusDiskToH_mem_lowerHalf_of_sphere hDv.1 ht₀_sph ht₀_ne
      refine ⟨rotMobiusDiskToH D u '' (η '' Icc t₀ t), ?_, ?_,
        ⟨η t, ⟨t, ⟨ht₀_lt.le, le_rfl⟩, rfl⟩, rfl⟩,
        ⟨rotMobiusDiskToH D u (η t₀), ⟨η t₀, ⟨t₀, ⟨le_rfl, ht₀_lt.le⟩, rfl⟩, rfl⟩, hlow⟩⟩
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact Or.inl ⟨η v, ⟨hIcc_base v hv, ⟨v, ⟨zero_le, hv.2.trans ht.2⟩, rfl⟩⟩, rfl⟩
      · exact (isPreconnected_Icc.image η hcont.continuousOn).image _
          ((continuousOn_rotMobiusDiskToH hDv hu (rotPole_notMem_rotCompactBase hDv u)).mono
            fun _ ⟨v, hv, hve⟩ => hve ▸ hIcc_base v hv)
    · have hsph : rotToNorth D u (η t) ∈ Metric.sphere D.center D.rad := by
        rw [Metric.mem_sphere, dist_eq_norm, norm_rotToNorth_sub D hu]
        have hle : ‖η t - D.center‖ ≤ (D.rad : ℝ) := by simpa [SepDisk.cball, Metric.mem_closedBall, dist_eq_norm] using hz_base.1
        have hge : (D.rad : ℝ) ≤ ‖η t - D.center‖ := by simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm, not_lt] using hball
        exact le_antisymm hle hge
      have hne : rotToNorth D u (η t) ≠ D.northPole := fun heq => by
        have h1 : η t = rotPole D u := by
          rw [← rotFromNorth_rotToNorth D hu (η t), heq, ← rotToNorth_pole D hu, rotFromNorth_rotToNorth D hu]
        exact hz_base.2 (h1 ▸ Metric.mem_ball_self hDv.2.2.1)
      have hlow : rotMobiusDiskToH D u (η t) ∈ Restart.lowerHalf :=
        mobiusDiskToH_mem_lowerHalf_of_sphere hDv.1 hsph hne
      exact ⟨{rotMobiusDiskToH D u (η t)}, singleton_subset_iff.2 (Or.inr hlow),
        isPreconnected_singleton, rfl, ⟨_, rfl, hlow⟩⟩
  -- Union of `lowerHalf` with preconnected sets each intersecting `lowerHalf` is preconnected!
  have hlow_pre : IsPreconnected Restart.lowerHalf := (convex_halfSpace_im_le 0).isPreconnected
  intro U V hUo hVo hsub hU hV
  by_cases hLU : (Restart.lowerHalf ∩ U).Nonempty
  · by_cases hLV : (Restart.lowerHalf ∩ V).Nonempty
    · obtain ⟨z, hzL, hzU, hzV⟩ := hlow_pre U V hUo hVo (subset_union_right.trans hsub) hLU hLV
      exact ⟨z, Or.inr hzL, hzU, hzV⟩
    · obtain ⟨w, hw, hwV⟩ := hV
      rcases hw with hwK | hwL
      · obtain ⟨S, hSK, hSpre, hwS, ⟨y, hyS, hyL⟩⟩ := hconn_pt w hwK
        have hyU : y ∈ U := (hsub (Or.inr hyL)).resolve_right fun hyV => hLV ⟨y, hyL, hyV⟩
        obtain ⟨z, hzS, hzU, hzV⟩ := hSpre U V hUo hVo (hSK.trans hsub) ⟨y, hyS, hyU⟩ ⟨w, hwS, hwV⟩
        exact ⟨z, hSK hzS, hzU, hzV⟩
      · exact (hLV ⟨w, hwL, hwV⟩).elim
  · obtain ⟨w, hw, hwU⟩ := hU
    rcases hw with hwK | hwL
    · obtain ⟨S, hSK, hSpre, hwS, ⟨y, hyS, hyL⟩⟩ := hconn_pt w hwK
      have hyV : y ∈ V := (hsub (Or.inr hyL)).resolve_left fun hyU => hLU ⟨y, hyL, hyU⟩
      obtain ⟨z, hzS, hzU, hzV⟩ := hSpre U V hUo hVo (hSK.trans hsub) ⟨w, hwS, hwU⟩ ⟨y, hyS, hyV⟩
      exact ⟨z, hSK hzS, hzU, hzV⟩
    · exact (hLU ⟨w, hwL, hwU⟩).elim

/-- Rotated version of `concrete_localDisk_oddAcross`: for ANY valid `D : SepDisk`, ANY unit
`u : ℂ` (`‖u‖ = 1`), and ANY `(x₀, ρ)` with `0 < ρ ≤ 1`, constructs measurable `(f_loc, E_good)`
yielding `oddAcross u' (hvalue (M_u g - M₁ g) ∘ f_loc (A_u g))` a.s. on equal-window events! -/
theorem rot_concrete_localDisk_oddAcross {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A₁ A_u : HField → Window} {M₁ M_u : HField → HField}
    (hA₁_m : Measurable A₁) (hAu_m : Measurable A_u)
    (hA₁_sub : ∀ g, points (A₁ g) ⊆ H) (hAu_sub : ∀ g, points (A_u g) ⊆ H)
    (hLM₁ : LocalMean (Background.proper hWin m) P id A₁ M₁)
    (hLM_u : LocalMean (Background.proper hWin m) P id A_u M_u)
    (hAu_le : ∀ᵐ g ∂P, A_u g ≤ A₁ g)
    (hR_bound : ∀ᵐ g ∂P, ∃ R : ℝ, 0 ≤ R ∧
      (∀ z ∈ H, R < ‖z‖ → z ∈ points (A₁ g)) ∧ (∀ z ∈ H, R < ‖z‖ → z ∈ points (A_u g)))
    {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) (x₀ ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (f_loc : Window → ℂ → ℂ) (E_good : Set Window),
      (∀ W : Window,
        let K_W := rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) →
        W ∈ E_good) ∧
      (∀ W : Window,
        let K_W := rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)
        IsPreconnected (K_W ∪ Restart.lowerHalf) →
        ∀ z ∈ halfDisk ρ,
          rotMobiusDiskToH D u (f_loc W z) ∈ QuantumZipper.H \ Restart.fillH K_W ∧
          ConformalImage.mapOut (Restart.fillH K_W) (rotMobiusDiskToH D u (f_loc W z)) = z + (x₀ : ℂ)) ∧
      (∀ W : Window, ∀ z ∈ halfDisk ρ, f_loc W z ∈ D.ball) ∧
      (∀ᵐ g ∂P, points (A₁ g) ∩ D.cball = points (A_u g) ∩ D.cball →
        A₁ g ∈ E_good →
        ∀ r' ∈ Ioo 0 ρ, oddAcross r' (hvalue (M_u g - M₁ g) ∘ f_loc (A_u g))) := by
  -- Mirror `exists_concrete_localDisk_chart` with `rotCompactBase D u` and `rotMobiusDiskToH D u`!
  let K_D : Window → Set ℂ := fun W => rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)
  have hKD_cpt : ∀ W, IsCompact (K_D W) := fun W =>
    ((isCompact_rotCompactBase D u).diff W.isOpen).image_of_continuousOn
      ((continuousOn_rotMobiusDiskToH hDv hu (rotPole_notMem_rotCompactBase hDv u)).mono diff_subset)
  have hKD_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → K_D W₁ = K_D W₂ := by
    intro W₁ W₂ heq; congr 1; ext z; simp only [mem_diff]
    exact ⟨fun ⟨hb, hn⟩ => ⟨hb, fun h2 => hn (heq.symm ▸ ⟨h2, hb.1⟩).1⟩,
      fun ⟨hb, hn⟩ => ⟨hb, fun h1 => hn (heq ▸ ⟨h1, hb.1⟩).1⟩⟩
  -- Continuous extension `μ_ext` of `rotMobiusDiskToH D u` agreeing on `rotCompactBase D u`:
  let μ_ext : ℂ → ℂ := fun z =>
    if ‖z - rotPole D u‖ < (D.δ : ℝ) / 2 then 0 else rotMobiusDiskToH D u z
  have hKD_dyadic : Restart.IsDyadicHitMeasurable K_D := by
    -- Restrict via a continuous bump/radial clamp or simply use `isDyadicHitMeasurable_window_image` on `rotCompactBase D u`!
    -- Even cleaner: `rotToNorth D u` maps `rotCompactBase D u` to `D.compactBase`!
    -- Apply `isDyadicHitMeasurable_window_image` to a globally continuous extension of `rotMobiusDiskToH D u`
    -- (replacing `z` with `rotPole D u + max (D.δ / 2) ‖z - rotPole D u‖ * ...` via `N27_4OddActual`'s `clampedMobius`)!
    let clamp : ℂ → ℂ := fun z =>
      let v := rotToNorth D u z - D.northPole
      if ‖v‖ ≤ (D.δ : ℝ) / 2 then D.northPole + ((D.δ : ℝ) / 2 : ℂ) else rotToNorth D u z
    -- Even better: `K_D W = (mobiusDiskToH D.center D.rad ∘ rotToNorth D u) '' (rotCompactBase D u \ points W)`,
    -- and on `rotCompactBase D u`, `‖rotToNorth D u z - D.northPole‖ ≥ D.δ > D.δ / 2`, so any continuous
    -- function agreeing on `{‖w - D.northPole‖ ≥ D.δ}` works!
    let rad_clamp : ℂ → ℂ := fun z =>
      let w := rotToNorth D u z - D.northPole
      if ‖w‖ ≤ (D.δ : ℝ) then
        D.northPole + ((D.δ : ℝ) : ℂ) * (if w = 0 then 1 else w / (‖w‖ : ℂ))
      else rotToNorth D u z
    -- Simplest continuous extension: use `ContinuousOn` + `IsCompact.inter_right` directly in `IsDyadicHitMeasurable`!
    intro n k
    have hQ_cl : IsClosed (Restart.dyadicSquare n k) := (Restart.isCompact_dyadicSquare n k).isClosed
    have hpre_cl : IsClosed (rotCompactBase D u ∩ rotMobiusDiskToH D u ⁻¹' Restart.dyadicSquare n k) := by
      have hc := continuousOn_rotMobiusDiskToH hDv hu (rotPole_notMem_rotCompactBase hDv u)
      exact (isCompact_rotCompactBase D u).isClosed.inter_preimage_isClosed hc hQ_cl
    have hFK : IsCompact (rotCompactBase D u ∩ rotMobiusDiskToH D u ⁻¹' Restart.dyadicSquare n k) :=
      (isCompact_rotCompactBase D u).of_isClosed_subset hpre_cl inter_subset_left
    have heq : {W : Window | (Restart.dyadicSquare n k ∩ K_D W).Nonempty} =
        {W : Window | ((rotCompactBase D u ∩ rotMobiusDiskToH D u ⁻¹' Restart.dyadicSquare n k) \ points W).Nonempty} := by
      ext W; simp only [mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_image, mem_diff, mem_preimage, K_D]
      exact ⟨fun ⟨_, hwQ, z, ⟨hzF, hzW⟩, rfl⟩ => ⟨z, ⟨hzF, hwQ⟩, hzW⟩,
        fun ⟨z, ⟨hzF, hzQ⟩, hzW⟩ => ⟨rotMobiusDiskToH D u z, hzQ, z, ⟨hzF, hzW⟩, rfl⟩⟩
    rw [heq]
    exact measurableSet_window_compact_diff hFK
  let P_pre : Set Window := {W | IsPreconnected (K_D W ∪ Restart.lowerHalf)}
  have hP_pre_m : MeasurableSet P_pre := measurableSet_isPreconnected_dyadic hKD_dyadic hKD_cpt
  let K_safe : Window → Set ℂ := fun W => if W ∈ P_pre then K_D W else ∅
  have hKs_cpt : ∀ W, IsCompact (K_safe W) := fun W => by dsimp [K_safe]; split_ifs; exact hKD_cpt W; exact isCompact_empty
  have hKs_pre : ∀ W, IsPreconnected (K_safe W ∪ Restart.lowerHalf) := fun W => by
    dsimp [K_safe]; split_ifs with h; exact h; rw [empty_union]; exact (convex_halfSpace_im_le 0).isPreconnected
  have hKs_dyadic : Restart.IsDyadicHitMeasurable K_safe := fun n k => by
    have heq : {W : Window | (Restart.dyadicSquare n k ∩ K_safe W).Nonempty} =
        P_pre ∩ {W : Window | (Restart.dyadicSquare n k ∩ K_D W).Nonempty} := by
      ext W; simp only [mem_setOf_eq, mem_inter_iff, K_safe]
      by_cases h : W ∈ P_pre <;> simp [h]
    rw [heq]; exact hP_pre_m.inter (hKD_dyadic n k)
  obtain ⟨invK, hinvK_m, hinvK_spec, _⟩ :=
    measurable_mapOut_inv_of_dyadic hKs_dyadic hKs_cpt hKs_pre
  let f_loc : Window → ℂ → ℂ := fun W z =>
    if z ∈ halfDisk ρ then rotMobiusHToDisk D u (invK W (z + (x₀ : ℂ))) else D.center
  have hf_loc_m : Measurable f_loc := by
    rw [measurable_pi_iff]; intro z
    by_cases hz : z ∈ halfDisk ρ
    · have heq : (fun W => f_loc W z) = fun W => rotMobiusHToDisk D u (invK W (z + (x₀ : ℂ))) :=
        funext fun W => if_pos hz
      rw [heq]
      have hmob_m : Measurable (rotMobiusHToDisk D u) := by
        unfold rotMobiusHToDisk rotFromNorth mobiusHToDisk
        exact measurable_const.add (measurable_const.mul ((measurable_const.add
          (measurable_const.mul ((measurable_id.sub measurable_const).div (measurable_id.add measurable_const)))).sub
          measurable_const))
      exact hmob_m.comp ((measurable_pi_apply (z + (x₀ : ℂ))).comp hinvK_m)
    · have heq : (fun W => f_loc W z) = fun _ => D.center := funext fun W => if_neg hz
      rw [heq]; exact measurable_const
  have hf_loc_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → f_loc W₁ = f_loc W₂ := by
    intro W₁ W₂ heq
    have hKeq : K_D W₁ = K_D W₂ := hKD_dep W₁ W₂ heq
    have hKs_eq : K_safe W₁ = K_safe W₂ := by simp only [K_safe, P_pre, mem_setOf_eq, hKeq]
    funext z; dsimp only [f_loc]; split_ifs with hz
    · have hwH : z + (x₀ : ℂ) ∈ QuantumZipper.H := by change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1
      have hB := Restart.isHPHull_fillH_of_isPreconnected (hKs_cpt W₁) (hKs_pre W₁)
      have h1 := hinvK_spec W₁ _ hwH
      have h2 := hinvK_spec W₂ _ hwH
      rw [← hKs_eq] at h2
      rw [(ConformalImage.isMapOut_mapOut hB).1.2.injOn h1.1 h2.1 (h1.2.trans h2.2.symm)]
    · rfl
  let Q_hd : Set (ℚ × ℚ) := {p | (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) ∈ halfDisk ρ}
  let qPt (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
  let E_good : Set Window :=
    P_pre ∩ ⋂ p : Q_hd, {W | f_loc W (qPt p.1) ∈ Metric.closedBall D.center ((D.rad : ℝ) / 2)}
  have hE_good_m : MeasurableSet E_good :=
    hP_pre_m.inter (MeasurableSet.iInter fun p =>
      ((measurable_pi_apply (qPt p.1)).comp hf_loc_m) Metric.isClosed_closedBall.measurableSet)
  have hE_good_dep : ∀ W₁ W₂ : Window, points W₁ ∩ D.cball = points W₂ ∩ D.cball → (W₁ ∈ E_good ↔ W₂ ∈ E_good) := by
    intro W₁ W₂ heq; simp only [E_good, P_pre, mem_inter_iff, mem_setOf_eq, mem_iInter,
      hKD_dep W₁ W₂ heq, hf_loc_dep W₁ W₂ heq]
  have hinv_di : ∀ W ∈ P_pre, DifferentiableOn ℂ (invK W) QuantumZipper.H ∧ InjOn (invK W) QuantumZipper.H := fun W hW => by
    have hB := Restart.isHPHull_fillH_of_isPreconnected (hKs_cpt W) (hKs_pre W)
    have hconf := (ConformalImage.isMapOut_mapOut hB).1
    have hinv_c := SupercriticalConformalCovariance.inverse_conformal hconf
    have heq_H : EqOn (invK W) (Function.invFunOn (ConformalImage.mapOut (Restart.fillH (K_safe W)))
        (QuantumZipper.H \ Restart.fillH (K_safe W))) QuantumZipper.H := fun w hw =>
      hconf.2.injOn (hinvK_spec W w hw).1 (hinv_c.2.mapsTo hw) ((hinvK_spec W w hw).2.trans (hconf.2.rightInvOn_invFunOn hw).symm)
    exact ⟨hinv_c.1.congr fun w hw => heq_H hw, hinv_c.2.injOn.congr fun w hw => (heq_H hw).symm⟩
  have hE_maps : ∀ W ∈ E_good, MapsTo (f_loc W) (halfDisk ρ) (Metric.closedBall D.center ((D.rad : ℝ) / 2)) := by
    intro W ⟨hWpre, hWrat⟩ z hz
    have hcont_f : ContinuousOn (f_loc W) (halfDisk ρ) := by
      have hshiftH : MapsTo (fun w : ℂ => w + (x₀ : ℂ)) (halfDisk ρ) QuantumZipper.H := fun w hw => by
        change 0 < (w + (x₀ : ℂ)).im; simpa using hw.1
      have hinv_H : MapsTo (fun w => invK W (w + (x₀ : ℂ))) (halfDisk ρ) QuantumZipper.H := fun w hw =>
        (hinvK_spec W _ (hshiftH hw)).1.1
      exact ((differentiableOn_rotMobiusHToDisk D u).comp
        ((hinv_di W hWpre).1.comp (differentiableOn_id.add (differentiableOn_const _)) hshiftH) hinv_H).continuousOn.congr
        fun w hw => if_pos hw
    have hex_seq : ∀ n : ℕ, ∃ p : Q_hd, dist (qPt p.1) z < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 (N1_1.isOpen_H.inter Metric.isOpen_ball) z hz
      let η := min (δ / 4) (1 / (4 * ((n : ℝ) + 1)))
      have hη : 0 < η := lt_min (by positivity) (by positivity)
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - η < z.re + η by linarith)
      obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - η < z.im + η by linarith)
      have hdist : dist (qPt (qx, qy)) z < 2 * η := by
        calc dist (qPt (qx, qy)) z = ‖qPt (qx, qy) - z‖ := dist_eq_norm _ _
          _ ≤ |(qPt (qx, qy) - z).re| + |(qPt (qx, qy) - z).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = |(qx : ℝ) - z.re| + |(qy : ℝ) - z.im| := by simp [qPt]
          _ < η + η := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
          _ = 2 * η := by ring
      refine ⟨⟨(qx, qy), hδball (Metric.mem_ball.2 (hdist.trans_le
        (by linarith [min_le_left (δ / 4) (1 / (4 * ((n : ℝ) + 1)))])))⟩, hdist.trans_le ?_⟩
      have hle := min_le_right (δ / 4) (1 / (4 * ((n : ℝ) + 1)))
      have : 2 * (1 / (4 * ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    choose seq hseq using hex_seq
    have hlim_seq : Tendsto (fun n => qPt (seq n).1) atTop (𝓝[halfDisk ρ] z) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (hseq n).le) tendsto_one_div_add_atTop_nhds_zero_nat),
        Eventually.of_forall fun n => (seq n).2⟩
    exact Metric.isClosed_closedBall.mem_of_tendsto ((hcont_f z hz).tendsto.comp hlim_seq)
      (Eventually.of_forall fun n => mem_iInter.1 hWrat (seq n))
  have hE_bc : ∀ W ∈ E_good, bankChart (points W ∩ D.ball) ρ (f_loc W) := by
    intro W hW
    have hmaps := hE_maps W hW
    have hKs_eq : K_safe W = K_D W := if_pos hW.1
    have hB := Restart.isHPHull_fillH_of_isPreconnected (hKD_cpt W) hW.1
    -- Conjugate `W` by `rotToNorth D u` into `bankChart_of_mobius_mapOut_inv`!
    let W_rot : Window := ⟨rotToNorth D u '' points W, by
      have h1 : rotToNorth D u '' points W = rotFromNorth D u ⁻¹' points W := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; rwa [mem_preimage, rotFromNorth_rotToNorth D hu]
        · intro hw; exact ⟨rotFromNorth D u w, hw, rotToNorth_rotFromNorth D hu w⟩
      rw [h1]
      exact W.isOpen.preimage (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))⟩
    have hK_rot : mobiusDiskToH D.center D.rad '' (D.compactBase \ points W_rot) = K_D W := by
      ext ζ; simp only [mem_image, mem_diff, K_D, rotMobiusDiskToH]
      constructor
      · rintro ⟨w, ⟨⟨hwc, hwnp⟩, hwW⟩, rfl⟩
        refine ⟨rotFromNorth D u w, ⟨⟨?_, ?_⟩, ?_⟩, by rw [rotToNorth_rotFromNorth D hu]⟩
        · simpa [SepDisk.cball, Metric.mem_closedBall, dist_eq_norm, norm_rotFromNorth_sub D hu] using hwc
        · intro hnp; apply hwnp
          have h1 : rotToNorth D u (rotFromNorth D u w) - D.northPole =
              (Complex.I * u⁻¹) * (rotFromNorth D u w - rotPole D u) := by
            rw [← rotToNorth_pole D hu]; simp [rotToNorth]; ring
          rw [rotToNorth_rotFromNorth D hu] at h1
          rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, norm_mul, norm_I, one_mul, norm_inv, hu, inv_one, one_mul]
          simpa [Metric.mem_ball, dist_eq_norm] using hnp
        · intro hmem; exact hwW ⟨rotFromNorth D u w, hmem, rotToNorth_rotFromNorth D hu w⟩
      · rintro ⟨z, ⟨⟨hzc, hzp⟩, hzW⟩, rfl⟩
        refine ⟨rotToNorth D u z, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · simpa [SepDisk.cball, Metric.mem_closedBall, dist_eq_norm, norm_rotToNorth_sub D hu] using hzc
        · intro hnp; apply hzp
          have h1 : rotToNorth D u z - D.northPole = (Complex.I * u⁻¹) * (z - rotPole D u) := by
            rw [← rotToNorth_pole D hu]; simp [rotToNorth]; ring
          rw [Metric.mem_ball, dist_eq_norm, h1, norm_mul, norm_mul, norm_I, one_mul, norm_inv, hu, inv_one, one_mul] at hnp
          simpa [Metric.mem_ball, dist_eq_norm] using hnp
        · rintro ⟨z', hz', heq⟩
          have : z' = z := by
            have := congrArg (rotFromNorth D u) heq; rwa [rotFromNorth_rotToNorth D hu, rotFromNorth_rotToNorth D hu] at this
          exact hzW (this ▸ hz')
    have hbc_rot := bankChart_of_mobius_mapOut_inv (W := W_rot) hDv hρ (hK_rot.symm ▸ hW.1)
      (fun w hw => by have := hinvK_spec W w hw; rwa [hKs_eq, ← hK_rot] at this)
      (hinv_di W hW.1).1 (hinv_di W hW.1).2 (fun z hz => by
        have h1 := hmaps hz; simp only [f_loc, if_pos hz, rotMobiusHToDisk] at h1
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_rotFromNorth_sub D hu] using h1)
    have hrotF_d : Differentiable ℂ (rotFromNorth D u) :=
      (differentiable_const _).add ((differentiable_const _).mul (differentiable_id.sub (differentiable_const _)))
    have hrotT_c : Continuous (rotToNorth D u) :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    refine ⟨hρ, (hrotF_d.differentiableOn.comp hbc_rot.2.1 (mapsTo_univ _ _)).congr fun z hz => if_pos hz,
      (fun z₁ hz₁ z₂ hz₂ heq => by
        rw [if_pos hz₁, if_pos hz₂] at heq
        have h1 := congrArg (rotToNorth D u) heq
        rw [rotMobiusHToDisk, rotMobiusHToDisk, rotToNorth_rotFromNorth D hu, rotToNorth_rotFromNorth D hu] at h1
        exact hbc_rot.2.2.1 hz₁ hz₂ h1),
      fun z hz => by
        rw [if_pos hz]
        have h1 := hbc_rot.2.2.2.1 hz
        refine ⟨?_, ?_⟩
        · obtain ⟨z', hz', heq⟩ := h1.1
          have h2 : rotFromNorth D u (mobiusHToDisk D.center D.rad (invK W (z + (x₀ : ℂ)))) = z' := by
            rw [← heq, rotFromNorth_rotToNorth D hu]
          exact h2.symm ▸ hz'
        · simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotMobiusHToDisk, norm_rotFromNorth_sub D hu] using h1.2,
      fun x hx L hL hLc => ?_⟩
    have hL_rot_sub : rotToNorth D u '' L ⊆ points W_rot ∩ D.ball := by
      rintro _ ⟨z, hzL, rfl⟩
      exact ⟨⟨z, (hL hzL).1, rfl⟩, by simpa [SepDisk.ball, Metric.mem_ball, dist_eq_norm, norm_rotToNorth_sub D hu] using (hL hzL).2⟩
    filter_upwards [hbc_rot.2.2.2.2 x hx (rotToNorth D u '' L) hL_rot_sub (hLc.image hrotT_c), self_mem_nhdsWithin]
      with w hw hwh hmemL
    rw [if_pos hwh] at hmemL
    exact hw ⟨f_loc W w, by simpa [f_loc, if_pos hwh] using hmemL, by simp [f_loc, if_pos hwh, rotMobiusHToDisk, rotToNorth_rotFromNorth D hu]⟩
  have hfb_bc : ∀ᵐ g ∂P, bankChart (points (A₁ g)) ρ (fallbackWindowChart (A₁ g)) ∧
      bankChart (points (A_u g)) ρ (fallbackWindowChart (A_u g)) := by
    filter_upwards [hR_bound] with g ⟨R, _, hR1, hRu⟩
    exact ⟨bankChart_fallbackWindowChart hρ hρ1 (hA₁_sub g) hR1,
      bankChart_fallbackWindowChart hρ hρ1 (hAu_sub g) hRu⟩
  have hodd := localDisk_oddAcross_of_equal_window hA₁_m hAu_m hA₁_sub hAu_sub hLM₁ hLM_u
    hAu_le hR_bound hDv x₀ ρ hρ f_loc hf_loc_m hf_loc_dep fallbackWindowChart measurable_fallbackWindowChart
    hfb_bc E_good hE_good_m hE_bc hE_good_dep
  refine ⟨f_loc, E_good, fun W hWpre hmaps => ⟨hWpre, mem_iInter.2 fun p => hmaps p.2⟩,
    fun W hWpre z hz => ?_, fun W z hz => ?_, hodd⟩
  · have hKs_eq : K_safe W = K_D W := if_pos hWpre
    have hwH : z + (x₀ : ℂ) ∈ QuantumZipper.H := by change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1
    have h1 := hinvK_spec W _ hwH
    rw [hKs_eq] at h1
    have hne : invK W (z + (x₀ : ℂ)) ≠ -Complex.I := fun h => by
      have := h1.1.1; change 0 < (invK W (z + (x₀ : ℂ))).im at this; rw [h] at this; simp at this
    simp only [f_loc, if_pos hz, rotMobiusDiskToH_rotMobiusHToDisk hDv hu hne]
    exact h1
  · simp only [f_loc, if_pos hz]
    exact rotMobiusHToDisk_mem_ball hDv hu (hinvK_spec W _ (by change 0 < (z + (x₀ : ℂ)).im; simpa using hz.1)).1.1

/-- **Pole-connectedness criterion**: if `S ⊆ D.ball ∩ points W` is preconnected and contains a
point `w_p ∈ D.ball ∩ ball (rotPole D u) D.δ`, then `rotMobiusDiskToH D u` maps EVERY point of `S`
into the unbounded component `H \ fillH K_D`! -/
theorem mem_compl_fillH_rotMobius_of_pole_connected {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1)
    {W : Window} {S : Set ℂ} (hS_pre : IsPreconnected S) (hS_sub : S ⊆ D.ball ∩ points W)
    (hS_hit : (S ∩ (D.ball ∩ Metric.ball (rotPole D u) (D.δ : ℝ))).Nonempty) :
    ∀ z ∈ S, rotMobiusDiskToH D u z ∈
      QuantumZipper.H \ Restart.fillH (rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)) := by
  let K := rotMobiusDiskToH D u '' (rotCompactBase D u \ points W)
  have hKc : IsCompact K := ((isCompact_rotCompactBase D u).diff W.isOpen).image_of_continuousOn
    ((continuousOn_rotMobiusDiskToH hDv hu (rotPole_notMem_rotCompactBase hDv u)).mono diff_subset)
  let P_nbhd := D.ball ∩ Metric.ball (rotPole D u) (D.δ : ℝ)
  have hP_pre : IsPreconnected P_nbhd := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hSU_pre : IsPreconnected (S ∪ P_nbhd) := hS_pre.union' hS_hit hP_pre
  have hSU_notP : rotPole D u ∉ S ∪ P_nbhd := by
    rintro (hzS | hzP)
    · have := (hS_sub hzS).1
      rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hDv.1.le, hu, mul_one] at this
      exact lt_irrefl _ this
    · have := hzP.1
      rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hDv.1.le, hu, mul_one] at this
      exact lt_irrefl _ this
  have himg_sub : rotMobiusDiskToH D u '' (S ∪ P_nbhd) ⊆ QuantumZipper.H \ K := by
    rintro _ ⟨w, hw, rfl⟩
    have hwB : w ∈ D.ball := hw.elim (fun h => (hS_sub h).1) (fun h => h.1)
    refine ⟨rotMobiusDiskToH_im_pos hDv hu hwB, ?_⟩
    rintro ⟨w', ⟨hw'base, hw'W⟩, heq⟩
    have hne1 : w' ≠ rotPole D u := fun h => rotPole_notMem_rotCompactBase hDv u (h ▸ hw'base)
    have hne2 : w ≠ rotPole D u := fun h => hSU_notP (h ▸ hw)
    have hww' : w' = w := by
      have := congrArg (rotMobiusHToDisk D u) heq
      rwa [rotMobiusHToDisk_rotMobiusDiskToH hDv hu hne1, rotMobiusHToDisk_rotMobiusDiskToH hDv hu hne2] at this
    rcases hw with hwS | hwP
    · exact hw'W (hww' ▸ (hS_sub hwS).2)
    · exact hw'base.2 (hww' ▸ hwP.2)
  have himg_pre : IsPreconnected (rotMobiusDiskToH D u '' (S ∪ P_nbhd)) :=
    hSU_pre.image _ (continuousOn_rotMobiusDiskToH hDv hu hSU_notP)
  have himg_unb : ¬ Bornology.IsBounded (rotMobiusDiskToH D u '' (S ∪ P_nbhd)) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
    let ε := min (min ((D.rad : ℝ) / 2) ((D.δ : ℝ) / 2)) ((D.rad : ℝ) / (max M 0 + 2))
    have hε_pos : 0 < ε := by
      have h1 : 0 < (D.rad : ℝ) := hDv.1
      have h2 : 0 < (D.δ : ℝ) := hDv.2.2.1
      positivity
    let w := D.center + (((D.rad : ℝ) - ε : ℝ) : ℂ) * u
    have hwP : w ∈ P_nbhd := by
      refine ⟨?_, ?_⟩
      · rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, show w - D.center = (((D.rad : ℝ) - ε : ℝ) : ℂ) * u by simp [w],
          norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one,
          abs_of_pos (by linarith [min_le_left ((D.rad : ℝ) / 2) ((D.δ : ℝ) / 2) |> fun h => (min_le_left _ _).trans h, hDv.1])]
        linarith
      · rw [Metric.mem_ball, dist_eq_norm, show w - rotPole D u = ((-(ε : ℝ)) : ℂ) * u by simp [w, rotPole]; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, hu, mul_one]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hDv.2.2.1)
    have hnorm : ‖rotMobiusDiskToH D u w‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨w, Or.inr hwP, rfl⟩
    have hrot_w : rotToNorth D u w = D.center + (((D.rad : ℝ) - ε : ℝ) : ℂ) * Complex.I := by
      have hne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
      simp only [rotToNorth, w, add_sub_cancel_left]; congr 1
      calc Complex.I * u⁻¹ * ((((D.rad : ℝ) - ε : ℝ) : ℂ) * u) =
            (((D.rad : ℝ) - ε : ℝ) : ℂ) * Complex.I * (u⁻¹ * u) := by ring
        _ = (((D.rad : ℝ) - ε : ℝ) : ℂ) * Complex.I := by rw [inv_mul_cancel₀ hne, mul_one]
    have hval : rotMobiusDiskToH D u w = Complex.I * (((2 * (D.rad : ℝ) - ε) / ε : ℝ) : ℂ) := by
      unfold rotMobiusDiskToH mobiusDiskToH
      rw [hrot_w, add_sub_cancel_left]
      have hrI : ((D.rad : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hDv.1.ne') Complex.I_ne_zero
      have hdiv : (((D.rad : ℝ) - ε : ℝ) : ℂ) * Complex.I / ((D.rad : ℂ) * Complex.I) =
          ((((D.rad : ℝ) - ε) / (D.rad : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.I_ne_zero, hDv.1.ne']
      rw [hdiv]
      have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε_pos.ne'
      have hr_ne : (D.rad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDv.1.ne'
      push_cast; field_simp [hε_ne, hr_ne]; ring
    rw [hval, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith [min_le_left ((D.rad : ℝ) / 2) ((D.δ : ℝ) / 2) |> fun h => (min_le_left _ _).trans h, hDv.1]) hε_pos)] at hnorm
    have hε_le : ε ≤ (D.rad : ℝ) / (max M 0 + 2) := min_le_right _ _
    have h1 : (D.rad : ℝ) / ε ≥ max M 0 + 2 := by
      rw [ge_iff_le, le_div_iff₀ hε_pos]; exact (le_div_iff₀ (by positivity)).1 hε_le |> fun h => by linarith
    have h2 : (2 * (D.rad : ℝ) - ε) / ε = 2 * ((D.rad : ℝ) / ε) - 1 := by field_simp [hε_pos.ne']
    linarith [le_max_left M 0, le_max_right M 0]
  intro z hz
  have h1 := subset_unboundedPart_of_preconnected himg_sub himg_pre himg_unb ⟨z, Or.inl hz, rfl⟩
  refine ⟨h1.1.1, fun hfill => ?_⟩
  rcases hfill.2 with hcl | hbdd
  · exact h1.1.2 (hKc.isClosed.closure_eq ▸ hcl)
  · exact h1.2 (hKc.isClosed.closure_eq ▸ hbdd)

/-- **Existence of a pole-connected rotated rational disk** around a tip `z₀ = f₀ x₀`:
for ANY continuous `f₀` on `Hbar` mapping `H` conformally onto `H \ B` (`B` a hull) with
`f₀ x₀ = z₀ ∈ H`, `Disjoint K_opp (closedBall z₀ R₀)`, and `closedBall z₀ R₀ ⊆ H`,
there exist rational `D : SepDisk` (`D.valid`) and Pythagorean `d : PythDir` (`u = pythUnit d`)
such that:
- `z₀ ∈ ball D.center (D.rad / 4)`,
- `Disjoint K_opp D.cball`,
- `Disjoint K_own (closedBall (rotPole D u) D.δ)` (provided `H \ B ⊆ H \ K_own`),
- AND the vertical ray `t ↦ f₀ (x₀ + i t)` enters `D.ball ∩ ball (rotPole D u) D.δ` while
  staying inside `D.ball \ K_own`! -/
theorem exists_rotDisk_with_ray_exit {B K_own K_opp : Set ℂ} (hB : ConformalImage.IsHPHull B)
    (hKown_sub : H \ B ⊆ H \ K_own) (hKown_cl : IsClosed K_own) (hKopp_cl : IsClosed K_opp)
    {f₀ : ℂ → ℂ} {x₀ : ℝ} {z₀ : ℂ}
    (hf₀_cont : ContinuousOn f₀ Hbar) (hf₀_maps : MapsTo f₀ H (H \ B))
    (hf₀_inf : Tendsto (fun t : ℝ => ‖f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I)‖) atTop atTop)
    (hf₀_tip : f₀ (x₀ : ℂ) = z₀) (hz₀_H : z₀ ∈ H) (hz₀_opp : z₀ ∉ K_opp) :
    ∃ (D : SepDisk) (d : PythDir) (t_hit : ℝ),
      D.valid ∧ 0 < t_hit ∧
      z₀ ∈ Metric.ball D.center ((D.rad : ℝ) / 4) ∧
      Disjoint K_opp D.cball ∧
      Disjoint K_own (Metric.closedBall (rotPole D (pythUnit d)) (D.δ : ℝ)) ∧
      (∀ t ∈ Ioc (0 : ℝ) t_hit, f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I) ∈ D.ball) ∧
      f₀ ((x₀ : ℂ) + (t_hit : ℂ) * Complex.I) ∈ Metric.ball (rotPole D (pythUnit d)) (D.δ : ℝ) := by
  -- 1. Pick `R₀ > 0` with `closedBall z₀ R₀ ⊆ H \ K_opp`.
  obtain ⟨R₁, hR₁, hR₁_sub⟩ := Metric.isOpen_iff.1 (N1_1.isOpen_H.sdiff hKopp_cl) z₀ ⟨hz₀_H, hz₀_opp⟩
  let R₀ := R₁ / 2
  have hR₀ : 0 < R₀ := half_pos hR₁
  -- 2. Pick a rational disk `D_base` centered very close to `z₀` (`dist c z₀ < R₀ / 16`) with rational radius `r ∈ (R₀ / 4, R₀ / 2)`.
  obtain ⟨r_q, hr_lo, hr_hi⟩ := exists_rat_btwn (show R₀ / 4 < R₀ / 2 by linarith)
  have hr_pos : 0 < (r_q : ℝ) := lt_trans (by positivity) hr_lo
  obtain ⟨cx_q, hcx1, hcx2⟩ := exists_rat_btwn (show z₀.re - (r_q : ℝ) / 16 < z₀.re + (r_q : ℝ) / 16 by linarith)
  obtain ⟨cy_q, hcy1, hcy2⟩ := exists_rat_btwn (show z₀.im - (r_q : ℝ) / 16 < z₀.im + (r_q : ℝ) / 16 by linarith)
  let c : ℂ := ⟨(cx_q : ℝ), (cy_q : ℝ)⟩
  have hc_dist : dist z₀ c < (r_q : ℝ) / 4 := by
    calc dist z₀ c = ‖z₀ - c‖ := dist_eq_norm _ _
      _ ≤ |(z₀ - c).re| + |(z₀ - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z₀.re - (cx_q : ℝ)| + |z₀.im - (cy_q : ℝ)| := by simp [c]
      _ < (r_q : ℝ) / 16 + (r_q : ℝ) / 16 := add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
      _ < (r_q : ℝ) / 4 := by linarith
  have hcball_sub : Metric.closedBall c (r_q : ℝ) ⊆ H \ K_opp := fun w hw => hR₁_sub (by
    rw [Metric.mem_ball]
    calc dist w z₀ ≤ dist w c + dist c z₀ := dist_triangle _ _ _
      _ ≤ (r_q : ℝ) + (r_q : ℝ) / 4 := add_le_add (Metric.mem_closedBall.1 hw) (by rw [dist_comm]; exact hc_dist.le)
      _ < R₁ := by linarith)
  -- 3. Vertical ray `γ t := f₀ (x₀ + t * I)` starts at `z₀ ∈ ball c r_q` and exits `ball c r_q` at first time `t_* > 0`!
  let γ : ℝ → ℂ := fun t => f₀ ((x₀ : ℂ) + (t : ℂ) * Complex.I)
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    hf₀_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun t ht => by change 0 ≤ ((x₀ : ℂ) + (t : ℂ) * Complex.I).im; simpa using ht
  have hγ0 : γ 0 = z₀ := by simpa [γ] using hf₀_tip
  let S_out : Set ℝ := {t : ℝ | 0 ≤ t ∧ (r_q : ℝ) ≤ dist (γ t) c}
  have hS_ne : S_out.Nonempty := by
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hf₀_inf.eventually_gt_atTop (‖c‖ + (r_q : ℝ) + 1))
    refine ⟨max T 0, le_max_right _ _, ?_⟩
    have h1 := hT (max T 0) (le_max_left _ _)
    rw [dist_eq_norm]
    have htri := norm_sub_norm_le (γ (max T 0)) c
    linarith
  have hS_cl : IsClosed S_out := by
    have h1 : S_out = Ici 0 ∩ {t | (r_q : ℝ) ≤ dist (γ t) c} := rfl
    exact isClosed_Ici.inter_preimage_isClosed (hγ_cont.dist continuousOn_const) isClosed_Ici
  let t_star : ℝ := sInf S_out
  have ht_mem : t_star ∈ S_out := hS_cl.csInf_mem hS_ne ⟨0, fun _ ht => ht.1⟩
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1 fun h0 => by
    have := ht_mem.2; rw [← h0, hγ0] at this; linarith [hc_dist]
  have hγ_before : ∀ t ∈ Ico (0 : ℝ) t_star, γ t ∈ Metric.ball c (r_q : ℝ) := fun t ht => by
    by_contra hnot
    exact ht.2.not_ge (csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨ht.1, not_lt.1 hnot⟩)
  have hγ_sph : dist (γ t_star) c = (r_q : ℝ) := by
    refine le_antisymm ?_ ht_mem.2
    have hlim : Tendsto (fun t => dist (γ t) c) (𝓝[<] t_star) (𝓝 (dist (γ t_star) c)) :=
      ((hγ_cont.dist continuousOn_const) t_star ht_mem.1).mono_left
        (nhdsWithin_mono _ fun t ht => by exact ht.1) |> fun h =>
          ((hγ_cont.dist continuousOn_const) t_star ht_mem.1).tendsto.mono_left
            (nhdsWithin_le_nhdsWithin_of_eventually (Ioo_mem_nhdsLT ht_pos |>.mono fun _ h => h.1.le))
    haveI : (𝓝[<] t_star).NeBot := nhdsLT_neBot t_star
    exact le_of_tendsto hlim (Ioo_mem_nhdsLT ht_pos |>.mono fun t ht => (Metric.mem_ball.1 (hγ_before t ⟨ht.1.le, ht.2⟩)).le)
  -- 4. `γ t_star ∈ H \ B ⊆ H \ K_own`, so `dist (γ t_star) K_own > 0`!
  have hγ_star_H : (x₀ : ℂ) + (t_star : ℂ) * Complex.I ∈ H := by
    change 0 < ((x₀ : ℂ) + (t_star : ℂ) * Complex.I).im; simpa using ht_pos
  have hγ_star_off : γ t_star ∉ K_own := (hKown_sub (hf₀_maps hγ_star_H)).2
  obtain ⟨ρ_own, hρ_own, hρ_own_sub⟩ := Metric.isOpen_iff.1 hKown_cl.isOpen_compl (γ t_star) hγ_star_off
  -- 5. Pick rational `δ_q ∈ (0, min (r_q / 4) (ρ_own / 3))` and Pythagorean `d : PythDir` with `dist (rotPole D u) (γ t_star) < δ_q / 2`!
  obtain ⟨δ_q, hδ_lo, hδ_hi⟩ := exists_rat_btwn (show (0 : ℝ) < min ((r_q : ℝ) / 4) (ρ_own / 3) by positivity)
  let D : SepDisk := ⟨cx_q, cy_q, r_q, δ_q⟩
  have hDv : D.valid := by
    refine ⟨hr_pos, ?_, hδ_lo, hδ_hi.trans_le (min_le_left _ _)⟩
    have hcH : c ∈ H := (hcball_sub (Metric.mem_closedBall_self hr_pos.le)).1
    have hbot : c - ((r_q : ℝ) : ℂ) * Complex.I ∈ H := (hcball_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_I, mul_one])).1
    change (r_q : ℝ) < (c : ℂ).im
    change 0 < (c - ((r_q : ℝ) : ℂ) * Complex.I).im at hbot
    simp at hbot; linarith
  let u_star : ℂ := (γ t_star - c) / (r_q : ℂ)
  have hu_star : ‖u_star‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, ← dist_eq_norm, hγ_sph, div_self hr_pos.ne']
  obtain ⟨d, hd_near⟩ := exists_pythUnit_near hu_star (show (0 : ℝ) < (δ_q : ℝ) / (4 * (r_q : ℝ)) by positivity)
  have hpole_near : dist (rotPole D (pythUnit d)) (γ t_star) < (δ_q : ℝ) / 4 := by
    have heq : rotPole D (pythUnit d) - γ t_star = (r_q : ℂ) * (pythUnit d - u_star) := by
      dsimp only [rotPole, u_star, D]; change c + (r_q : ℂ) * pythUnit d - γ t_star = _
      have hrne : (r_q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
      field_simp [hrne]; ring
    rw [dist_eq_norm, heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc (r_q : ℝ) * ‖pythUnit d - u_star‖ < (r_q : ℝ) * ((δ_q : ℝ) / (4 * (r_q : ℝ))) :=
          mul_lt_mul_of_pos_left hd_near hr_pos
      _ = (δ_q : ℝ) / 4 := by field_simp [hr_pos.ne']
  -- 6. Pick `t_hit ∈ (0, t_star)` close enough to `t_star` that `dist (γ t_hit) (γ t_star) < δ_q / 4`!
  have hlim_γ : Tendsto γ (𝓝[<] t_star) (𝓝 (γ t_star)) :=
    (hγ_cont t_star ht_mem.1).tendsto.mono_left
      (nhdsWithin_le_nhdsWithin_of_eventually (Ioo_mem_nhdsLT ht_pos |>.mono fun _ h => h.1.le))
  haveI : (𝓝[<] t_star).NeBot := nhdsLT_neBot t_star
  obtain ⟨t_hit, ht_ioo, ht_near⟩ :=
    ((Ioo_mem_nhdsLT ht_pos).and (hlim_γ (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show (0 : ℝ) < (δ_q : ℝ) / 4 by positivity))))).exists
  refine ⟨D, d, t_hit, hDv, ht_ioo.1, hc_dist,
    Set.disjoint_left.2 fun w hwK hwC => (hcball_sub hwC).2 hwK,
    Set.disjoint_left.2 fun w hwK hwP => hρ_own_sub (by
      rw [Metric.mem_ball]
      calc dist w (γ t_star) ≤ dist w (rotPole D (pythUnit d)) + dist (rotPole D (pythUnit d)) (γ t_star) := dist_triangle _ _ _
        _ < (δ_q : ℝ) + (δ_q : ℝ) / 4 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hwP) hpole_near
        _ < ρ_own := by linarith [hδ_hi.trans_le (min_le_right _ _)]) hwK,
    fun t ht => hγ_before t ⟨ht.1.le, ht.2.trans_lt ht_ioo.2⟩,
    Metric.mem_ball.2 ((dist_triangle _ (γ t_star) _).trans_lt (by
      rw [dist_comm (γ t_star)]; linarith [Metric.mem_ball.1 ht_near]))⟩

/-! ### 4. Reference-pair a.s. properties, heights shift, tip coordinate, and measurable pullbacks -/

theorem ae_stage_simple_interior {k : ℝ} (hk : flowing k) {w : Word} (hw : w.legal)
    (hconst : ∀ s : Side, ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ s.ray, w.cum s |x| = r)
    {P : Measure HField} [IsProbabilityMeasure P] {S : HField → Stage}
    (hS : HasLaw S (stageLaw k w) P) :
    ∀ᵐ h ∂P,
      (S h).generated ∧ Continuous (S h).W ∧ (S h).W 0 = 0 ∧ (S h).life = ⊤ ∧
      (S h).path.Simple ∧ halfChord (S h).path ∧ MapsTo (S h).path.run (Ioo 0 1) half := by
  have h1 : ∀ᵐ a ∂stageLaw k w,
      a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧
      a.path.Simple ∧ halfChord a.path ∧ MapsTo a.path.run (Ioo 0 1) half := by
    have hch : (stageLaw k w).map Stage.path = chordal k w := rfl
    have hint : ∀ᵐ a ∂stageLaw k w, a.path.Simple ∧ halfChord a.path ∧ MapsTo a.path.run (Ioo 0 1) half :=
      ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hw.1) (hch.symm ▸ ae_interior_chord hk hw hconst)
    obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hG⟩, hgood⟩, -, hlaw⟩ := N4_1.coupled_spec hk.1 hw.1
    have hlawX : e.law.map X = stageLaw k w := by
      have := congrArg (Measure.map Prod.fst) hlaw
      rw [Measure.map_map measurable_fst (hXm.prodMk hC.2.1)] at this
      simpa only [Function.comp_def, N15_6.coupled_fst hk.1 hw.1] using this
    have hgood_sl : ∀ᵐ a ∂stageLaw k w, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ := by
      rw [← hlawX]
      exact AeFactor.ae_map_of_ae hXm (hgood.mono fun ω hω =>
        ⟨hω.2.1, hω.1.1, hω.2.2.1, N61_1.life_eq_top_of_legal hw hω.2⟩)
    filter_upwards [hgood_sl, hint] with a h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2⟩
  rw [← hS.2] at h1
  exact ae_of_ae_map hS.1 h1

theorem ae_pasted_refPair {k d : ℝ} (hk : flowing k) (hd : 0 < d) :
    let P_ref := (refWordL k d).field k
    let S_L : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordL k d), h)
    let S_R : HField → Stage := fun h => N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
    ∀ᵐ h ∂P_ref, Pasted (S_L h).path (S_R h).path .right ∧ Pasted (S_R h).path (S_L h).path .left := by
  intro P_ref S_L S_R
  obtain ⟨hP, hSL, hSR, hL_path, hR_path⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  have hord : ordinary k := ⟨hk.1, hk.2.le⟩
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  have h53 := n5_3 P_ref hP k d hord hd (refWordL k d) (refWordR k d)
    hL_leg hR_leg (refWord_diffBy hk) (fun hk4 => (hk.2.ne hk4).elim) id
    (graphPath k (refWordL k d)) (fun h => graphPath k (refWordR k d) (shift h (-d)))
    hL_path hR_path
  have hextract : ∀ (A B : HField → Curve) (hB : HField → HField) (s : Side) (wA wB : Word),
      wA.legal → HasLaw A (chordal k wA) P_ref →
      Conditional P_ref A (fun h => (B h, hB h)) (ReadsSecond k s wB (d / lam k - 2)) →
      ∀ᵐ h ∂P_ref, Pasted (A h) (B h) s := by
    intro A B hB s wA wB hwA hAlaw ⟨K, hGiv, hRead⟩
    obtain ⟨κ, hκ, hK, hcomp⟩ := N1_1.map_pair_eq_compProd hGiv
    haveI : IsMarkovKernel κ := hκ
    let S_ok : Set (Curve × (Curve × HField)) :=
      (fun p : Curve × (Curve × HField) => (p.1, p.2.1)) ⁻¹'
        {z : Curve × Curve | (z.1.Simple ∧ halfChord z.1) ∧ SideThin s z.1 ∧ Pasted z.1 z.2 s}
    have hSok_m : MeasurableSet S_ok :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (N5_3.measurable_ordinary_pasted s)
    have hA_ord : ∀ᵐ c ∂P_ref.map A, (c.Simple ∧ halfChord c) ∧ SideThin s c := by
      rw [hAlaw.2]; exact N5_3.ae_ordinary_holder hord hwA s
    have hcomp_zero : ((P_ref.map A) ⊗ₘ κ) S_okᶜ = 0 := by
      rw [Measure.compProd_apply hSok_m.compl, lintegral_eq_zero_iff (Measure.measurable_measure_prodMk_left hSok_m.compl)]
      filter_upwards [hA_ord, hK, hRead] with c hc hKc hRc
      have hpaste : ∀ᵐ y ∂(K c).map Prod.fst, Pasted c y s := hRc.1.2.1
      have hpaste_x : ∀ᵐ x ∂κ c, Pasted c x.1 s := by
        rw [← hKc] at hpaste; exact ae_of_ae_map measurable_fst.aemeasurable hpaste
      have hbad0 : ∀ᵐ x ∂κ c, (c, x) ∈ S_ok := hpaste_x.mono fun x hx => ⟨hc.1, hc.2, hx⟩
      exact ae_iff.1 (hbad0.mono fun x hx => hx)
    have hmap_zero : P_ref.map (fun h => (A h, (B h, hB h))) S_okᶜ = 0 := hcomp ▸ hcomp_zero
    have hP_zero : P_ref ((fun h => (A h, (B h, hB h))) ⁻¹' S_okᶜ) = 0 := by
      rwa [Measure.map_apply_of_aemeasurable (hGiv.1.prodMk hGiv.2.1) hSok_m.compl] at hmap_zero
    exact (ae_iff.2 hP_zero).mono fun h hh => (not_not.1 hh).2.2
  have hL_ch : HasLaw (graphPath k (refWordL k d)) (chordal k (refWordL k d)) P_ref :=
    N15_6.hasLawOn_graphPath hk.1 hL_leg.1
  have hR_ch : HasLaw (fun h => graphPath k (refWordR k d) (shift h (-d))) (chordal k (refWordR k d)) P_ref := by
    have h1 := N15_6.hasLawOn_graphPath hk.1 hR_leg.1
    have hsh : P_ref.map (fun h => shift h (-d)) = (refWordR k d).field k := shift_hasLaw_refWordR hk hd
    exact ⟨h1.1.comp_measurable (hsh ▸ N25_2.measurable_add_fld _), by
      rw [← AEMeasurable.map_map_of_aemeasurable (hsh ▸ h1.1) (N25_2.measurable_add_fld _).aemeasurable, hsh, h1.2]⟩
  have h1 := hextract _ _ _ .right _ _ hL_leg hL_ch h53.1
  have h2 := hextract _ _ _ .left _ _ hR_leg hR_ch h53.2
  filter_upwards [h1, h2] with h hp1 hp2
  exact ⟨hp1, hp2⟩

theorem word_zero_heights_eq_shift {b : Steps} (hb : b.valid) {k : ℝ} (hk : 0 < k) (x θ : ℝ)
    {r : ℝ} (hr : 0 < r)
    (hfree : ∀ u ∈ Ioo (-r) r, u ≠ 0 →
      (b.word k x θ).heights k u = if u < 0 then -lam k else lam k)
    (hnomark : ∀ u ∈ Ioo (-r) r, u ≠ 0 → u ∉ (b.word k x θ).marks) :
    ∃ r' > 0, r' ≤ r ∧ ∀ u ∈ Ioo (x - r') (x + r'), u ≠ x →
      (b.word k 0 0).heights k u = (if u < x then -lam k else lam k) - θ * chi k := by
  -- Shrink `r' ≤ r` so `(b.word k 0 0).marks \ {x}` misses `Ioo (x - r') (x + r')`!
  let w0 := b.word k 0 0
  have hfin : (w0.marks \ {x}).Finite :=
    (((finite_range w0.xL).union (finite_range w0.xR)).insert 0).diff
  have hex_r' : ∃ r' > 0, r' ≤ r ∧ ∀ m ∈ w0.marks, m ≠ x → r' ≤ |m - x| := by
    by_cases hne : (w0.marks \ {x}).Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := hfin.exists_min_image (fun m : ℝ => |m - x|) hne
      have hm₀_pos : 0 < |m₀ - x| := abs_pos.2 (sub_ne_zero.2 hm₀.2)
      refine ⟨min r (|m₀ - x| / 2), lt_min hr (half_pos hm₀_pos), min_le_left _ _, fun m hm hmx => ?_⟩
      calc min r (|m₀ - x| / 2) ≤ |m₀ - x| / 2 := min_le_right _ _
        _ ≤ |m₀ - x| := by linarith
        _ ≤ |m - x| := hmin m ⟨hm, hmx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨r, hr, le_rfl, fun m hm hmx => (hne.subset ⟨hm, hmx⟩).elim⟩
  obtain ⟨r', hr', hr'r, hno0⟩ := hex_r'
  refine ⟨r', hr', hr'r, fun u hu hux => ?_⟩
  have hu_nm0 : u ∉ w0.marks := fun hm => by
    have := hno0 u hm hux; have hlt : |u - x| < r' := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩; linarith
  have hux_in : u - x ∈ Ioo (-r) r := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hu_nm1 : u - x ∉ (b.word k x θ).marks := hnomark (u - x) hux_in (sub_ne_zero.2 hux)
  have hw0_spec : InteractingSLE.IsBoundedHarmonicExtension (w0.heights k) w0.marks (w0.mean k) := by
    obtain ⟨f, hf, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      k w0.ρL w0.ρR w0.xL w0.xR
    exact Classical.epsilon_spec ⟨f, hf⟩
  have hw1_spec : InteractingSLE.IsBoundedHarmonicExtension ((b.word k x θ).heights k) (b.word k x θ).marks ((b.word k x θ).mean k) := by
    obtain ⟨f, hf, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      k (b.word k x θ).ρL (b.word k x θ).ρR (b.word k x θ).xL (b.word k x θ).xR
    exact Classical.epsilon_spec ⟨f, hf⟩
  have hlim0 : Tendsto (w0.mean k) (𝓝[H] (u : ℂ)) (𝓝 (w0.heights k u)) := hw0_spec.2.2 u hu_nm0
  have hlim1 : Tendsto (fun z : ℂ => (b.word k x θ).mean k (z - (x : ℂ)) - θ * chi k) (𝓝[H] (u : ℂ))
      (𝓝 ((b.word k x θ).heights k (u - x) - θ * chi k)) := by
    have hsub_tend : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] ((u - x : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have h1 : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝 (u : ℂ)) (𝓝 ((u : ℂ) - (x : ℂ))) :=
          (continuous_id.sub continuous_const).continuousAt.tendsto
        simpa [Complex.ofReal_sub] using h1.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => by change 0 < (z - (x : ℂ)).im; simpa using hz⟩
    exact ((hw1_spec.2.2 (u - x) hu_nm1).comp hsub_tend).sub_const _
  have hm0 := N42_1WordField.word_mean hb hk 0 0
  have hm1 := N42_1WordField.word_mean hb hk x θ
  have heq_H : EqOn (w0.mean k) (fun z => (b.word k x θ).mean k (z - (x : ℂ)) - θ * chi k) H := fun z hz => by
    have hz' : z - (x : ℂ) ∈ H := by change 0 < (z - (x : ℂ)).im; simpa using hz
    rw [hm0 hz, hm1 hz']; simp
  haveI : (𝓝[H] (u : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot u
  have heq := tendsto_nhds_unique hlim0 (hlim1.congr' (eventually_mem_nhdsWithin.mono fun z hz => (heq_H hz).symm))
  rw [heq, hfree (u - x) hux_in (sub_ne_zero.2 hux)]
  simp [sub_lt_zero]

/-- For a simple generated stage `a` at `s > 0`, the single-slit real tip limit `w₀` of `mapOut (fillH (a.track s))`
at `a.η s` equals `a.W s`! -/
theorem tip_coord_eq_W {a : Stage} {s : ℝ≥0} {w₀ : ℝ}
    (hga : a.generated) (hWa : Continuous a.W) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hg_lim : Tendsto (ConformalImage.mapOut (Restart.fillH (a.track s)))
      (𝓝[QuantumZipper.H \ Restart.fillH (a.track s)] (a.η s)) (𝓝 (w₀ : ℂ))) :
    a.W s = w₀ := by
  let W := fun r : ℝ => a.W r.toNNReal
  have hWc : Continuous W := hWa.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simp [W, h0a]
  have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rw [h0a] at this; exact this
  have hfh : QuantumZipper.fwdHull W (s : ℝ) = Restart.fillH (a.track s) :=
    InteractingSLE.Sec7.SideHeightGeom.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (hla ▸ ENNReal.coe_lt_top)
  have hA : ConformalImage.IsHPHull (Restart.fillH (a.track s)) := N29_3.isHPHull hga.1.1 h0_eta s
  have hmap_fwd := QuantumZipper.isMapOut_fwdMap hWc hW0 s.coe_nonneg
  rw [hfh] at hmap_fwd
  have hmap_eq : EqOn (ConformalImage.mapOut (Restart.fillH (a.track s)))
      (fun z => QuantumZipper.fwdMap W (s : ℝ) z + (a.W s : ℂ)) (QuantumZipper.H \ Restart.fillH (a.track s)) := by
    have h1 := ConformalImage.IsMapOut.eqOn hA (ConformalImage.isMapOut_mapOut hA) hmap_fwd
    intro z hz; simpa [W] using h1 hz
  -- Along the vertical ray `z_n = invFwdMap W s (i / (n + 1))` (or using `a.generated.2.2.1`: `fwdMap W s (z) → 0`
  -- along `invFwdMap W s (i * y) → a.η s`), `mapOut (a.η_n) = i * y + a.W s → a.W s`!
  have hlim_tip : Tendsto (fun y : ℝ => QuantumZipper.invFwdMap W (s : ℝ) ((y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝[QuantumZipper.H \ Restart.fillH (a.track s)] (a.η s)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact hga.2.1 s (hla ▸ ENNReal.coe_lt_top)
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [← hfh]
      exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg (by change 0 < ((y : ℂ) * Complex.I).im; simpa using hy)
  have hlim1 := hg_lim.comp hlim_tip
  have hlim2 : Tendsto (fun y : ℝ => ConformalImage.mapOut (Restart.fillH (a.track s))
      (QuantumZipper.invFwdMap W (s : ℝ) ((y : ℂ) * Complex.I))) (𝓝[>] (0 : ℝ)) (𝓝 (a.W s : ℂ)) := by
    have h2 : Tendsto (fun y : ℝ => ((y : ℂ) * Complex.I) + (a.W s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (a.W s : ℂ)) := by
      have hc : Continuous fun y : ℝ => ((y : ℂ) * Complex.I) + (a.W s : ℂ) :=
        ((Complex.continuous_ofReal.mul continuous_const).add continuous_const)
      simpa using hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hmem : QuantumZipper.invFwdMap W (s : ℝ) ((y : ℂ) * Complex.I) ∈ QuantumZipper.H \ Restart.fillH (a.track s) := by
      rw [← hfh]
      exact QuantumZipper.invFwdMap_mem_compl_fwdHull hWc hW0 s.coe_nonneg (by change 0 < ((y : ℂ) * Complex.I).im; simpa using hy)
    rw [hmap_eq hmem, QuantumZipper.fwdMap_invFwdMap hWc hW0 s.coe_nonneg (by change 0 < ((y : ℂ) * Complex.I).im; simpa using hy)]
  exact Complex.ofReal_injective (tendsto_nhds_unique hlim2 hlim1)

/-- Along any sequence `x n ∈ H \ B` tending to `a.η s` (`A = fillH (a.track s) ⊆ B`), if
`mapOut A (x n) → w₀` and `bv (mapOut (mapOut A '' (B \ A))) w₀ = u₀` with `E = mapOut A '' (B \ A)`
disjoint from a ball around `w₀`, then `mapOut B (x n) → u₀`! -/
theorem mapOut_tendsto_tip_of_single_and_bv {A B : Set ℂ}
    (hA : ConformalImage.IsHPHull A) (hB : ConformalImage.IsHPHull B) (hAB : A ⊆ B)
    {w₀ u₀ ρ : ℝ} (hρ : 0 < ρ)
    (hdisj : Disjoint (Metric.ball (w₀ : ℂ) ρ) (ConformalImage.mapOut A '' (B \ A)))
    (hbv : N29_3R.bv (ConformalImage.mapOut (ConformalImage.mapOut A '' (B \ A))) w₀ = (u₀ : ℂ))
    {x : ℕ → ℂ} (hx_dom : ∀ᶠ n in atTop, x n ∈ QuantumZipper.H \ B)
    (hx_lim : Tendsto (fun n => ConformalImage.mapOut A (x n)) atTop (𝓝 (w₀ : ℂ))) :
    Tendsto (fun n => ConformalImage.mapOut B (x n)) atTop (𝓝 (u₀ : ℂ)) := by
  let E := ConformalImage.mapOut A '' (B \ A)
  have hE : ConformalImage.IsHPHull E := ConformalImage.isHPHull_image_diff hA hB hAB
  have hgE_bv : Tendsto (ConformalImage.mapOut E) (𝓝[QuantumZipper.H] (w₀ : ℂ)) (𝓝 (u₀ : ℂ)) :=
    hbv ▸ N29_3R.tendsto_bv hE (ConformalImage.isMapOut_mapOut hE) hρ hdisj
  have hx_H : Tendsto (fun n => ConformalImage.mapOut A (x n)) atTop (𝓝[QuantumZipper.H] (w₀ : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hx_lim, hx_dom.mono fun n hn =>
      (ConformalImage.isMapOut_mapOut hA).1.2.mapsTo ⟨hn.1, fun h => hn.2 (hAB h)⟩⟩
  refine (hgE_bv.comp hx_H).congr' (hx_dom.mono fun n hn => ?_)
  exact (ConformalImage.mapOut_comp_eq hA hB hAB hn).symm

/-- Variable-target version of `measurable_inv_mapOut_of_hull`: for measurable `w : Ω → ℂ` with
`∀ ω ∈ G, w ω ∈ H`, `ω ↦ invFunOn (mapOut (B ω)) (H \ B ω) (w ω)` is measurable on `G`! -/
theorem measurable_var_inv_mapOut_of_hull {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {B : Ω → Set ℂ} (hB : ∀ ω ∈ G, ConformalImage.IsHPHull (B ω))
    (hdom : ∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ QuantumZipper.H \ B ω})
    (hmap : ∀ z : ℂ, Measurable ({ω | ω ∈ G ∧ z ∈ QuantumZipper.H \ B ω}.indicator
      fun ω => ConformalImage.mapOut (B ω) z))
    {w : Ω → ℂ} (hw_m : Measurable w) (hw_H : ∀ ω ∈ G, w ω ∈ QuantumZipper.H) :
    Measurable (G.indicator fun ω => Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) (w ω)) := by
  let S : ℕ → ℕ → Set Ω := fun k n =>
    {ω | ω ∈ G ∧ denseHPt n ∈ QuantumZipper.H \ B ω} ∩
      {ω | ‖({ω' | ω' ∈ G ∧ denseHPt n ∈ QuantumZipper.H \ B ω'}.indicator
        (fun ω' => ConformalImage.mapOut (B ω') (denseHPt n)) ω) - w ω‖ < 1 / ((k : ℝ) + 1)}
  have hS_m : ∀ k n, MeasurableSet (S k n) := fun k n =>
    (hdom (denseHPt n)).inter (measurableSet_lt ((hmap (denseHPt n)).sub hw_m).norm measurable_const)
  have hex_S : ∀ ω ∈ G, ∀ k : ℕ, ∃ n : ℕ, ω ∈ S k n := fun ω hω k => by
    have hg := ConformalImage.isMapOut_mapOut (hB ω hω)
    let z₀ := Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω) (w ω)
    obtain ⟨z', hz', hgz'⟩ := hg.1.2.surjOn (hw_H ω hω)
    have hz₀_eq : z₀ = z' := by
      have : z₀ = Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω)
          (ConformalImage.mapOut (B ω) z') := by rw [hgz']
      rw [this, hg.1.2.injOn.leftInvOn_invFunOn hz']
    have hz₀_in : z₀ ∈ QuantumZipper.H \ B ω := hz₀_eq ▸ hz'
    have hgz₀ : ConformalImage.mapOut (B ω) z₀ = w ω := hz₀_eq ▸ hgz'
    have hcont : ContinuousAt (ConformalImage.mapOut (B ω)) z₀ :=
      hg.1.1.continuousOn.continuousAt ((hB ω hω).isOpen.mem_nhds hz₀_in)
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 (hB ω hω).isOpen z₀ hz₀_in
    obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := dense_range_denseHPt z₀ hz₀_in.1 (min ε₁ ε₂) (lt_min hε₁ hε₂)
    have hn_in : denseHPt n ∈ QuantumZipper.H \ B ω :=
      hball₁ (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hn.trans_le (min_le_left _ _)))
    have hn_dist : ‖ConformalImage.mapOut (B ω) (denseHPt n) - w ω‖ < 1 / ((k : ℝ) + 1) := by
      rw [← hgz₀, ← dist_eq_norm]
      exact hball₂ (by rw [dist_eq_norm]; exact hn.trans_le (min_le_right _ _))
    exact ⟨n, ⟨hω, hn_in⟩, by simpa only [mem_setOf_eq, indicator_of_mem (⟨hω, hn_in⟩ : ω ∈ _)] using hn_dist⟩
  let idx : ℕ → Ω → ℕ := fun k ω => if h : ∃ n, ω ∈ S k n then Nat.find h else 0
  have hidx_m : ∀ k, Measurable (idx k) := fun k => by
    refine measurable_to_countable fun m => ?_
    by_cases hm : m = 0
    · subst hm
      have heq : idx k ⁻¹' {0} = S k 0 ∪ (⋃ n, S k n)ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion, idx]
        by_cases h : ∃ n, ω ∈ S k n
        · simp only [dif_pos h, Nat.find_eq_zero, not_true_eq_false, or_false]
        · simp [h]
      rw [heq]; exact (hS_m k 0).union (MeasurableSet.iUnion (hS_m k)).compl
    · have heq : idx k ⁻¹' {m} = S k m ∩ ⋂ j < m, (S k j)ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff, idx]
        by_cases h : ∃ n, ω ∈ S k n
        · rw [dif_pos h, Nat.find_eq_iff]; rfl
        · simp only [dif_neg h, Ne.symm hm, false_iff, not_and]; intro hmS; exact (h ⟨m, hmS⟩).elim
      rw [heq]; exact (hS_m k m).inter (MeasurableSet.biInter (to_countable _) fun j _ => (hS_m k j).compl)
  let approx : ℕ → Ω → ℂ := fun k => G.indicator fun ω => denseHPt (idx k ω)
  have happrox_m : ∀ k, Measurable (approx k) := fun k =>
    ((measurable_of_countable denseHPt).comp (hidx_m k)).indicator hG
  have hlim : ∀ ω, Tendsto (fun k => approx k ω) atTop
      (𝓝 (G.indicator (fun ω' => Function.invFunOn (ConformalImage.mapOut (B ω')) (QuantumZipper.H \ B ω') (w ω')) ω)) := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [approx, indicator_of_mem hω]
      have hg := ConformalImage.isMapOut_mapOut (hB ω hω)
      let ψ := Function.invFunOn (ConformalImage.mapOut (B ω)) (QuantumZipper.H \ B ω)
      have hψ_maps : MapsTo ψ QuantumZipper.H (QuantumZipper.H \ B ω) := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn hu; rwa [hg.1.2.injOn.leftInvOn_invFunOn hz]
      have hg_ψ : ∀ u ∈ QuantumZipper.H, ConformalImage.mapOut (B ω) (ψ u) = u := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn hu; rw [hg.1.2.injOn.leftInvOn_invFunOn hz]
      have hψ_cont : ContinuousAt ψ (w ω) :=
        (QuantumZipper.CA.differentiableOn_inv_of_isConformalBijection
          (hB ω hω).isOpen QuantumZipper.isOpen_H hg.1 hψ_maps hg_ψ).continuousOn.continuousAt
          (QuantumZipper.isOpen_H.mem_nhds (hw_H ω hω))
      have hgw_tend : Tendsto (fun k => ConformalImage.mapOut (B ω) (denseHPt (idx k ω))) atTop (𝓝 (w ω)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        filter_upwards [eventually_ge_atTop N] with k hk
        have hex := hex_S ω hω k
        have hspec : ω ∈ S k (idx k ω) := by simpa only [idx, dif_pos hex] using Nat.find_spec hex
        have hdist : ‖ConformalImage.mapOut (B ω) (denseHPt (idx k ω)) - w ω‖ < 1 / ((k : ℝ) + 1) := by
          simpa only [S, mem_inter_iff, mem_setOf_eq, indicator_of_mem hspec.1] using hspec.2
        rw [dist_eq_norm]
        exact hdist.trans (lt_of_le_of_lt
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) hN)
      exact (hψ_cont.tendsto.comp hgw_tend).congr fun k =>
        hg.1.2.injOn.leftInvOn_invFunOn (by simpa only [idx, dif_pos (hex_S ω hω k)] using (Nat.find_spec (hex_S ω hω k)).1.2)
    · simp only [approx, indicator_of_notMem hω]; exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.2 hlim)

/-- Congruence between `coordField` on `shift h c` (on `hWin`) and on `shift (restrictField U h) c`
(on `U ≤ hWin`) when `f₁ = f₂` and `a₁ = a₂` on `V` and `f₁ '' V ⊆ U`. -/
theorem coordField_congr_restrict {U V : Window} {f₁ f₂ : ℂ → ℂ} {a₁ a₂ : ℂ → ℝ} {σ c : ℝ}
    (hUH : U ≤ hWin)
    (hd : DifferentiableOn ℂ f₂ (points V)) (hi : InjOn f₂ (points V))
    (hd0 : ∀ z ∈ points V, deriv f₂ z ≠ 0)
    (ha_cont : ContinuousOn a₂ (points V))
    (hmaps : MapsTo f₂ (points V) (points U))
    (hf_eq : EqOn f₁ f₂ (points V)) (ha_eq : EqOn a₁ a₂ (points V)) (h : HField) :
    coordField V f₁ a₁ σ (shift h c) =
      coordField V f₂ a₂ σ (shift (restrictField U h) c) := by
  have hd1 : DifferentiableOn ℂ f₁ (points V) := hd.congr hf_eq
  have hi1 : InjOn f₁ (points V) := hi.congr (fun z hz => (hf_eq hz).symm)
  have hder_eq : ∀ z ∈ points V, deriv f₁ z = deriv f₂ z := fun z hz =>
    (Filter.eventually_of_mem (V.isOpen.mem_nhds hz) hf_eq).deriv_eq
  have hd0_1 : ∀ z ∈ points V, deriv f₁ z ≠ 0 := fun z hz => (hder_eq z hz).symm ▸ hd0 z hz
  have hmaps1 : MapsTo f₁ (points V) (points U) := fun z hz => hf_eq hz ▸ hmaps hz
  have hW1_U : N4_1.imgWin V f₁ hd1 hi1 ≤ U := fun _ ⟨z, hz, rfl⟩ => hmaps1 hz
  have hW2_U : N4_1.imgWin V f₂ hd hi ≤ U := fun _ ⟨z, hz, rfl⟩ => hmaps hz
  have hloc1 : LocallyIntegrableOn (fun z => -σ * a₁ z) (points V) :=
    ((continuousOn_const.mul (ha_cont.congr ha_eq)).locallyIntegrableOn V.isOpen.measurableSet)
  have hloc2 : LocallyIntegrableOn (fun z => -σ * a₂ z) (points V) :=
    ((continuousOn_const.mul ha_cont).locallyIntegrableOn V.isOpen.measurableSet)
  -- Show `coordField V f₂ a₂ σ (shift (restrictField U h) c)` satisfies `PullAdd f₁ (fun z => -σ * a₁ z) (shift h c)`!
  have hP2 : PullAdd f₂ (fun z => -σ * a₂ z) (shift (restrictField U h) c)
      (coordField V f₂ a₂ σ (shift (restrictField U h) c)) := by
    unfold coordField pullAdd
    have hEq := N4_1.pullAdd_eq_pull (O := V) (Ob := V) (U := U) hd hi hW2_U le_rfl hd0 hloc2 (shift (restrictField U h) c)
    exact Classical.epsilon_spec (p := PullAdd f₂ (fun z => -σ * a₂ z) (shift (restrictField U h) c))
      ⟨_, by
        intro φ
        let W := N4_1.imgWin V f₂ hd hi
        let hb := N4_1.bij_imgWin hd hi
        let ψ : Test U := InteractingSLE.GFF.testIncl W U (SupercriticalConformalCovariance.ZBConformal.confPushTest hb φ)
        refine ⟨ψ, ?_, fun z hz => ?_, ?_⟩
        · have hK : IsCompact (f₂ '' tsupport φ) :=
            φ.hasCompactSupport.isCompact.image_of_continuousOn (hd.continuousOn.mono φ.tsupport_subset)
          have hsupp : Function.support ψ ⊆ f₂ '' tsupport φ := fun y hy => by
            have hyW : y ∈ points W := by
              by_contra hn; apply hy
              rw [InteractingSLE.GFF.coe_testIncl hW2_U]
              exact image_eq_zero_of_notMem_tsupport fun hm =>
                hn ((SupercriticalConformalCovariance.ZBConformal.confPushTest hb φ).tsupport_subset hm)
            obtain ⟨x, hx, rfl⟩ := hyW
            refine ⟨x, subset_tsupport _ fun h0 => hy ?_, rfl⟩
            have h1 := N4_1.confPush_apply_image hd hi hd0 φ hx
            rw [h0] at h1
            have hn : ‖deriv f₂ x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 x hx))
            rw [InteractingSLE.GFF.coe_testIncl hW2_U]; exact (mul_eq_zero.1 h1).resolve_right hn
          exact (closure_minimal hsupp hK.isClosed).trans (image_mono φ.tsupport_subset)
        · rw [InteractingSLE.GFF.coe_testIncl hW2_U]; exact N4_1.confPush_apply_image hd hi hd0 φ hz
        · show (restrictField V (SupercriticalConformalCovariance.ZBConformal.distPullback hb
              (LQGMetric.restrictDist W (shift (restrictField U h) c))) + regular V (fun z => -σ * a₂ z)) φ = _
          rw [ContinuousLinearMap.add_apply, N25_2.restrictField_eq le_rfl, LQGMetric.restrictDist_apply,
            SupercriticalConformalCovariance.ZBConformal.distPullback_apply, LQGMetric.restrictDist_apply,
            N25_2.regular_apply hloc2]⟩
  have hP1 : PullAdd f₁ (fun z => -σ * a₁ z) (shift h c)
      (coordField V f₂ a₂ σ (shift (restrictField U h) c)) := fun φ => by
    obtain ⟨ψU, hsupp, hjac, heval⟩ := hP2 φ
    let ψH : HTest := InteractingSLE.GFF.testIncl U hWin ψU
    have hψ_val : ∀ y, ψH y = ψU y := fun y => InteractingSLE.GFF.coe_testIncl hUH ψU y
    refine ⟨ψH, ?_, fun z hz => ?_, ?_⟩
    · have hts : tsupport (ψH : ℂ → ℝ) = tsupport (ψU : ℂ → ℝ) := by
        congr 1; funext y; exact hψ_val y
      rw [hts]
      exact hsupp.trans (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, hf_eq hz⟩)
    · rw [hψ_val, hf_eq hz, hder_eq z hz]; exact hjac z hz
    · rw [heval, N25_2Pin.shift_apply, N25_2Pin.shift_apply]
      have hres : restrictField U h ψU = h ψH := by
        rw [N4_7.restrictField_apply hUH]; congr 1; ext y; rw [hψ_val, N4_7.asTest_apply hUH]
      have hmass : mass ψH = mass ψU := by unfold mass; congr 1; funext y; exact hψ_val y
      have hint : ∫ z, (-σ * a₂ z) * φ z = ∫ z, (-σ * a₁ z) * φ z :=
        integral_congr_ae (ae_of_all _ fun z => by
          by_cases hz : z ∈ points V
          · rw [ha_eq hz]
          · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm)
            simp [h0])
      rw [hres, hmass, hint]
  have hP1_self : PullAdd f₁ (fun z => -σ * a₁ z) (shift h c) (coordField V f₁ a₁ σ (shift h c)) := by
    unfold coordField pullAdd; exact Classical.epsilon_spec ⟨_, hP1⟩
  exact N4_1.pullAdd_unique hd0_1 hP1_self hP1

/-- Pushing `gffLaw U m` forward by `shift · c` gives `gffLaw U (fun z => m z + c)`. -/
theorem gffLaw_map_shift {U : Window} (hU : Greenian U) {m : ℂ → ℝ} (hm : Harmonic (points U) m) (c : ℝ) :
    (gffLaw U m).map (fun u : Fld U => shift u c) = gffLaw U (fun w => m w + c) := by
  have hm_loc : LocallyIntegrableOn m (points U) := hm.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hm'_loc : LocallyIntegrableOn (fun w => m w + c) (points U) :=
    (hm.continuousOn.add continuousOn_const).locallyIntegrableOn U.isOpen.measurableSet
  have hG1 := N25_2.gff_gffLaw hU hm_loc
  have hG2 := N25_2.gff_gffLaw hU hm'_loc
  have hsh_m : Measurable (fun u : Fld U => shift u c) := N25_2.measurable_add_fld _
  have hZ1 : LQGMetric.IsZeroBoundaryGFF U (fun u => u - regular U m) (gffLaw U m) :=
    N25_2.isZeroBoundaryGFF_gffLaw hU hm_loc
  have hZ2 : LQGMetric.IsZeroBoundaryGFF U (fun u => u - regular U (fun w => m w + c))
      (gffLaw U (fun w => m w + c)) := N25_2.isZeroBoundaryGFF_gffLaw hU hm'_loc
  have hZ1_map : LQGMetric.IsZeroBoundaryGFF U (fun u => u - regular U (fun w => m w + c))
      ((gffLaw U m).map (fun u => shift u c)) := by
    have hcomp_eq : (fun u : Fld U => shift u c - regular U (fun w => m w + c)) =
        fun u => u - regular U m := funext fun u => N25_2Pin.fld_ext fun φ => by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, N25_2Pin.shift_apply,
        N25_2.regular_apply hm_loc, N25_2.regular_apply hm'_loc]
      have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
      have hint1 : Integrable (fun w => m w * φ w) :=
        (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1
          (((hm.continuousOn.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK)
      have hint2 : Integrable (fun w => c * φ w) :=
        (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1
          ((continuousOn_const.mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK)
      have hadd : ∫ w, (m w + c) * φ w = (∫ w, m w * φ w) + c * mass φ := by
        calc ∫ w, (m w + c) * φ w = ∫ w, (m w * φ w + c * φ w) :=
              integral_congr_ae (ae_of_all _ fun w => add_mul _ _ _)
          _ = (∫ w, m w * φ w) + ∫ w, c * φ w := integral_add hint1 hint2
          _ = (∫ w, m w * φ w) + c * mass φ := by rw [integral_const_mul]; rfl
      rw [hadd]; ring
    haveI : IsProbabilityMeasure (gffLaw U m) := hG1.1
    refine ⟨Measure.isProbabilityMeasure_map hsh_m.aemeasurable,
      (measurable_id.sub measurable_const), ?_⟩
    have hproc := hZ1.2.2
    -- `hZ1` pushed forward by `shift · c` has the exact same centered process `u ↦ u - regular U (m + c)`!
    have heq_proc : (fun φ (u : Fld U) => (shift u c - regular U (fun w => m w + c)) φ) =
        fun φ u => (u - regular U m) φ := by ext φ u; rw [congrFun hcomp_eq u]
    exact (InteractingSLE.Restart.isZBGFFProcess_map hsh_m
      (fun φ => (LQGMetric.measurable_distOn_apply φ).comp (measurable_id.sub measurable_const))).2
      (by simpa only [Function.comp_def, heq_proc] using hproc)
  -- Two laws whose centered versions (`· - regular U (m + c)`) are both `IsZeroBoundaryGFF` are equal!
  have h1 := hZ1_map.map_eq hZ2
  have hadd_m : Measurable (fun u : Fld U => u + regular U (fun w => m w + c)) :=
    measurable_id.add measurable_const
  have hsub_m : Measurable (fun u : Fld U => u - regular U (fun w => m w + c)) :=
    measurable_id.sub measurable_const
  have h2 := congrArg (Measure.map (fun u : Fld U => u + regular U (fun w => m w + c))) h1
  rw [Measure.map_map hadd_m hsub_m, Measure.map_map hadd_m hsub_m] at h2
  have hid : ((fun u : Fld U => u + regular U (fun w => m w + c)) ∘
      fun u => u - regular U (fun w => m w + c)) = id := funext fun u => by simp
  rwa [hid, Measure.map_id, Measure.map_id] at h2

/-! ### 8. Shared exact wrappers for Loewner hulls, `ArgOf`, `paired`, `Nest`, and dyadic grid -/

/-- Exact wrapper for `InteractingSLE.Sec7.SideHeightGeom.fwdHull_eq_fillH_of_isGeneratingTrace`
for a generated stage at an alive time `s` (`(s : ℝ≥0∞) < a.life`). -/
theorem fwdHull_eq_fillH_alive {a : Stage} (hga : a.generated) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) = Restart.fillH (a.track s) :=
  InteractingSLE.Sec7.SideHeightGeom.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 hs

/-- Two real arguments of the same nonzero complex number differ by an integer multiple of `fullTurn`. -/
theorem argOf_eq_add_zsmul {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x = y + n * fullTurn := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx.1)
  have hcis : cis x = cis y := mul_left_cancel₀ hnorm (hx.2.symm.trans hy.2)
  change Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) at hcis
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
    Complex.re_ofNat, Complex.im_ofNat] at him
  unfold fullTurn
  linarith

/-- The paired law of an ordered word is the graph-pushforward of its field law. -/
theorem paired_eq_map_graphPath {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    paired k w = (w.field k).map (fun h => (graphPath k w h, h)) := by
  obtain ⟨hGm, hG⟩ := N15_6.fieldGraph_graphPath hk hw
  have hsnd := N37_3.paired_snd hk hw
  rw [← hsnd, Measure.map_map (hGm.prodMk measurable_id) measurable_snd]
  have hcongr : (fun p : Curve × HField => (graphPath k w p.2, p.2)) =ᵐ[paired k w] id :=
    hG.mono fun p hp => Prod.ext hp rfl
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- For a generated infinite-lifetime stage whose path is simple and a half-chord, every positive
capacity time `r > 0` corresponds to an interior curve parameter `u ∈ Ioo 0 1` with `a.path.run u = pt (a.η r)`. -/
theorem exists_run_eq_eta_of_pos {a : Stage} (hga : a.generated) (h0a : a.W 0 = 0) (hla : a.life = ⊤)
    (hsimp : a.path.Simple) (hch : halfChord a.path) {r : ℝ≥0} (hr : 0 < r) :
    ∃ u ∈ Ioo (0 : ℝ) 1, a.path.run u = pt (a.η r) := by
  let u : ℝ := StrongMarkov.cl a r
  have hu_mem : u ∈ unitInterval := StrongMarkov.cl_mem a r
  have hu_eq : a.path.run u = pt (a.η r) := run_cl_eq_pt_eta hga hla r
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have := hch.2.1
    rw [← h1, hu_eq] at this
    exact OnePoint.coe_ne_infty (a.η r) this
  have hu_ne0 : u ≠ 0 := by
    intro h0
    have htr0 : ∀ s ∈ Icc (0 : ℝ≥0) r, a.η s = 0 := fun s hs => by
      have hcs : StrongMarkov.cl a s = 0 :=
        le_antisymm (h0 ▸ StrongMarkov.cl_mono a hs.2) (StrongMarkov.cl_mem a s).1
      have hrun_s : a.path.run 0 = pt (a.η s) := hcs ▸ run_cl_eq_pt_eta hga hla s
      rw [hch.1] at hrun_s
      exact OnePoint.coe_injective hrun_s.symm
    have hsub_empty : Restart.fillH (a.track r) = ∅ := by
      have htr_sub : a.track r ⊆ {0} := by rintro _ ⟨s, hs, rfl⟩; exact htr0 s hs
      have hfill_sub : Restart.fillH (a.track r) ⊆ Restart.fillH {(0 : ℂ)} := Restart.fillH_mono htr_sub
      have hempty : Restart.fillH {(0 : ℂ)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        exact hz.2 (by
          -- Every `z ∈ H` connects to `∞` in `H \ {0} = H`!
          have h0_notH : (0 : ℂ) ∉ QuantumZipper.H := by simp [QuantumZipper.H]
          have hH_eq : QuantumZipper.H \ {(0 : ℂ)} = QuantumZipper.H := diff_singleton_eq_self h0_notH
          rw [hH_eq]
          exact ⟨z, hz.1, rfl⟩)
      exact Set.subset_eq_empty hfill_sub hempty
    have h0_eta : a.η 0 = 0 := by have := hga.1.2.1; rwa [h0a] at this
    have hhcap : 2 * (r : ℝ) = ConformalImage.hcap (Restart.fillH (a.track r)) :=
      N29_3.two_mul_eq_hcap hga.1.1 h0_eta r
    rw [hsub_empty, ConformalImage.hcap_empty] at hhcap
    linarith [NNReal.coe_pos.2 hr]
  exact ⟨u, ⟨lt_of_le_of_ne hu_mem.1 hu_ne0.symm, lt_of_le_of_ne hu_mem.2 hu_ne1⟩, hu_eq⟩

/-! ### 9. Exact `Nest` geometry lemmas -/

theorem nest_closure_middle_subset_outer {N : Nest} (hN : N.valid) :
    closure (onSphere N.middle.inside) ⊆ closure (onSphere N.outer.inside) :=
  closure_mono hN.2.2.2.2.2.2.1

theorem nest_closure_inner_subset_middle {N : Nest} (hN : N.valid) :
    closure (onSphere N.inner.inside) ⊆ closure (onSphere N.middle.inside) :=
  closure_mono hN.2.2.2.1.2.2.1

theorem nest_closure_inner_subset_outer {N : Nest} (hN : N.valid) :
    closure (onSphere N.inner.inside) ⊆ closure (onSphere N.outer.inside) :=
  N4_1.closure_inner_subset hN

theorem nest_inner_subset_middle {N : Nest} (hN : N.valid) :
    points N.inner.inside ⊆ points N.middle.inside :=
  N4_1.points_subset_of_onSphere hN.2.2.2.1.2.2.1

theorem nest_disjoint_inner_edge {A : Cap} (hA : A.valid) :
    Disjoint (onSphere A.inside) A.edge.trace := by
  obtain ⟨z₀, _, hcomp⟩ := hA.2.2.2.2.2.1
  rw [Set.disjoint_left]
  intro w hw
  rw [hcomp] at hw
  exact (connectedComponentIn_subset _ _ hw).2

theorem nest_closure_middle_inter_H_subset_outer {N : Nest} (hN : N.valid) :
    closure (points N.middle.inside) ∩ QuantumZipper.H ⊆ points N.outer.inside := by
  rintro z ⟨hz, hzH⟩
  have hpt : pt z ∈ closure (onSphere N.middle.inside) :=
    map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  have ho : pt z ∈ closure (onSphere N.outer.inside) :=
    closure_mono hN.2.2.2.2.2.2.1 hpt
  rw [closure_eq_self_union_frontier, N4_1.frontier_of_valid hN.2.2.1] at ho
  rcases ho with ⟨w, hw, hwe⟩ | he | ⟨r, _, hre⟩
  · exact OnePoint.coe_injective hwe ▸ hw
  · exact absurd he (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 hpt)
  · have heq : (r : ℂ) = z := OnePoint.coe_injective hre
    have h : 0 < z.im := hzH
    rw [← heq, Complex.ofReal_im] at h
    exact (lt_irrefl _ h).elim

theorem nest_inner_edge_inter_H_subset_middle {N : Nest} (hN : N.valid) {z : ℂ}
    (hz : pt z ∈ N.inner.edge.trace) (hzH : z ∈ QuantumZipper.H) :
    z ∈ points N.middle.inside := by
  have hpt : pt z ∈ closure (onSphere N.inner.inside) := by
    apply frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact Or.inl hz
  have hm : pt z ∈ closure (onSphere N.middle.inside) :=
    closure_mono hN.2.2.2.1.2.2.1 hpt
  rw [closure_eq_self_union_frontier, N4_1.frontier_of_valid hN.2.1] at hm
  rcases hm with ⟨w, hw, hwe⟩ | he | ⟨r, _, hre⟩
  · exact OnePoint.coe_injective hwe ▸ hw
  · exact absurd he (Set.disjoint_left.1 hN.2.2.2.1.2.2.2 hpt)
  · have heq : (r : ℂ) = z := OnePoint.coe_injective hre
    have h : 0 < z.im := hzH
    rw [← heq, Complex.ofReal_im] at h
    exact (lt_irrefl _ h).elim

theorem nest_exists_halfDisk_in_outer {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : x ∈ Ioo N.outer.l N.outer.r) :
    ∃ r > 0, Metric.ball (x : ℂ) r ∩ QuantumZipper.H ⊆ points N.outer.inside := by
  have hnot_edge : realPt x ∉ N.outer.edge.trace := by
    intro hmem
    have hcc := hN.2.2.1.2.2.1.1
    have hstart := hN.2.2.1.2.2.2.1
    have hfin := hN.2.2.1.2.2.2.2.1
    obtain ⟨u, hu, heq⟩ := hmem
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · have : (N.outer.l : ℂ) = (x : ℂ) := OnePoint.coe_injective (hstart.symm.trans heq)
      exact hx.1.ne (Complex.ofReal_injective this)
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · have : (N.outer.r : ℂ) = (x : ℂ) := OnePoint.coe_injective (hfin.symm.trans heq)
        exact hx.2.ne (Complex.ofReal_injective this).symm
      · have hhalf : N.outer.edge.run u ∈ half := hcc.2.2.2 ⟨hu0, hu1⟩
        rw [heq] at hhalf
        obtain ⟨w, hwH, hwe⟩ := hhalf
        have hw : w = (x : ℂ) := OnePoint.coe_injective hwe
        rw [hw] at hwH; simp [QuantumZipper.H] at hwH
  obtain ⟨ε, hε, hupper, _⟩ := N4_1.nhd_inside hN.2.2.1 ⟨hx.1.le, hx.2.le⟩ hnot_edge
  exact ⟨ε, hε, fun w ⟨hw, hwH⟩ => by
    obtain ⟨y, hy, hye⟩ := hupper w hw hwH
    exact OnePoint.coe_injective hye ▸ hy⟩

/-! ### 10. Dyadic complex grid rounding (`gridPt`) for measurability of `f(z_ω)` -/

/-- Rounds `z ∈ ℂ` to the nearest dyadic lattice point in `2⁻ⁿ ℤ + i 2⁻ⁿ ℤ`. -/
def gridPt (n : ℕ) (z : ℂ) : ℂ :=
  ((⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℂ) +
  ((⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℂ) * Complex.I

theorem measurable_gridPt (n : ℕ) : Measurable (gridPt n) := by
  unfold gridPt
  have h1 : Measurable fun z : ℂ => ((⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (((Int.measurable_floor.comp (Complex.continuous_re.measurable.mul measurable_const)).coe_int_real).div_const _)
  have h2 : Measurable fun z : ℂ => ((⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.measurable.comp
      (((Int.measurable_floor.comp (Complex.continuous_im.measurable.mul measurable_const)).coe_int_real).div_const _)).mul_const _
  exact h1.add h2

theorem countable_range_gridPt (n : ℕ) : (Set.range (gridPt n)).Countable := by
  let g : ℤ × ℤ → ℂ := fun p =>
    ((p.1 : ℝ) / (2 : ℝ) ^ n : ℂ) + ((p.2 : ℝ) / (2 : ℝ) ^ n : ℂ) * Complex.I
  exact (Set.countable_range g).mono fun w ⟨z, hz⟩ =>
    ⟨(⌊z.re * (2 : ℝ) ^ n⌋, ⌊z.im * (2 : ℝ) ^ n⌋), hz⟩

theorem tendsto_gridPt (z : ℂ) : Tendsto (fun n => gridPt n z) atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hre : |(gridPt n z).re - z.re| ≤ (1 / 2 : ℝ) ^ n := by
    have hfl := Int.floor_le (z.re * (2 : ℝ) ^ n)
    have hlt := Int.lt_floor_add_one (z.re * (2 : ℝ) ^ n)
    simp only [gridPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, zero_mul, sub_self, add_zero, one_div, inv_pow]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← div_le_iff₀ hpos] at hlt
      linarith [show (⌊z.re * (2 : ℝ) ^ n⌋ + 1 : ℝ) / (2 : ℝ) ^ n =
        (⌊z.re * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ by rw [add_div, one_div]]
    · rw [← div_le_iff₀ hpos] at hfl; linarith [inv_nonneg.2 hpos.le]
  have him : |(gridPt n z).im - z.im| ≤ (1 / 2 : ℝ) ^ n := by
    have hfl := Int.floor_le (z.im * (2 : ℝ) ^ n)
    have hlt := Int.lt_floor_add_one (z.im * (2 : ℝ) ^ n)
    simp only [gridPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_re, mul_one, zero_add, add_zero, one_div, inv_pow]
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, ← div_le_iff₀ hpos] at hlt
      linarith [show (⌊z.im * (2 : ℝ) ^ n⌋ + 1 : ℝ) / (2 : ℝ) ^ n =
        (⌊z.im * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ by rw [add_div, one_div]]
    · rw [← div_le_iff₀ hpos] at hfl; linarith [inv_nonneg.2 hpos.le]
  rw [dist_eq_norm]
  have hsub : gridPt n z - z =
      (((gridPt n z).re - z.re : ℝ) : ℂ) + (((gridPt n z).im - z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hsub]
  calc ‖(((gridPt n z).re - z.re : ℝ) : ℂ) + (((gridPt n z).im - z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((gridPt n z).re - z.re : ℝ) : ℂ)‖ + ‖(((gridPt n z).im - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(gridPt n z).re - z.re| + |(gridPt n z).im - z.im| := by simp [Complex.norm_real]
    _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := add_le_add hre him
    _ ≤ (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N := by
      gcongr <;> exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < ε / 2 + ε / 2 := add_lt_add hN hN
    _ = ε := add_halves ε

theorem argOf_inv_of_argOf {x : ℝ} {z : ℂ} (hx : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero hx.1, ?_⟩
  have hnorm : ‖z⁻¹‖ = ‖z‖⁻¹ := norm_inv z
  rw [hnorm, Complex.ofReal_inv]
  have hcis : cis (-x) = (cis x)⁻¹ := by
    unfold cis; rw [← Complex.exp_neg]; congr 1; simp
  rw [hcis, ← mul_inv, mul_comm (cis x)]
  exact congrArg Inv.inv hx.2

theorem pullAdd_shift_const (V : Window) {f : ℂ → ℂ} {g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hH : MapsTo f (points V) IGBlueprint.H) (hg : ContinuousOn g (points V))
    (c : ℝ) (h : HField) :
    pullAdd V f g (shift h c) = pullAdd V f (fun z => g z + c) h := by
  obtain ⟨P, hPs, hPe, hPu, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hH hg
  obtain ⟨P', hPs', hPe', hPu', hPj'⟩ := N4_6FieldCompose.pullAdd_rule hd hi hH (hg.add continuousOn_const)
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [hPe (shift h c) φ, hPe' h φ, N25_2Pin.shift_apply]
  have hPeq : P φ = P' φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hd0 : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      have hsq : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hd0)
      exact mul_right_cancel₀ hsq ((hPj φ z hz).trans (hPj' φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hPs φ hm)),
        image_eq_zero_of_notMem_tsupport (fun hm => hy (hPs' φ hm))]
  rw [hPeq]
  have hmass : c * mass (P' φ) = ∫ z, c * φ z := by
    unfold mass; rw [← integral_const_mul]
    exact hPu' (fun _ => c) φ
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hint1 : Integrable (fun z => g z * φ z) :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1
      (((hg.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK)
  have hint2 : Integrable (fun z => c * φ z) :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport (φ : ℂ → ℝ))).1
      ((continuousOn_const.mul φ.contDiff.continuous.continuousOn).integrableOn_compact hK)
  have hadd : ∫ z, (g z + c) * φ z = (∫ z, g z * φ z) + ∫ z, c * φ z := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
  rw [hadd, ← hmass]; ring

end IGBlueprint.Lib.N27_4
