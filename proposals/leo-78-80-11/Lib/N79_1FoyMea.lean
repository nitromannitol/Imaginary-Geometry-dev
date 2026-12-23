import IGBlueprint.Lib.N79_1FoyPot
import IGBlueprint.Lib.N79_1FoyEng

/-!
# Node 79.1, `LayerStep`: the Green potential of the layer

`exists_pot`: the potential of a test off the ball as real part of an analytic function, with the difference of its conjugate at two marks. `tst_mean`: the pairing
of the tests `tst` with such a test in the Green form converges.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate Real

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (green2)

/-- The Green form on the disc. -/
theorem green_disk (φ χ : DiskTest) : greenCov D φ χ = ∫ x, (∫ y, χ y * green2 x y) * φ x := by
  have h := diskCovariance_chart (U := dWin) (g := id)
    ⟨differentiableOn_id, by rw [dWin_D]; exact bijOn_id _⟩ φ χ
  rw [show points dWin = D from dWin_D] at h
  rw [h]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

theorem cis_one (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, norm_exp_ofReal_mul_I]

/-- The analytic form of the potential. -/
def pot (K : Set ℂ) (p : ℂ) (χ : ℂ → ℝ) (z : ℂ) : ℂ := ∫ y in K, ker p z y * χ y

theorem cont_right {O K : Set ℂ} {a : ℂ → ℂ → ℂ} (h : ContinuousOn (Function.uncurry a) (O ×ˢ K)) {z : ℂ} (hz : z ∈ O) : ContinuousOn (a z) K :=
  ContinuousOn.comp (g := Function.uncurry a) h (Continuous.prodMk_right z).continuousOn fun _ hy => mk_mem_prod hz hy

theorem pot_facts {O K : Set ℂ} {p : ℂ} {χ : ℂ → ℝ} (hO : IsOpen O) (hK : IsCompact K) (hχ : Continuous χ) (hN : ∀ x ∈ O ×ˢ K, Near p x.1 x.2) :
    DifferentiableOn ℂ (pot K p χ) O ∧ ∀ z ∈ O, (pot K p χ z).re = ∫ y in K, green2 z y * χ y ∧
      (pot K p χ z).im = ∫ y in K, (ker p z y).im * χ y ∧ IntegrableOn (fun y => (ker p z y).im * χ y) K := by
  have hdf : DifferentiableOn ℂ (fun z => ∫ y in K, ker p z y * χ y) O :=
    diff_param (a := ker p) (a' := fun z y => -conj y / (1 - z * conj y) - 1 / (z - y)) hO hK hχ
      (fun z hz y hy => Near.hasDeriv (hN (z, y) (mk_mem_prod hz hy))) (cont_ker hN) (cont_ker' hN)
  refine ⟨hdf, fun z hz => ?_⟩
  have hker : ContinuousOn (fun y => ker p z y) K := cont_right (cont_ker hN) hz
  have hχc : Continuous fun y => ((χ y : ℝ) : ℂ) := continuous_ofReal.comp hχ
  have hint : IntegrableOn (fun y => ker p z y * χ y) K := ContinuousOn.integrableOn_compact hK (hker.mul hχc.continuousOn)
  have hkim : ContinuousOn (fun y => (ker p z y).im) K := continuous_im.comp_continuousOn hker
  refine ⟨?_, ?_, ContinuousOn.integrableOn_compact hK (hkim.mul hχ.continuousOn)⟩
  · have h1 := (reCLM.integral_comp_comm hint).symm
    simp only [reCLM_apply, re_mul_ofReal] at h1
    refine h1.trans (setIntegral_congr_fun hK.measurableSet fun y hy => ?_)
    rw [(hN (z, y) ⟨hz, hy⟩).re]
  · have h1 := (imCLM.integral_comp_comm hint).symm
    simp only [imCLM_apply, im_mul_ofReal] at h1
    exact h1

theorem im_diff {w w' : ℝ} {y : ℂ} (h1 : Near (cis w) (cis w) y) (h2 : Near (cis w) (cis w') y) (hy1 : ‖y‖ < 1) (hf : |w' - w| < ‖cis w - y‖) :
    (ker (cis w) (cis w) y).im - (ker (cis w) (cis w') y).im = w' - w - 2 * ((1 - y * cis (-w)).arg - (1 - y * cis (-w')).arg) := by
  have hcj : ∀ x : ℝ, (1 - cis x * conj y).arg = -(1 - y * cis (-x)).arg := fun x => by
    have e1 : 1 - cis x * conj y = conj (1 - y * cis (-x)) := by
      have : conj (cis (-x)) = cis x := by rw [cis, cis, ← exp_conj]; simp
      rw [map_sub, map_one, map_mul, this, mul_comm]
    have hsl : 1 - y * cis (-x) ∈ slitPlane := by
      rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg, norm_mul, cis_one, mul_one]; exact hy1)
    rw [e1, arg_conj, ite_eq_right (slitPlane_arg_ne_pi hsl)]
  rw [h1.im, h2.im, hcj, hcj, arg_arc hy1 hf, div_self h1.ne, arg_one]
  ring

/-- The open set on which the potential is analytic. -/
theorem exists_dom {w ε : ℝ} {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ ball 0 1) (hfar : ∀ y ∈ K, ε < ‖cis w - y‖) :
    ∃ O : Set ℂ, IsOpen O ∧ ball (cis w) ε ∩ D ⊆ O ∧ (∀ x : ℝ, cis x ∈ ball (cis w) ε → cis x ∈ O) ∧ ∀ x ∈ O ×ˢ K, Near (cis w) x.1 x.2 := by
  obtain ⟨ρ, hρ, hKρ⟩ := exists_pos_lt_subset_ball one_pos hK.isClosed hKD
  refine ⟨ball (cis w) ε ∩ {z | ‖z‖ * ρ < 1}, isOpen_ball.inter (isOpen_lt (continuous_norm.mul continuous_const) continuous_const), fun z hz => ⟨hz.1, ?_⟩,
    fun x hx => ⟨hx, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · have h1 : ‖z‖ < 1 := by simpa [D] using hz.2
    have : ‖z‖ * ρ < 1 := by nlinarith [norm_nonneg z, hρ.1, hρ.2]
    exact this
  · have : ‖cis x‖ * ρ < 1 := by rw [cis_one, one_mul]; exact hρ.2
    exact this
  · have h1 : ‖x.2‖ < ρ := mem_ball_zero_iff.1 (hKρ hx.2)
    have h2 : ‖x.1‖ * ρ < 1 := hx.1.2
    rw [norm_mul, norm_conj]
    exact (mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)).trans_lt h2
  · have h1 : ‖x.1 - cis w‖ < ε := by rw [← dist_eq]; exact hx.1.1
    exact h1.trans (hfar _ hx.2)

theorem exists_pot {w ε : ℝ} (χ : DiskTest) (hdis : Disjoint (tsupport χ) (closedBall (cis w) ε)) :
    ∃ (F : ℂ → ℂ) (h : ℝ → ℝ), DifferentiableOn ℂ F (ball (cis w) ε ∩ D) ∧
      (∀ x : ℝ, cis x ∈ ball (cis w) ε → Tendsto F (𝓝[D] (cis x)) (𝓝 (I * h x))) ∧
      (∀ z ∈ ball (cis w) ε ∩ D, (F z).re = ∫ y, χ y * green2 z y) ∧
      ∀ w' : ℝ, |w' - w| < ε → h w - h w' = ∫ y, (w' - w - 2 * ((1 - y * cis (-w)).arg - (1 - y * cis (-w')).arg)) * χ y := by
  have hK : IsCompact (tsupport χ) := χ.hasCompactSupport
  have hKD : tsupport χ ⊆ ball 0 1 := χ.tsupport_subset.trans_eq dWin_D
  have hout : ∀ y ∉ tsupport χ, χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hχ : Continuous χ := χ.continuous
  generalize tsupport χ = K at hK hKD hout hdis
  generalize (χ : ℂ → ℝ) = χ at hout hχ
  have hfar : ∀ y ∈ K, ε < ‖cis w - y‖ := fun y hy => by
    have h1 := disjoint_left.1 hdis hy
    rwa [mem_closedBall, not_le, dist_comm, dist_eq] at h1
  obtain ⟨O, hO, hDO, hCO, hN⟩ := exists_dom hK hKD hfar
  obtain ⟨hFd, hf⟩ := pot_facts hO hK hχ hN
  generalize pot K (cis w) χ = F at hFd hf
  refine ⟨F, fun x => (F (cis x)).im, hFd.mono hDO, fun x hx => ?_, fun z hz => ?_, fun w' hw' => ?_⟩
  · have h1 := ((hFd.differentiableAt (hO.mem_nhds (hCO x hx))).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := D))
    have h2 : (F (cis x)).re = 0 := by
      rw [(hf _ (hCO x hx)).1]
      simp_rw [green2_circle (cis_one x), zero_mul, integral_zero]
    have h3 : I * ((F (cis x)).im : ℂ) = F (cis x) := by
      apply Complex.ext <;> simp [h2]
    rw [h3]; exact h1
  · rw [(hf z (hDO hz)).1, setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => by rw [hout y hy, mul_zero]]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)
  · have hε : 0 < ε := (abs_nonneg _).trans_lt hw'
    have ha : cis w ∈ O := hCO w (mem_ball_self hε)
    have hb : cis w' ∈ O := hCO w' (by rw [mem_ball, dist_eq]; exact (cis_dist w' w).trans_lt hw')
    simp only
    rw [(hf _ ha).2.1, (hf _ hb).2.1, ← integral_sub (hf _ ha).2.2 (hf _ hb).2.2]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy => by rw [hout y hy, mul_zero])
    refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
    rw [← sub_mul, im_diff (hN (cis w, y) ⟨ha, hy⟩) (hN (cis w', y) ⟨hb, hy⟩) (mem_ball_zero_iff.1 (hKD hy)) (hw'.trans (hfar y hy))]

/-- **The Green potential of the layer.** -/
theorem Good.tst_mean {r R w w' ε : ℝ} (H : Good r R w w' ε) (hw' : |w' - w| < ε) (c : ℝ) (χ : DiskTest)
    (hdis : Disjoint (tsupport χ) (closedBall (cis w) ε)) :
    Tendsto (fun n => greenCov D (H.tst c n) χ) atTop
      (𝓝 (-(c * mass r / 2) * ∫ y, (w' - w - 2 * ((1 - y * cis (-w)).arg - (1 - y * cis (-w')).arg)) * χ y)) := by
  obtain ⟨F, h, hF, hl, hre, hdiff⟩ := exists_pot χ hdis
  have h1 := H.tst_edge c F h hF hl
  rw [← hdiff w' hw', show -(c * mass r / 2) * (h w - h w') = c * ((h w' - h w) * mass r / 2) by ring]
  refine h1.congr fun n => ?_
  rw [green_disk]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (H.tst c n)
  · simp only
    rw [hre z ⟨H.tst_supp c n hz, ((H.tst c n).tsupport_subset.trans_eq dWin_D) hz⟩]
  · simp only
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

end IGBlueprint.Lib.N79_1Foy
