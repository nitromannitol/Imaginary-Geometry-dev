import IGBlueprint.Lib.N79_1FomTxt
import IGBlueprint.Lib.N76_9FinGir
import IGBlueprint.Lib.N36_3Change
import IGBlueprint.Lib.N21_1DiskIntegrand
import IGBlueprint.Lib.N79_1FoeSum

/-!
# Node 79.1, `MeanMoveStep`: one path

* `kernel_lim`: off the disc about the mark, the pairings of the Poisson kernel with the layer tend to the drift
  `(cot (gap / 2) - cot (gap' / 2)) / √q` (from `KernelStep` and `Layer.edge`).
* `green_lim`: then the drift is square integrable and the Green potentials of the layer in the residual domain converge.
* `flow_uniq`: two force points with the same start and the same driver agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foe

open IGBlueprint IGBlueprint.Lib.N79_1Fom N21_1Pair

/-- The drift. -/
def drift (q : ℝ) (W V V' : Angle) (u : ℝ) : ℝ := (Real.cot ((V u.toNNReal - W u.toNNReal) / 2) - Real.cot ((V' u.toNNReal - W u.toNNReal) / 2)) / Real.sqrt q

theorem flow_uniq {W V V' : Angle} {x : ℝ} {T : ℝ≥0} (hW : Continuous W) (h : Flow W V x T) (h' : Flow W V' x T) : ∀ t ≤ T, V t = V' t := fun t ht => by
  have h1 := N76_9Fin.gap_uniq (X := fun s => V s - W s) (X' := fun s => V' s - W s) (a := 1) one_pos (h.1.sub hW) (h'.1.sub hW)
    (h.2 t ht).2.1 (h'.2 t ht).2.1 fun s hs => by
      show V s - W s - (V' s - W s) = _
      rw [(h.2 s (hs.trans ht)).2.2, (h'.2 s (hs.trans ht)).2.2]
      ring
  exact sub_left_injective h1

theorem kernel_lim (hK : KernelStep) {q w w' ε : ℝ} {φ : ℕ → DiskTest} (hφ : Layer q w w' ε φ) {r : Radial} {V V' : Angle} {T : ℝ≥0}
    (hW : Continuous r.W) (hw : w - r.W 0 ∈ Ioo 0 (2 * π)) (hw' : w' - r.W 0 ∈ Ioo 0 (2 * π)) (hε : |w' - w| < ε) (hg : ∀ t ≤ T, diskGenerated r.W t)
    (hoff : Off r.W w ε T) (hV : Flow r.W V w T) (hV' : Flow r.W V' w' T) {t : ℝ≥0} (ht : t ≤ T) :
    Tendsto (fun n => against (r.poisson t) (φ n)) atTop (𝓝 ((Real.cot ((V t - r.W t) / 2) - Real.cot ((V' t - r.W t) / 2)) / Real.sqrt q)) := by
  have h0 : ∀ n z, φ n z ≠ 0 → z ∈ ball (cis w) ε ∩ D := fun n z hz => by
    have h1 := subset_tsupport _ hz
    exact ⟨hφ.supp n h1, interior_subset ((φ n).tsupport_subset h1)⟩
  rcases hK r.W V V' w w' ε T hW hw hw' hε hg hoff hV hV' t ht with ⟨hVV, hd⟩ | ⟨hsub, h, h1, h2, h3⟩
  · rw [hVV, sub_self, zero_div]
    refine tendsto_const_nhds.congr fun n => ?_
    refine (integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)).symm
    by_cases hz : φ n z = 0
    · simp [hz]
    · have h4 : z ∉ r.dom t := fun hz' => Set.disjoint_left.1 hd (h0 n z hz).1 hz'
      simp [Radial.poisson, h4]
  · have hF : DifferentiableOn ℂ (fun z => radQ (radialMap r.W t z * cis (-r.W t))) (ball (cis w) ε ∩ D) := by
      have h4 : DifferentiableOn ℂ (radialMap r.W t) (ball (cis w) ε ∩ D) :=
        (N36_3.differentiableOn_radialMap (hW.comp continuous_real_toNNReal).continuousOn).mono hsub
      have h5 := h4.mul_const (cis (-r.W t))
      refine ((differentiableOn_const 1).add h5).div ((differentiableOn_const 1).sub h5) fun z hz h6 => ?_
      have h7 : ‖radialMap r.W t z‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem (hsub hz))
      have h8 : radialMap r.W t z * cis (-r.W t) = 1 := (sub_eq_zero.1 h6).symm
      have h9 := congrArg norm h8
      rw [norm_mul, norm_cis, mul_one, norm_one] at h9
      exact h7.ne h9
    have h4 := hφ.edge _ h hF h3
    rw [h1, h2] at h4
    refine h4.congr fun n => integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : φ n z = 0
    · simp [hz]
    · have h5 : z ∈ r.dom t := hsub (h0 n z hz)
      show (radQ (radialMap r.W t z * cis (-r.W t))).re * φ n z = r.poisson t z * φ n z
      rw [Radial.poisson, ite_eq_left h5]
      rfl

theorem green_sub {O : Set ℂ} (hO : IsOpen O) (hOD : O ⊆ D) (x y : DiskTest) :
    0 ≤ greenCov O x x - 2 * greenCov O x y + greenCov O y y := by
  have h := disk_greenCov_self_nonneg hO hOD (x + (-1 : ℝ) • y : DiskTest)
  rw [disk_greenCov_add_left hO hOD, disk_greenCov_add_right hO hOD, disk_greenCov_add_right hO hOD, disk_greenCov_smul_left hO hOD,
    disk_greenCov_smul_left hO hOD, disk_greenCov_smul_right hO hOD, disk_greenCov_smul_right hO hOD, disk_greenCov_comm hO hOD y x] at h
  linarith

/-- The tested Poisson kernel is square integrable up to `T`. -/
theorem poisson_memLp {r : Radial} (hW : Continuous r.W) {T : ℝ≥0} (φ : DiskTest)
    (h : IntervalIntegrable (fun v : ℝ => against (r.poisson v.toNNReal) φ * against (r.poisson v.toNNReal) φ) volume 0 T) :
    MemLp (fun v : ℝ => against (r.poisson v.toNNReal) φ) 2 (volume.restrict (Ioc 0 (T : ℝ))) := by
  have hm : Measurable fun v : ℝ => against (r.poisson v.toNNReal) φ := by
    have e : (fun v : ℝ => against (r.poisson v.toNNReal) φ) = fun v : ℝ => diskTestPoissonRead φ (InteractingSLE.Sec2.Assembly.enc r.W, v.toNNReal) :=
      funext fun v => (diskTestPoissonRead_eq hW v.toNNReal φ).symm
    rw [e]
    exact (measurable_diskTestPoissonRead φ).comp (measurable_const.prodMk continuous_real_toNNReal.measurable)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).1 h).congr (ae_of_all _ fun v => ?_)
  exact (sq _).symm

/-- **The Green potentials of the layer in the residual domain.** -/
theorem green_lim {q w w' ε : ℝ} {φ : ℕ → DiskTest} (hφ : Layer q w w' ε φ) {r : Radial} (hW : Continuous r.W) {T : ℝ≥0} (hO : IsOpen (r.residual T))
    (hG : ∀ ψ ξ : DiskTest, IntervalIntegrable (fun v : ℝ => against (r.poisson v.toNNReal) ψ * against (r.poisson v.toNNReal) ξ) volume 0 T ∧
      ∫ v in (0 : ℝ)..T, against (r.poisson v.toNNReal) ψ * against (r.poisson v.toNNReal) ξ = greenCov D ψ ξ - greenCov (r.residual T) ψ ξ)
    {θ : ℝ → ℝ} (hθ : ∀ u ∈ Ioc 0 (T : ℝ), Tendsto (fun n => against (r.poisson u.toNNReal) (φ n)) atTop (𝓝 (θ u))) {χ : DiskTest}
    (hχ : Disjoint (tsupport χ) (closedBall (cis w) ε)) :
    MemLp θ 2 (volume.restrict (Ioc 0 (T : ℝ))) ∧ Tendsto (fun n => greenCov (r.residual T) (φ n) χ) atTop
      (𝓝 (against (markDiff q w w') χ - ∫ u in (0 : ℝ)..T, against (r.poisson u.toNNReal) χ * θ u)) := by
  have hOD : r.residual T ⊆ D := sdiff_subset
  let a : DiskTest → ℝ → ℝ := fun ψ v => against (r.poisson v.toNNReal) ψ
  have hm : ∀ ψ, MemLp (a ψ) 2 (volume.restrict (Ioc 0 (T : ℝ))) := fun ψ => poisson_memLp hW ψ (hG ψ ψ).1
  have hI : ∀ ψ ξ, ∫ v in Ioc 0 (T : ℝ), a ψ v * a ξ v = greenCov D ψ ξ - greenCov (r.residual T) ψ ξ := fun ψ ξ => by
    rw [← (hG ψ ξ).2, intervalIntegral.integral_of_le T.coe_nonneg]
  have hdiff : ∀ ψ ξ, ∫ v in Ioc 0 (T : ℝ), (a ψ v - a ξ v) ^ 2 ≤ greenCov D ψ ψ - 2 * greenCov D ψ ξ + greenCov D ξ ξ := fun ψ ξ => by
    have i1 : Integrable (fun v => a ψ v * a ψ v) (volume.restrict (Ioc 0 (T : ℝ))) := (hm ψ).integrable_mul (hm ψ)
    have i2 : Integrable (fun v => a ψ v * a ξ v) (volume.restrict (Ioc 0 (T : ℝ))) := (hm ψ).integrable_mul (hm ξ)
    have i3 : Integrable (fun v => a ξ v * a ξ v) (volume.restrict (Ioc 0 (T : ℝ))) := (hm ξ).integrable_mul (hm ξ)
    have i4 : Integrable (fun v => a ψ v * a ψ v - 2 * (a ψ v * a ξ v)) (volume.restrict (Ioc 0 (T : ℝ))) := i1.sub (i2.const_mul 2)
    have e : ∫ v in Ioc 0 (T : ℝ), (a ψ v - a ξ v) ^ 2 = (∫ v in Ioc 0 (T : ℝ), a ψ v * a ψ v) - 2 * (∫ v in Ioc 0 (T : ℝ), a ψ v * a ξ v) +
        ∫ v in Ioc 0 (T : ℝ), a ξ v * a ξ v := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul 2), ← integral_add i4 i3]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      show (a ψ v - a ξ v) ^ 2 = a ψ v * a ψ v - 2 * (a ψ v * a ξ v) + a ξ v * a ξ v
      ring
    rw [e, hI, hI, hI]
    linarith [green_sub hO hOD ψ ξ]
  obtain ⟨c, hc⟩ := hφ.cauchy
  have hcau : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∫ v in Ioc 0 (T : ℝ), (a (φ n) v - a (φ m) v) ^ 2 ≤ δ := fun δ hδ => by
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := (Metric.tendsto_atTop.1 hc) (δ / 4) (by positivity)
    have hN' : ∀ n ≥ max N₁ N₂, ∀ m ≥ max N₁ N₂, |greenCov D (φ n) (φ m) - c| < δ / 4 := fun n hn m hm =>
      hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
    refine ⟨max N₁ N₂, fun n hn m hm => (hdiff _ _).trans ?_⟩
    have k1 := abs_lt.1 (hN' n hn n hn)
    have k2 := abs_lt.1 (hN' n hn m hm)
    have k3 := abs_lt.1 (hN' m hm m hm)
    linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
  obtain ⟨hθ2, hlim⟩ := l2_of_cauchy (fun n => hm (φ n)) hcau ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hθ))
  refine ⟨hθ2, ?_⟩
  have h1 := (hφ.mean χ hχ).sub (pair_lim (fun n => hm (φ n)) hθ2 (hm χ) hlim)
  have e : ∫ u in (0 : ℝ)..T, against (r.poisson u.toNNReal) χ * θ u = ∫ u in Ioc 0 (T : ℝ), θ u * a χ u := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg]
    exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)
  rw [e]
  refine h1.congr fun n => ?_
  rw [hI]
  ring

end IGBlueprint.Lib.N79_1Foe
