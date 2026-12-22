import IGBlueprint.Lib.N18_1FinLate

/-!
# Node 18.1: the limit of the late estimate

`log_near`: the logarithm of the derivative depends continuously on the driver and on the point.
`Appr.close_lim`: up to the closing time the angle of the limit flow tends to `π`, the end mark is seen
under a small angle, the argument of the derivative converges, uniformly near the point; and the
arguments of the derivatives of the approximations stay close to it for ever.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv IsForwardSol logDerivFwd)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE InteractingSLE.YuanCharacterisation
open IGBlueprint.Lib.N5_4Fin (Alive)

namespace IGBlueprint.Lib.N18_1Fin

theorem inv_sq_sub {u v : ℂ} {m d : ℝ} (hm : 0 < m) (hu : 2 * m ≤ ‖u‖) (hd : ‖v - u‖ ≤ d) (hdm : d ≤ m) :
    ‖2 / v ^ 2 - 2 / u ^ 2‖ ≤ d * (4 / m ^ 3) := by
  have hv : m ≤ ‖v‖ := by
    have := norm_sub_norm_le u v
    rw [norm_sub_rev] at this
    linarith
  have hu' : m ≤ ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hm.trans_le hu')
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hm.trans_le hv)
  have e : 2 / v ^ 2 - 2 / u ^ 2 = 2 * ((u - v) * (u⁻¹ * (v⁻¹ * v⁻¹) + u⁻¹ * u⁻¹ * v⁻¹)) := by
    field_simp; ring
  have h1 : ‖u⁻¹‖ ≤ m⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm hu'
  have h2 : ‖v⁻¹‖ ≤ m⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm hv
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hmi : 0 ≤ m⁻¹ := by positivity
  rw [e, norm_mul, norm_mul, Complex.norm_ofNat, norm_sub_rev]
  have h3 : ‖u⁻¹ * (v⁻¹ * v⁻¹) + u⁻¹ * u⁻¹ * v⁻¹‖ ≤ m⁻¹ * (m⁻¹ * m⁻¹) + m⁻¹ * m⁻¹ * m⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    gcongr
  calc 2 * (‖v - u‖ * ‖u⁻¹ * (v⁻¹ * v⁻¹) + u⁻¹ * u⁻¹ * v⁻¹‖)
      ≤ 2 * (d * (m⁻¹ * (m⁻¹ * m⁻¹) + m⁻¹ * m⁻¹ * m⁻¹)) := by gcongr
    _ = d * (4 / m ^ 3) := by field_simp; ring

/-- The logarithm of the derivative depends continuously on the driver and the point. -/
theorem log_near {W : ℝ → ℝ} (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : z ∈ H \ fwdHull W q) {ε : ℝ}
    (hε : 0 < ε) : ∃ r₀, 0 < r₀ ∧ ∀ W' : ℝ → ℝ, Continuous W' → (∀ t ∈ Icc (0 : ℝ) q, |W t - W' t| ≤ r₀) →
      ∀ y, dist y z < r₀ → ‖logDerivFwd W' q y - logDerivFwd W q z‖ ≤ ε := by
  obtain ⟨v, hv⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull hq hz.1 hz.2
  obtain ⟨m, hm, hlow⟩ := exists_two_mul_le_norm_of_isForwardSol hq hv
  set d := min m (ε / (4 / m ^ 3 * (q + 1))) with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨r₀, hr₀, h⟩ := sol_near hW hq hz hd0
  refine ⟨r₀, hr₀, fun W' hW' hWW y hy => ?_⟩
  obtain ⟨hy', hs⟩ := h W' hW' hWW y hy
  have h1 := (Ito.continuousOn_two_div_fwdMap_sq hW hq hz).intervalIntegrable_of_Icc hq (μ := volume)
  have h2 := (Ito.continuousOn_two_div_fwdMap_sq hW' hq hy').intervalIntegrable_of_Icc hq (μ := volume)
  have e : logDerivFwd W' q y - logDerivFwd W q z =
      -∫ s in (0 : ℝ)..q, (2 / fwdMap W' s y ^ 2 - 2 / fwdMap W s z ^ 2) := by
    rw [intervalIntegral.integral_sub h2 h1, logDerivFwd, logDerivFwd]; ring
  rw [e, norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d * (4 / m ^ 3)) fun s hs' => ?_).trans ?_
  · rw [uIoc_of_le hq] at hs'
    have hsI : s ∈ Icc (0 : ℝ) q := ⟨hs'.1.le, hs'.2⟩
    refine inv_sq_sub hm ?_ ?_ (min_le_left _ _)
    · rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv hsI]; exact hlow s hsI
    · rw [← dist_eq_norm]; exact (hs s hsI).le
  · rw [sub_zero, abs_of_nonneg hq]
    have h3 : d ≤ ε / (4 / m ^ 3 * (q + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have : 0 < 4 / m ^ 3 := by positivity
    nlinarith [mul_pos hd0 this]

theorem lEnd_ge {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {q : ℝ} (hq : 0 ≤ q) {x : ℝ} (hx : x < lEnd W q) :
    ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) q ∧ x < (fwdMap W q y).re := by
  obtain ⟨y₀, hy₀, hal₀⟩ := exists_alive_left hW hW0 hq
  have hne : {c : ℝ | ∃ y : ℝ, y < 0 ∧ Alive W (y : ℂ) q ∧ c = (fwdMap W q (y : ℂ)).re}.Nonempty :=
    ⟨_, y₀, hy₀, hal₀, rfl⟩
  obtain ⟨_, ⟨y, hy, hal, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hx
  exact ⟨y, hy, hal, hlt⟩

/-- The end mark is seen, uniformly near the point, under a small angle. -/
theorem Pkt.ends_unif {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {z : ℂ} (P : Pkt W η T z) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀, 0 ≤ q₀ ∧ q₀ < T ∧ ∃ r₀, 0 < r₀ ∧ (∀ y, dist y z < r₀ → y ∈ pkt η T z) ∧ ∀ q, q₀ ≤ q → q < T →
      ∀ y, dist y z < r₀ → arg (fwdMap W q y - lEnd W q) ≤ ε := by
  obtain ⟨q₀, h0, hT, hq⟩ := P.ends (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 P.isOpen z P.self
  refine ⟨q₀, h0, hT, r / 3, by positivity, fun y hy => hb (by rw [mem_ball]; linarith), fun q hq' hqT y hy => ?_⟩
  have hq0 := h0.trans hq'
  have hsub : ball y (2 * r / 3) ⊆ pkt η T z := fun v hv => hb (by
    rw [mem_ball] at *; have := dist_triangle v y z; linarith)
  have hyH : fwdMap W q y ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW hq0
    (P.out_hull hq0 hqT (hsub (mem_ball_self (by positivity))))
  by_contra hcon
  rw [not_le] at hcon
  have hc : ContinuousAt (fun x : ℝ => arg (fwdMap W q y - x)) (lEnd W q) := by
    have h1 : fwdMap W q y - (lEnd W q : ℂ) ∈ slitPlane := Or.inr (ne_of_gt (sub_mem_H hyH _))
    exact (continuousAt_arg h1).comp (f := fun x : ℝ => fwdMap W q y - (x : ℂ)) (by fun_prop)
  have hev := hc.eventually (lt_mem_nhds hcon)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨x, hx, hal, hlt⟩ := lEnd_ge P.hW P.hW0 hq0 (show lEnd W q - e / 2 < lEnd W q by linarith)
  have h1 := (hq q hq' hqT).1 x hx hal
  have hre := P.alive_real hq0 hal
  rw [hre] at h1
  set c := (fwdMap W q x).re with hc'
  have hout := P.out_hull hq0 hqT
  have h2 := N25_6Fin.harnack_im (G := fun ζ => Complex.log (fwdMap W q ζ - c)) (w := y) (r := 2 * r / 3)
    (by positivity) ?_ ?_ (v := z) (by rw [dist_comm]; linarith)
  · simp only [log_im] at h2
    have h3 : arg (fwdMap W q y - c) ≤ ε := by linarith
    have h4 := hball (y := lEnd W q - e / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have h5 := arg_mono hyH hlt.le
    linarith
  · refine DifferentiableOn.clog ?_ fun ζ hζ => ?_
    · exact ((QuantumZipper.FwdHolo.differentiableOn_fwdMap P.hW hq0).mono fun ζ hζ => hout (hsub hζ)).sub_const _
    · exact Or.inr (ne_of_gt (sub_mem_H (QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW hq0 (hout (hsub hζ))) c))
  · intro ζ hζ
    simp only [log_im]
    exact (arg_mem (sub_mem_H (QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW hq0 (hout (hsub hζ))) c)).1.le

namespace Appr

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {Wn : ℕ → ℝ → ℝ} {ηn : ℕ → ℝ → ℂ} (A : Appr W η Wn ηn)
include A

theorem map_tendsto (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) {y : ℂ} (hy : y ∈ H \ fwdHull W q) :
    Tendsto (fun n => fwdMap (Wn n) q y) atTop (𝓝 (fwdMap W q y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, h⟩ := map_near hW hq hy hε
  filter_upwards [A.close hq hr₀] with n hn
  exact (h (Wn n) (A.hW n) hn y (by rwa [dist_self])).2

theorem log_tendsto (hW : Continuous W) {q : ℝ} (hq : 0 ≤ q) {y : ℂ} (hy : y ∈ H \ fwdHull W q) :
    Tendsto (fun n => (logDerivFwd (Wn n) q y).im) atTop (𝓝 (logDerivFwd W q y).im) := by
  refine (continuous_im.tendsto _).comp ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r₀, hr₀, h⟩ := log_near hW hq hy (half_pos hε)
  filter_upwards [A.close hq hr₀] with n hn
  rw [dist_eq_norm]
  exact (h (Wn n) (A.hW n) hn y (by rwa [dist_self])).trans_lt (by linarith)

/-- **The limit of the late estimate.** -/
theorem close_lim {T : ℝ} {z : ℂ} (P : Pkt W η T z)
    (hleft : ∀ n, Tendsto (fun t => arg (fwdMap (Wn n) t z)) atTop (𝓝 π))
    (hmiss : ∀ q : NNRat, ∀ᵐ x : ℝ, x ∈ Ioo (lEnd W q) (rEnd W q) → ∀ u, 0 ≤ u → tail W q u ≠ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, 0 ≤ q ∧ q < T ∧ ∃ r₀, 0 < r₀ ∧ (∀ y, dist y z < r₀ → y ∈ pkt η T z) ∧
      (∀ t, q ≤ t → t < T → ∀ y, dist y z < r₀ → π - ε ≤ arg (fwdMap W t y) ∧
        |(logDerivFwd W t y).im - (logDerivFwd W q y).im| ≤ ε ∧ arg (fwdMap W t y - lEnd W t) ≤ ε) ∧
      ∀ᶠ n in atTop, ∀ t, q ≤ t → |(logDerivFwd (Wn n) t z).im - (logDerivFwd W q z).im| ≤ 2 * ε := by
  obtain ⟨q₁, h1, hT1, hl⟩ := A.late P hleft hε
  obtain ⟨q₂, h2, hT2, r₂, hr₂, hb, he⟩ := P.ends_unif hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hT1 hT2)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := h1.trans ((le_max_left _ _).trans hq1.le)
  have hq0' : 0 ≤ q := by exact_mod_cast hq0
  have hle1 : q₁ ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
  have hle2 : q₂ ≤ (q : ℝ) := (le_max_right _ _).trans hq1.le
  have hm := hmiss ⟨q, hq0'⟩
  obtain ⟨r₁, hr₁, hev⟩ := hl q hle1 hq2 hm
  refine ⟨q, hq0, hq2, min r₁ r₂, lt_min hr₁ hr₂, fun y hy => hb y (hy.trans_le (min_le_right _ _)), ?_, ?_⟩
  · intro t ht htT y hy
    have ht0 := hq0.trans ht
    have hyP := hb y (hy.trans_le (min_le_right _ _))
    have hyt := P.out_hull ht0 htT hyP
    have hyq := P.out_hull hq0 hq2 hyP
    have hF : fwdMap W t y ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap P.hW ht0 hyt
    refine ⟨?_, ?_, he t (hle2.trans ht) htT y (hy.trans_le (min_le_right _ _))⟩
    · have h3 : Tendsto (fun n => arg (fwdMap (Wn n) t y)) atTop (𝓝 (arg (fwdMap W t y))) :=
        (continuousAt_arg (Or.inr (ne_of_gt hF))).tendsto.comp (A.map_tendsto P.hW ht0 hyt)
      refine ge_of_tendsto h3 ?_
      filter_upwards [hev] with n hn
      have := (hn y (hy.trans_le (min_le_left _ _)) (t - q) (by linarith)).2.1
      rwa [add_sub_cancel] at this
    · refine le_of_tendsto ((A.log_tendsto P.hW ht0 hyt).sub (A.log_tendsto P.hW hq0 hyq)).abs ?_
      filter_upwards [hev] with n hn
      have := (hn y (hy.trans_le (min_le_left _ _)) (t - q) (by linarith)).2.2
      rwa [add_sub_cancel] at this
  · have hzq := P.out_hull hq0 hq2 P.self
    have h3 := A.log_tendsto P.hW hq0 hzq
    filter_upwards [hev, (Metric.tendsto_nhds.1 h3) ε hε] with n hn hn' t ht
    have h4 := (hn z (by rwa [dist_self]) (t - q) (by linarith)).2.2
    rw [add_sub_cancel] at h4
    rw [Real.dist_eq] at hn'
    calc _ = |((logDerivFwd (Wn n) t z).im - (logDerivFwd (Wn n) q z).im) +
          ((logDerivFwd (Wn n) q z).im - (logDerivFwd W q z).im)| := by ring_nf
      _ ≤ ε + ε := (abs_add_le _ _).trans (add_le_add h4 hn'.le)
      _ = 2 * ε := by ring

end Appr

end IGBlueprint.Lib.N18_1Fin
