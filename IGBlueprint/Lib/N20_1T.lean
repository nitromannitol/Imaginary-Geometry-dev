import IGBlueprint.Lib.RadialHolo
import IGBlueprint.Lib.OneStrong
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1T

open IGBlueprint IGBlueprint.Lib

/-! # A measurable version of the radial tip

* `radialInv_stable`: Grönwall stability of the inverse radial map in the driver and the point.
  For continuous drivers `W₁, W₂` with `|W₁ - W₂| ≤ ε` on `[0, T]` and points `z₁, z₂` of modulus
  at most `ρ < 1`, `‖F₁ z₁ - F₂ z₂‖ ≤ gronwallBound ‖z₁ - z₂‖ K (L ε) T`.
* `continuous_psi`: hence `w ↦ radialInv w t (ρ cis (w t))` is continuous on `C(ℝ≥0, ℝ)` with the
  compact-open topology, so it is Borel, which is the evaluation σ-algebra.
* `tipM t g`: the limit, as `ρ ↑ 1`, of these values for the continuous path decoded from `g`. It is
  measurable in `g`, and it is the tip `radialTip g t` whenever `g` is continuous and the chain is
  generated at `t` (the inverse map is then continuous on the closed disk).
* `exists_measurable_tip`: the statement (MT).
-/

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_cis, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

theorem radField_sub_le (W₁ W₂ : Angle) (r : ℝ) {ρ : ℝ} (hρ : ρ < 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ ρ) :
    ‖radField W₁ r ζ - radField W₂ r ζ‖ ≤
      2 / ((1 - ρ) * (1 - ρ)) * |W₁ r.toNNReal - W₂ r.toNNReal| := by
  unfold radField
  set c₁ := cis (-W₁ r.toNNReal) with hc₁
  set c₂ := cis (-W₂ r.toNNReal) with hc₂
  have hpos : 0 < 1 - ρ := by linarith
  have hp : 1 - ρ ≤ ‖1 - ζ * c₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ζ * c₁)
    rw [norm_one, norm_mul, hc₁, norm_cis, mul_one] at this
    linarith
  have hq : 1 - ρ ≤ ‖1 - ζ * c₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ζ * c₂)
    rw [norm_one, norm_mul, hc₂, norm_cis, mul_one] at this
    linarith
  have hp0 : (1 : ℂ) - ζ * c₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    linarith
  have hq0 : (1 : ℂ) - ζ * c₂ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    linarith
  have key : ζ * radQ (ζ * c₁) - ζ * radQ (ζ * c₂) =
      2 * ζ * ζ * (c₁ - c₂) / ((1 - ζ * c₁) * (1 - ζ * c₂)) := by
    unfold radQ
    rw [mul_div_assoc', mul_div_assoc', div_sub_div _ _ hp0 hq0]
    congr 1
    ring
  have hc : ‖c₁ - c₂‖ ≤ |W₁ r.toNNReal - W₂ r.toNNReal| := by
    have := norm_cis_sub_le (-W₁ r.toNNReal) (-W₂ r.toNNReal)
    rw [show -W₁ r.toNNReal - -W₂ r.toNNReal = -(W₁ r.toNNReal - W₂ r.toNNReal) by ring,
      abs_neg] at this
    exact this
  have hζ1 : ‖ζ‖ ≤ 1 := hζ.trans hρ.le
  rw [key, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two]
  calc 2 * ‖ζ‖ * ‖ζ‖ * ‖c₁ - c₂‖ / (‖1 - ζ * c₁‖ * ‖1 - ζ * c₂‖)
      ≤ 2 * 1 * 1 * |W₁ r.toNNReal - W₂ r.toNNReal| / ((1 - ρ) * (1 - ρ)) := by
        apply div_le_div₀ (by positivity) _ (by positivity)
          (mul_le_mul hp hq hpos.le (norm_nonneg _))
        gcongr
    _ = _ := by ring

variable {W₁ W₂ : Angle} {T : ℝ≥0}

/-- Grönwall stability of the inverse radial map in the driver and the point. -/
theorem radialInv_stable
    (hW₁ : ContinuousOn (fun r : ℝ => W₁ r.toNNReal) (Icc 0 (T : ℝ)))
    (hW₂ : ContinuousOn (fun r : ℝ => W₂ r.toNNReal) (Icc 0 (T : ℝ)))
    {ρ : ℝ} (hρ : ρ < 1) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ ρ) (hz₂ : ‖z₂‖ ≤ ρ) {ε : ℝ}
    (hε : ∀ s ∈ Icc (0 : ℝ) T, |W₁ s.toNNReal - W₂ s.toNNReal| ≤ ε) :
    ‖radialInv W₁ T z₁ - radialInv W₂ T z₂‖ ≤
      gronwallBound ‖z₁ - z₂‖ (Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))))
        (2 / ((1 - ρ) * (1 - ρ)) * ε) T := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hmaps : MapsTo (fun r : ℝ => (T : ℝ) - r) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
    fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hD : ∀ {z : ℂ}, ‖z‖ ≤ ρ → z ∈ D := fun {z} h => by
    show z ∈ Metric.ball (0 : ℂ) 1
    exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨y₁, hy₁T, hy₁⟩ := backward_exists hW₁ (hD hz₁)
  obtain ⟨y₂, hy₂T, hy₂⟩ := backward_exists hW₂ (hD hz₂)
  rw [radialInv_eq_of_solOn hW₁ (hD hz₁) hy₁ hy₁T, radialInv_eq_of_solOn hW₂ (hD hz₂) hy₂ hy₂T]
  have hn₁ : ∀ r ∈ Icc (0 : ℝ) T, ‖y₁ r‖ ≤ ρ := fun r hr => by
    have : ‖y₁ r‖ ≤ ‖y₁ T‖ := hy₁.norm_mono hr hTm hr.2
    rw [hy₁T] at this
    linarith
  have hn₂ : ∀ r ∈ Icc (0 : ℝ) T, ‖y₂ r‖ ≤ ρ := fun r hr => by
    have : ‖y₂ r‖ ≤ ‖y₂ T‖ := hy₂.norm_mono hr hTm hr.2
    rw [hy₂T] at this
    linarith
  have hico : ∀ r ∈ Ico (0 : ℝ) T, Icc 0 (T : ℝ) ∈ 𝓝[Ici r] r :=
    fun r hr => Icc_mem_nhdsGE_of_mem hr
  have d₁ := solOn_rev hy₁
  have d₂ := solOn_rev hy₂
  have hL : (0 : ℝ) ≤ 2 / ((1 - ρ) * (1 - ρ)) :=
    div_nonneg zero_le_two (mul_self_nonneg _)
  have hb : ∀ r ∈ Ico (0 : ℝ) T, dist (revField W₁ T r (y₁ ((T : ℝ) - r)))
      (revField W₂ T r (y₁ ((T : ℝ) - r))) ≤ 2 / ((1 - ρ) * (1 - ρ)) * ε := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    unfold revField
    rw [dist_neg_neg, dist_eq_norm]
    exact (radField_sub_le W₁ W₂ _ hρ (hn₁ _ (hmaps hr'))).trans
      (mul_le_mul_of_nonneg_left (hε _ (hmaps hr')) hL)
  have key := dist_le_of_approx_trajectories_ODE_of_mem (v := revField W₂ T)
    (s := fun _ => closedBall (0 : ℂ) ρ)
    (K := Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))))
    (εf := 2 / ((1 - ρ) * (1 - ρ)) * ε) (εg := 0) (δ := ‖z₁ - z₂‖)
    (f := fun r => y₁ ((T : ℝ) - r)) (g := fun r => y₂ ((T : ℝ) - r))
    (fun r _ => revField_lipschitz W₂ T r hρ)
    (fun r hr => (d₁ r hr).continuousWithinAt)
    (fun r hr => (d₁ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    hb
    (fun r hr => mem_closedBall_zero_iff.2 (hn₁ _ (hmaps (Ico_subset_Icc_self hr))))
    (fun r hr => (d₂ r hr).continuousWithinAt)
    (fun r hr => (d₂ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (hico r hr))
    (fun r _ => by simp)
    (fun r hr => mem_closedBall_zero_iff.2 (hn₂ _ (hmaps (Ico_subset_Icc_self hr))))
    (by simp [hy₁T, hy₂T, dist_eq_norm]) T hTm
  rw [add_zero, dist_eq_norm] at key
  simpa using key

/-! ### Continuity in the driver -/

/-- The inverse radial map at `ρ cis (w t)`. -/
def psi (t : ℝ≥0) (ρ : ℝ) (w : C(ℝ≥0, ℝ)) : ℂ := radialInv w t ((ρ : ℂ) * cis (w t))

theorem continuousOn_toNNReal (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ => w r.toNNReal) (Icc 0 (T : ℝ)) :=
  (w.continuous.comp continuous_real_toNNReal).continuousOn

theorem continuous_psi (t : ℝ≥0) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Continuous (psi t ρ) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  set L : ℝ := 2 / ((1 - ρ) * (1 - ρ)) with hLe
  have hL : 0 ≤ L := div_nonneg zero_le_two (mul_self_nonneg _)
  set K : ℝ := ((Real.toNNReal (1 + L) : ℝ≥0) : ℝ) with hKe
  have hK : 0 < K := by
    rw [hKe, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hE : 0 ≤ Real.exp (K * t) - 1 := by
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK.le t.coe_nonneg)
    linarith
  set C : ℝ := ρ * Real.exp (K * t) + L / K * (Real.exp (K * t) - 1) with hCe
  have hC : 0 ≤ C := by positivity
  set e : ℝ := η / (C + 1) with hee
  have he : 0 < e := div_pos hη (by linarith)
  have heC : e * C < η := by
    rw [hee, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w₀))) (Icc 0 t) isCompact_Icc
  have hev := Metric.tendstoUniformlyOn_iff.1 hunif e he
  filter_upwards [hev] with w hw
  rw [dist_eq_norm]
  have hw' : ∀ s ∈ Icc (0 : ℝ) t, |w s.toNNReal - w₀ s.toNNReal| ≤ e := by
    intro s hs
    have := hw s.toNNReal ⟨by positivity, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hnz : ∀ u : ℝ, ‖(ρ : ℂ) * cis u‖ ≤ ρ := fun u => by
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have hb := radialInv_stable (continuousOn_toNNReal w t) (continuousOn_toNNReal w₀ t) h1
    (hnz (w t)) (hnz (w₀ t)) hw'
  have hδ : ‖(ρ : ℂ) * cis (w t) - (ρ : ℂ) * cis (w₀ t)‖ ≤ ρ * e := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    apply mul_le_mul_of_nonneg_left _ h0
    refine (norm_cis_sub_le _ _).trans ?_
    have := hw' t ⟨t.coe_nonneg, le_rfl⟩
    simpa using this
  rw [gronwallBound_of_K_ne_0 hK.ne'] at hb
  unfold psi
  refine lt_of_le_of_lt hb ?_
  calc ‖(ρ : ℂ) * cis (w t) - (ρ : ℂ) * cis (w₀ t)‖ * Real.exp (K * t) +
        L * e / K * (Real.exp (K * t) - 1)
      ≤ ρ * e * Real.exp (K * t) + L * e / K * (Real.exp (K * t) - 1) := by
        gcongr
    _ = e * C := by
        rw [hCe]
        field_simp
    _ < η := heC

theorem measurable_psi (t : ℝ≥0) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Measurable (psi t ρ) :=
  (continuous_psi t h0 h1).measurable

/-- At a fixed point of the disk the inverse radial map is continuous in the driver. -/
theorem continuous_radialInv_point (t : ℝ≥0) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous fun w : C(ℝ≥0, ℝ) => radialInv w t z := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  set ρ : ℝ := ‖z‖
  set L : ℝ := 2 / ((1 - ρ) * (1 - ρ)) with hLe
  have hL : 0 ≤ L := div_nonneg zero_le_two (mul_self_nonneg _)
  set K : ℝ := ((Real.toNNReal (1 + L) : ℝ≥0) : ℝ) with hKe
  have hK : 0 < K := by
    rw [hKe, Real.coe_toNNReal _ (by linarith)]
    linarith
  set C : ℝ := L / K * (Real.exp (K * t) - 1) with hCe
  have hC : 0 ≤ C := by
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK.le t.coe_nonneg)
    have : 0 ≤ Real.exp (K * t) - 1 := by linarith
    positivity
  set e : ℝ := η / (C + 1) with hee
  have he : 0 < e := div_pos hη (by linarith)
  have heC : e * C < η := by
    rw [hee, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w₀))) (Icc 0 t) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif e he] with w hw
  rw [dist_eq_norm]
  have hw' : ∀ s ∈ Icc (0 : ℝ) t, |w s.toNNReal - w₀ s.toNNReal| ≤ e := by
    intro s hs
    have := hw s.toNNReal ⟨by positivity, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hb := radialInv_stable (continuousOn_toNNReal w t) (continuousOn_toNNReal w₀ t) hz
    le_rfl le_rfl hw'
  rw [gronwallBound_of_K_ne_0 hK.ne', sub_self, norm_zero] at hb
  simp only [zero_mul, zero_add] at hb
  refine lt_of_le_of_lt hb ?_
  calc L * e / K * (Real.exp (K * t) - 1) = e * C := by
        rw [hCe]
        field_simp
    _ < η := heC

/-! ### The measurable tip -/

/-- The continuous path decoded from `g`, as a continuous map. -/
def toC (g : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  (MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ).symm (OneStrong.decC g)

theorem measurable_toC : Measurable toC :=
  (MeasurableEquiv.measurable _).comp OneStrong.measurable_decC

theorem toC_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) : toC g = ⟨g, hg⟩ := by
  ext s
  simp [toC, OneStrong.decC, OneStrong.decP_of_continuous hg]

/-- Radii increasing to `1`. -/
def rho (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1)

theorem rho_nonneg (m : ℕ) : 0 ≤ rho m := by
  unfold rho
  have : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  linarith

theorem rho_lt_one (m : ℕ) : rho m < 1 := by
  unfold rho
  have : 0 < 1 / ((m : ℝ) + 1) := by positivity
  linarith

theorem tendsto_rho : Tendsto rho atTop (𝓝 1) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  rw [sub_zero] at this
  exact this

/-- The measurable tip: the radial limit of the inverse map at the driver. -/
def tipM (t : ℝ≥0) (g : ℝ≥0 → ℝ) : ℂ := limUnder atTop fun m : ℕ => psi t (rho m) (toC g)

theorem measurable_tipM (t : ℝ≥0) : Measurable (tipM t) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun (m : ℕ) g => psi t (rho m) (toC g))
    fun m => ((measurable_psi t (rho_nonneg m) (rho_lt_one m)).comp
      measurable_toC).stronglyMeasurable).measurable

/-- On a generated chain the inverse map at `ρ cis (g t)` tends to the tip as `ρ ↑ 1`. -/
theorem tendsto_radialInv_tip {g : Angle} {t : ℝ≥0} (hgen : diskGenerated g t) :
    Tendsto (fun m : ℕ => radialInv g t (((rho m : ℝ) : ℂ) * cis (g t))) atTop
      (𝓝 (radialTip g t)) := by
  unfold radialTip
  have hcont : ContinuousOn (radialInv g t) (closure D) := hgen.1
  have hc : cis (g t) ∈ closure D := by
    unfold D
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_cis]
  have hlim : Tendsto (fun m : ℕ => ((rho m : ℝ) : ℂ) * cis (g t)) atTop
      (𝓝[closure D] (cis (g t))) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rho).mul_const (cis (g t))
      simpa using h
    · refine Eventually.of_forall fun m => ?_
      unfold D
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_mul, norm_cis, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg m)]
      exact (rho_lt_one m).le
  exact (hcont _ hc).tendsto.comp hlim

theorem tipM_eq {g : Angle} (hg : Continuous g) {t : ℝ≥0} (hgen : diskGenerated g t) :
    tipM t g = radialTip g t := by
  unfold tipM
  rw [toC_of_continuous hg]
  exact (tendsto_radialInv_tip hgen).limUnder_eq

open Classical in
theorem measurable_tuple : Measurable fun r : Radial =>
    (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
  Measurable.of_comap_le le_rfl

theorem measurable_W : Measurable fun r : Radial => r.W :=
  measurable_fst.comp measurable_tuple

/-- (MT): a measurable version of the tip on valid paths with infinite lifetime. -/
theorem exists_measurable_tip (t : ℝ≥0) : ∃ f : Radial → ℂ, Measurable f ∧
    ∀ r : Radial, r.valid → r.life = ⊤ → Continuous r.W → f r = r.tip t := by
  refine ⟨fun r => tipM t r.W, (measurable_tipM t).comp measurable_W, ?_⟩
  intro r hv hl hc
  exact tipM_eq hc (hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top))

end IGBlueprint.Lib.N20_1T
