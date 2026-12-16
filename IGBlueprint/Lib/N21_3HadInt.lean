import IGBlueprint.Lib.N21_3Had

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal Real

/-! # Node 21.3: the integrated Hadamard variation along the radial flow

* `log_norm_diskSol_sub`: `log |y_T| − log |z| = ∫₀ᵀ Re radQ(y_u cis(−W_u)) du` for a solution
  from `z ≠ 0` (the derivative is nonnegative, hence integrable).
* `norm_sub_radialMap_le`: a uniform Lipschitz bound in the starting point for solutions whose
  endpoints lie in `B̄(0, ρ)`, `ρ < 1`.
* `continuousOn_radialMap2`: `(u, w) ↦ g_u(w)` is jointly continuous on `[0, T] × U`, when
  `U = radialDomain W T` is open and `g_T` is continuous on it.
* `integral_log_norm_radialMap`: for a continuous test `f` with compact support in `U`,

    `∫ f(w) (log |g_T(w)| − log |w|) dw = ∫₀ᵀ ∫ f(w) Re radQ(g_u(w) cis(−W_u)) dw du`,

  the integrated form of IG.tex `dG_{fp} = −P_t(f) dt`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

variable {W : Angle} {T : ℝ≥0}

/-- The radial kernel `Re radQ(ζ cis(−W_u))`. -/
def hadK (W : Angle) (u : ℝ) (ζ : ℂ) : ℝ := (radQ (ζ * cis (-W u.toNNReal))).re

theorem solOn_of_diskSol {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) : SolOn W 0 T y :=
  fun r hr => ⟨h.2.1 hr, h.2.2 r hr⟩

theorem norm_cis_mul_lt {ζ : ℂ} (hζ : ζ ∈ D) (u : ℝ) : ‖ζ * cis (-W u.toNNReal)‖ < 1 := by
  rw [norm_mul, norm_cis, mul_one]; exact mem_ball_zero_iff.1 hζ

theorem hadK_nonneg {ζ : ℂ} (hζ : ζ ∈ D) (u : ℝ) : 0 ≤ hadK W u ζ :=
  re_radQ_nonneg (norm_cis_mul_lt hζ u)

/-- **The pointwise integrated Hadamard formula.** -/
theorem log_norm_diskSol_sub {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) (hz : z ≠ 0) :
    Real.log ‖y T‖ - Real.log ‖z‖ = ∫ u in (0 : ℝ)..T, hadK W u (y u) := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t => Real.log ‖y t‖) (hadK W x (y x)) x :=
    fun x hx => (hasDerivWithinAt_log_norm_diskSol h hz (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hcont : ContinuousOn (fun t => Real.log ‖y t‖) (Icc 0 (T : ℝ)) :=
    fun x hx => (hasDerivWithinAt_log_norm_diskSol h hz hx).continuousWithinAt
  have hpos : ∀ x ∈ Ioo (0 : ℝ) T, 0 ≤ hadK W x (y x) :=
    fun x hx => hadK_nonneg (h.2.1 (Ioo_subset_Icc_self hx)) x
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le T.coe_nonneg hcont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).2 hint), h.1]

theorem radialMap_toNNReal {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) : radialMap W u.toNNReal z = y u := by
  have hle : u.toNNReal ≤ T := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  rw [radialMap_eq_of_le h hle, Real.coe_toNNReal _ hu.1]

/-- Solutions stay inside the disk of radius `‖y T‖`. -/
theorem norm_diskSol_le {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) : ‖y u‖ ≤ ‖y T‖ :=
  (solOn_of_diskSol h).norm_mono hu ⟨T.coe_nonneg, le_rfl⟩ hu.2

/-- The Lipschitz constant of the radial field on `B̄(0, ρ)`. -/
def lipK (ρ : ℝ) : ℝ≥0 := Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ)))

/-- **Uniform Lipschitz bound in the starting point.** -/
theorem norm_sub_radialMap_le {ρ : ℝ} (hρ : ρ < 1) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ radialDomain W T)
    (h₂ : z₂ ∈ radialDomain W T) (hb₁ : ‖radialMap W T z₁‖ ≤ ρ) (hb₂ : ‖radialMap W T z₂‖ ≤ ρ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    ‖radialMap W u.toNNReal z₁ - radialMap W u.toNNReal z₂‖ ≤
      ‖z₁ - z₂‖ * Real.exp (lipK ρ * T) := by
  obtain ⟨y₁, hy₁⟩ := h₁
  obtain ⟨y₂, hy₂⟩ := h₂
  rw [radialMap_eq hy₁] at hb₁
  rw [radialMap_eq hy₂] at hb₂
  have hs₁ : ∀ r ∈ Ico (0 : ℝ) T, y₁ r ∈ closedBall (0 : ℂ) ρ := fun r hr =>
    mem_closedBall_zero_iff.2 ((norm_diskSol_le hy₁ (Ico_subset_Icc_self hr)).trans hb₁)
  have hs₂ : ∀ r ∈ Ico (0 : ℝ) T, y₂ r ∈ closedBall (0 : ℂ) ρ := fun r hr =>
    mem_closedBall_zero_iff.2 ((norm_diskSol_le hy₂ (Ico_subset_Icc_self hr)).trans hb₂)
  have := dist_le_of_trajectories_ODE_of_mem (v := radField W)
    (s := fun _ => closedBall (0 : ℂ) ρ)
    (fun r _ => radQ_field_lipschitz (cis (-W r.toNNReal)) (norm_cis _) hρ)
    (diskSol_continuousOn hy₁) (diskSol_hasDerivWithinAt_Ici hy₁) hs₁
    (diskSol_continuousOn hy₂) (diskSol_hasDerivWithinAt_Ici hy₂) hs₂
    (δ := dist z₁ z₂) (by rw [hy₁.1, hy₂.1]) u hu
  rw [radialMap_toNNReal hy₁ hu, radialMap_toNNReal hy₂ hu, ← dist_eq_norm, ← dist_eq_norm]
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left hu.2 (lipK ρ).coe_nonneg

/-- **Joint continuity of the radial flow.** -/
theorem continuousOn_radialMap2 (hU : IsOpen (radialDomain W T))
    (hg : ContinuousOn (radialMap W T) (radialDomain W T)) :
    ContinuousOn (fun p : ℝ × ℂ => radialMap W p.1.toNNReal p.2)
      (Icc (0 : ℝ) T ×ˢ radialDomain W T) := by
  rintro ⟨u₀, w₀⟩ ⟨hu₀, hw₀⟩
  have hgw₀ : ‖radialMap W T w₀‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem hw₀)
  set ρ := (‖radialMap W T w₀‖ + 1) / 2 with hρdef
  have hρ : ρ < 1 := by rw [hρdef]; linarith
  have hlt : ‖radialMap W T w₀‖ < ρ := by rw [hρdef]; linarith
  obtain ⟨y₀, hy₀⟩ := hw₀
  have hnear : ∀ᶠ w in 𝓝 w₀, w ∈ radialDomain W T ∧ ‖radialMap W T w‖ < ρ := by
    have h1 : ∀ᶠ w in 𝓝 w₀, w ∈ radialDomain W T := hU.mem_nhds ⟨y₀, hy₀⟩
    have h2 : ∀ᶠ w in 𝓝 w₀, ‖radialMap W T w‖ < ρ :=
      ((hg.continuousAt (hU.mem_nhds ⟨y₀, hy₀⟩)).norm.eventually (gt_mem_nhds hlt))
    exact h1.and h2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  rw [Metric.continuousWithinAt_iff]
  intro e he
  set C := Real.exp (lipK ρ * T) with hC
  have hC0 : 0 < C := Real.exp_pos _
  have hyc := (diskSol_continuousOn hy₀) u₀ hu₀
  rw [Metric.continuousWithinAt_iff] at hyc
  obtain ⟨δ₁, hδ₁, hy₁⟩ := hyc (e / 2) (by linarith)
  refine ⟨min (min ε δ₁) (e / 2 / C), by positivity, ?_⟩
  rintro ⟨u, w⟩ ⟨hu, hw⟩ hd
  have hd1 : dist u u₀ < min (min ε δ₁) (e / 2 / C) := lt_of_le_of_lt (le_max_left _ _) hd
  have hd2 : dist w w₀ < min (min ε δ₁) (e / 2 / C) := lt_of_le_of_lt (le_max_right _ _) hd
  have hwb := hball (lt_of_lt_of_le hd2 ((min_le_left _ _).trans (min_le_left _ _)))
  have hA : ‖radialMap W u.toNNReal w - radialMap W u.toNNReal w₀‖ ≤ ‖w - w₀‖ * C :=
    norm_sub_radialMap_le hρ hwb.1 ⟨y₀, hy₀⟩ hwb.2.le hlt.le hu
  have hB : dist (y₀ u) (y₀ u₀) < e / 2 :=
    hy₁ hu (lt_of_lt_of_le hd1 ((min_le_left _ _).trans (min_le_right _ _)))
  have hwC : ‖w - w₀‖ * C < e / 2 := by
    have := lt_of_lt_of_le hd2 (min_le_right _ _)
    rw [dist_eq_norm, lt_div_iff₀ hC0] at this
    exact this
  show dist (radialMap W u.toNNReal w) (radialMap W u₀.toNNReal w₀) < e
  rw [radialMap_toNNReal hy₀ hu] at hA
  rw [radialMap_toNNReal hy₀ hu₀, dist_eq_norm]
  rw [dist_eq_norm] at hB
  calc ‖radialMap W u.toNNReal w - y₀ u₀‖
      ≤ ‖radialMap W u.toNNReal w - y₀ u‖ + ‖y₀ u - y₀ u₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < e := by linarith

/-- The integrand of the integrated Hadamard formula. -/
def hadF (W : Angle) (f : ℂ → ℝ) (p : ℂ × ℝ) : ℝ := f p.1 * hadK W p.2 (radialMap W p.2.toNNReal p.1)

theorem continuousAt_radQ {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ContinuousAt radQ ξ := by
  have h1 : (1 : ℂ) - ξ ≠ 0 := by
    intro h
    have : ξ = 1 := by linear_combination -h
    rw [this, norm_one] at hξ
    exact lt_irrefl _ hξ
  exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1

theorem continuousOn_hadF (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    (hU : IsOpen (radialDomain W T)) (hg : ContinuousOn (radialMap W T) (radialDomain W T))
    {f : ℂ → ℝ} (hf : Continuous f) (hfs : tsupport f ⊆ radialDomain W T) :
    ContinuousOn (hadF W f) (univ ×ˢ Icc (0 : ℝ) T) := by
  rintro ⟨w, u⟩ ⟨-, hu⟩
  by_cases hw : w ∈ tsupport f
  · have hwU := hfs hw
    set t := (univ ×ˢ Icc (0 : ℝ) T) ∩ (radialDomain W T ×ˢ univ) with htdef
    have ht : t ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) T] (w, u) :=
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (hU.mem_nhds hwU) univ_mem))
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ ht
    have hG : ContinuousOn (fun p : ℂ × ℝ => radialMap W p.2.toNNReal p.1) t :=
      (continuousOn_radialMap2 hU hg).comp continuous_swap.continuousOn
        fun p hp => ⟨hp.1.2, hp.2.1⟩
    have hc : ContinuousOn (fun p : ℂ × ℝ => cis (-W p.2.toNNReal)) t := by
      have hcis : Continuous cis := by unfold cis; fun_prop
      exact hcis.comp_continuousOn ((hW.comp continuous_snd.continuousOn
        fun p hp => hp.1.2).neg)
    have hwt : (w, u) ∈ t := ⟨⟨mem_univ _, hu⟩, hwU, mem_univ _⟩
    have hprod := (hG.mul hc) (w, u) hwt
    obtain ⟨y, hy⟩ := hwU
    have hmem : radialMap W u.toNNReal w ∈ D := by
      rw [radialMap_toNNReal hy hu]; exact hy.2.1 hu
    have hQ : ContinuousWithinAt (fun p : ℂ × ℝ =>
        radQ (radialMap W p.2.toNNReal p.1 * cis (-W p.2.toNNReal))) t (w, u) :=
      ContinuousAt.comp_continuousWithinAt (g := radQ)
        (f := fun p : ℂ × ℝ => radialMap W p.2.toNNReal p.1 * cis (-W p.2.toNNReal))
        (continuousAt_radQ (norm_cis_mul_lt (W := W) hmem u)) hprod
    have hK : ContinuousWithinAt (fun p : ℂ × ℝ => hadK W p.2 (radialMap W p.2.toNNReal p.1))
        t (w, u) :=
      Complex.continuous_re.continuousAt.comp_continuousWithinAt hQ
    exact ((hf.comp continuous_fst).continuousWithinAt).mul hK
  · have hev : (fun _ : ℂ × ℝ => (0 : ℝ)) =ᶠ[𝓝 (w, u)] hadF W f := by
      have hn : (tsupport f)ᶜ ×ˢ (univ : Set ℝ) ∈ 𝓝 (w, u) :=
        prod_mem_nhds ((isClosed_tsupport f).isOpen_compl.mem_nhds hw) univ_mem
      filter_upwards [hn] with p hp
      simp only [hadF, image_eq_zero_of_notMem_tsupport hp.1, zero_mul]
    exact (continuousAt_const.congr hev).continuousWithinAt

/-- **The integrated Hadamard formula.** -/
theorem integral_log_norm_radialMap
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    (hU : IsOpen (radialDomain W T)) (hg : ContinuousOn (radialMap W T) (radialDomain W T))
    {f : ℂ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ radialDomain W T) :
    ∫ w, f w * (Real.log ‖radialMap W T w‖ - Real.log ‖w‖) =
      ∫ u in (0 : ℝ)..T, ∫ w, f w * hadK W u (radialMap W u.toNNReal w) := by
  have hpt : ∀ w : ℂ, w ≠ 0 → f w * (Real.log ‖radialMap W T w‖ - Real.log ‖w‖) =
      ∫ u in (0 : ℝ)..T, hadF W f (w, u) := by
    intro w hw
    by_cases hwU : w ∈ radialDomain W T
    · obtain ⟨y, hy⟩ := hwU
      rw [radialMap_eq hy, log_norm_diskSol_sub hy hw]
      simp only [hadF]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      simp only [radialMap_toNNReal hy hu]
    · have hf0 : f w = 0 := image_eq_zero_of_notMem_tsupport fun h => hwU (hfs h)
      simp [hadF, hf0]
  have hne : ∀ᵐ w ∂(volume : Measure ℂ), w ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) 0)
    filter_upwards [this] with w hw using hw
  rw [integral_congr_ae (hne.mono hpt)]
  simp only [intervalIntegral.integral_of_le T.coe_nonneg]
  have hμ : (volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T)) =
      ((volume : Measure ℂ).prod (volume : Measure ℝ)).restrict
        ((univ : Set ℂ) ×ˢ Ioc (0 : ℝ) T) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (uncurry fun w u => hadF W f (w, u))
      ((volume : Measure ℂ).prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    rw [hμ]
    have hcpt : IsCompact (tsupport f ×ˢ Icc (0 : ℝ) T) := hfc.isCompact.prod isCompact_Icc
    have h1 : IntegrableOn (hadF W f) (tsupport f ×ˢ Icc (0 : ℝ) T)
        ((volume : Measure ℂ).prod (volume : Measure ℝ)) :=
      ((continuousOn_hadF hW hU hg hf hfs).mono
        (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact hcpt
    refine h1.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) ?_
    rintro ⟨w, u⟩ ⟨⟨-, hu⟩, hn⟩
    have hw : w ∉ tsupport f := fun h => hn ⟨h, Ioc_subset_Icc_self hu⟩
    simp only [hadF, image_eq_zero_of_notMem_tsupport hw, zero_mul]
  exact integral_integral_swap hint

end IGBlueprint.Lib.N21_3
