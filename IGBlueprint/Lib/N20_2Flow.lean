import IGBlueprint.Lib.ArcFlow
import IGBlueprint.Lib.N20_2Rad

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Node 20.2: the force point flows back to `cis (w + π)` (IG.tex 8690-8700)

* `radialInv_cis_of_flow`: if `Θ` solves the boundary equation `Θ' = cot((Θ − W)/2)` on
  `[0, T]` and stays off the driver, and the inverse map `radialInv W T` is continuous on the
  closed disc, then `radialInv W T (cis (Θ T)) = cis (Θ 0)`. This is `tracking` (the interior
  trajectories near `cis (Θ T)` follow the boundary one) together with
  `exp (logRatio) = radialInv / z`.
* `hasDerivWithinAt_cotInt`: `cotInt G` has derivative `cot (G/2)` while `G ∈ (0, 2π)`.
* `radialInv_force_build`: hence along a gap path that stays in `(0, 2π)` up to `s`, the
  inverse map at `s` takes the force point back to `cis (w + π)`.
* `ae_force_flow`: the same almost surely under `OneRadial q ρ μ w π` (the hypothesis `hD` of
  `ae_landing_of_flow`). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-- **The inverse radial map follows the boundary flow back.** -/
theorem radialInv_cis_of_flow {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    (hF : ContinuousOn (radialInv W T) (closure D)) {Θ : ℝ → ℝ}
    (hΘd : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt Θ (-Real.cot ((W u.toNNReal - Θ u) / 2)) (Icc 0 T) u)
    (hsin : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((Θ u - W u.toNNReal) / 2) ≠ 0) :
    radialInv W T (cis (Θ T)) = cis (Θ 0) := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hb : ∀ u ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun u => cis (Θ u))
      (radField W u (cis (Θ u))) (Icc 0 T) u :=
    fun u hu => cis_flow_hasDerivWithinAt (hΘd u hu) (hsin u hu)
  have hb1 : ∀ u ∈ Icc (0 : ℝ) T, cis (Θ u) * cis (-W u.toNNReal) ≠ 1 := by
    intro u hu h
    rw [cis_mul_cis, ← sub_eq_add_neg] at h
    exact one_sub_cis_ne (hsin u hu) (by rw [h, sub_self])
  have key := tracking hW hb hb1
  have hΘc : ContinuousOn Θ (Icc 0 (T : ℝ)) := fun u hu => (hΘd u hu).continuousWithinAt
  have hFTC : ∫ u in (0 : ℝ)..T, radQ (cis (Θ u) * cis (-W u.toNNReal)) =
      (Θ T : ℂ) * Complex.I - (Θ 0 : ℂ) * Complex.I := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      (f := fun u : ℝ => (Θ u : ℂ) * Complex.I) hT ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn hΘc).mul continuousOn_const
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hu
      have hd := (((hΘd u hu').hasDerivAt (Icc_mem_nhds hu.1 hu.2)).ofReal_comp).mul_const
        Complex.I
      rw [← radQ_flow (hsin u hu')] at hd
      exact hd.hasDerivWithinAt
    · exact (radQ_comp_continuousOn (fun u hu => (hb u hu).continuousWithinAt)
        (cis_continuousOn hW) hb1).intervalIntegrable_of_Icc hT
  rw [hFTC] at key
  obtain ⟨-, -, hexp⟩ := logRatio_radialInv hW
  have hz0 : cis (Θ T) ≠ 0 := Complex.exp_ne_zero _
  have hcl : cis (Θ T) ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_cis _).le
  haveI : (𝓝[D] cis (Θ T)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (fun z => radialInv W T z / z) (𝓝[D] cis (Θ T))
      (𝓝 (Complex.exp (-((Θ T : ℂ) * Complex.I - (Θ 0 : ℂ) * Complex.I)))) := by
    refine ((Complex.continuous_exp.tendsto _).comp key).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (compl_singleton_mem_nhds hz0)]
      with z hz hz'
    have hz0' : z ≠ 0 := hz'
    simp only [Function.comp, hexp z hz, if_neg hz0']
  have h2 : Tendsto (fun z => radialInv W T z / z) (𝓝[D] cis (Θ T))
      (𝓝 (radialInv W T (cis (Θ T)) / cis (Θ T))) :=
    ((hF _ hcl).mono subset_closure).tendsto.div
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hz0
  have h3 := tendsto_nhds_unique h2 h1
  rw [div_eq_iff hz0] at h3
  rw [h3]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  ring

theorem cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- **`cotInt` is differentiable while the gap stays in `(0, 2π)`.** -/
theorem hasDerivWithinAt_cotInt {G : Angle} (hG : Continuous G) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ u ∈ Icc (0 : ℝ) s, G u.toNNReal ∈ Ioo 0 (2 * π)) :
    ∀ u ∈ Icc (0 : ℝ) s, HasDerivWithinAt (fun u : ℝ => cotInt G u.toNNReal)
      (Real.cot (G u.toNNReal / 2)) (Icc 0 s) u := by
  set f : ℝ → ℝ := fun u => Real.cot (G u.toNNReal / 2) with hf
  have hGc : Continuous fun u : ℝ => G u.toNNReal := hG.comp continuous_real_toNNReal
  have hsin : ∀ u ∈ Icc (0 : ℝ) s, 0 < Real.sin (G u.toNNReal / 2) := fun u hu =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [(hs u hu).1]) (by linarith [(hs u hu).2])
  have hfc : ContinuousOn f (Icc 0 s) := by
    have : ContinuousOn (fun u : ℝ => Real.cos (G u.toNNReal / 2) / Real.sin (G u.toNNReal / 2))
        (Icc 0 s) :=
      ((Real.continuous_cos.comp (hGc.div_const 2)).continuousOn).div
        ((Real.continuous_sin.comp (hGc.div_const 2)).continuousOn) fun u hu => (hsin u hu).ne'
    exact this.congr fun u _ => by simp only [hf, Real.cot_eq_cos_div_sin]
  set c : ℝ → ℝ := fun u => max 0 (min u s) with hc
  have hcm : ∀ u, c u ∈ Icc 0 s := fun u => ⟨le_max_left _ _, max_le hs0 (min_le_right _ _)⟩
  have hcid : ∀ u ∈ Icc (0 : ℝ) s, c u = u := fun u hu => by
    simp only [hc, min_eq_left hu.2, max_eq_right hu.1]
  have hgc : Continuous (f ∘ c) :=
    hfc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcm
  intro u hu
  have hd := ((hgc.integral_hasStrictDerivAt 0 u).hasDerivAt).hasDerivWithinAt (s := Icc 0 s)
  have he : ∀ v ∈ Icc (0 : ℝ) s, cotInt G v.toNNReal = ∫ x in (0 : ℝ)..v, (f ∘ c) x :=
    fun v hv => by
      unfold cotInt
      rw [Real.coe_toNNReal _ hv.1]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hv.1] at hx
      simp only [Function.comp, hcid x ⟨hx.1, hx.2.trans hv.2⟩, hf]
  have hfu : (f ∘ c) u = f u := by simp only [Function.comp, hcid u hu]
  rw [hfu] at hd
  exact hd.congr (fun v hv => he v hv) (he u hu)

open IGBlueprint.Lib.OneRad in
/-- **The force point flows back** along a gap path staying in `(0, 2π)` up to `s`. -/
theorem radialInv_force_build {w : ℝ} {G : Angle} (hG : Continuous G) (s : ℝ≥0)
    (hgen : ContinuousOn (radialInv (build w π G).W s) (closure D))
    (hs : ∀ t ≤ s, G t ∈ Ioo 0 (2 * π)) :
    radialInv (build w π G).W s (cis ((build w π G).W s + G s)) = cis (w + π) := by
  have hs' : ∀ u ∈ Icc (0 : ℝ) s, G u.toNNReal ∈ Ioo 0 (2 * π) := fun u hu =>
    hs _ (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2)
  have hd := hasDerivWithinAt_cotInt hG s.2 hs'
  have hWe : ∀ u : ℝ, (build w π G).W u.toNNReal = w + π + cotInt G u.toNNReal - G u.toNNReal :=
    fun u => rfl
  have hGc : Continuous fun u : ℝ => G u.toNNReal := hG.comp continuous_real_toNNReal
  have hW : ContinuousOn (fun r : ℝ => (build w π G).W r.toNNReal) (Icc 0 (s : ℝ)) := by
    simp only [hWe]
    exact ((continuousOn_const.add fun u hu => (hd u hu).continuousWithinAt).sub
      hGc.continuousOn)
  set Θ : ℝ → ℝ := fun u => w + π + cotInt G u.toNNReal with hΘ
  have hΘd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivWithinAt Θ
      (-Real.cot (((build w π G).W u.toNNReal - Θ u) / 2)) (Icc 0 s) u := fun u hu => by
    have e : -Real.cot (((build w π G).W u.toNNReal - Θ u) / 2) =
        Real.cot (G u.toNNReal / 2) := by
      rw [hWe, show (w + π + cotInt G u.toNNReal - G u.toNNReal - Θ u) / 2 =
        -(G u.toNNReal / 2) by simp only [hΘ]; ring, cot_neg, neg_neg]
    rw [e]
    exact (hd u hu).const_add (w + π)
  have hsin : ∀ u ∈ Icc (0 : ℝ) s,
      Real.sin ((Θ u - (build w π G).W u.toNNReal) / 2) ≠ 0 := fun u hu => by
    rw [hWe, show (Θ u - (w + π + cotInt G u.toNNReal - G u.toNNReal)) / 2 =
      G u.toNNReal / 2 by simp only [hΘ]; ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hs' u hu).1])
      (by linarith [(hs' u hu).2])).ne'
  have key := radialInv_cis_of_flow hW hgen hΘd hsin
  have e1 : Θ s = (build w π G).W s + G s := by
    simp only [hΘ, Real.toNNReal_coe]
    show w + π + cotInt G s = w + π + cotInt G s - G s + G s
    ring
  have e2 : Θ 0 = w + π := by
    simp only [hΘ, Real.toNNReal_zero, cotInt, NNReal.coe_zero, intervalIntegral.integral_same,
      add_zero]
  rw [e1, e2] at key
  exact key

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- **The force-point flow (d) of node 20.2**: almost surely, while the gap stays in
`(0, 2π)` the inverse map takes the force point back to `cis (w + π)`. -/
theorem ae_force_flow {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ s : ℝ≥0, (∀ t ≤ s, r.oneGap t ∈ Ioo 0 (2 * π)) →
      radialInv r.W s (cis (r.W s + r.oneGap s)) = cis (w + π) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hv := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
  have hbuild : ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ G : Angle, Continuous G ∧ r = build w π G := by
    obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
    haveI := hP
    unfold OneRadial
    refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
    have hnull := measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
      RadTransfer.continuous_canonBM0 hρ hx
    have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
      rw [ae_iff]; exact hnull
    filter_upwards [hae] with f hf
    exact ⟨_, (goodGap_of_mem (P := P) (μ := μ) RadTransfer.continuous_canonBM0 hρ hf).1,
      radProc_of_mem hf⟩
  unfold OneRadial at hv hbuild ⊢
  filter_upwards [hv, hbuild] with r hr hb s hs
  obtain ⟨G, hGc, rfl⟩ := hb
  have hgen := (hr.2.2 s (by rw [hr.1]; exact ENNReal.coe_lt_top)).1
  simp only [LbFin.oneGap_build] at hs ⊢
  exact radialInv_force_build hGc s hgen hs

end IGBlueprint.Lib.N20_2
