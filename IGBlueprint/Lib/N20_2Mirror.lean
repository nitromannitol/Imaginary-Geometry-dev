import IGBlueprint.Lib.N20_2Flow

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal ComplexConjugate

/-! # Node 20.2: landing when the gap first reaches `2π` (IG.tex 8693-8697, mirrored)

Complex conjugation turns the radial chain of `W` into that of `−W`, and the gap `G` of
`(μ, B)` into the gap `2π − G` of `(−μ, −B)`. So the landing at `2π` is the landing at `0` of
the mirrored process, conjugated back.

* `diskSol_conj`, `radialInv_neg`, `radialTip_neg`: `radialTip (−W) t = conj (radialTip W t)`
  when both chains are generated up to `t`.
* `goodGap_reflect`: `2π − G` is a gap path for `(−μ, 2π − x, −b)`.
* `tip_mirror`: path by path, the tip at the first time the gap reaches `2π` is `cis (w + π)`.
* `ae_mirror_landing`: almost surely under `OneRadial q ρ μ w π` for `ρ ≤ crit q` (the
  hypothesis `hLeft` of `ae_landing_of_flow`), and `ae_tip_force`: the landing (L). -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-! ### Conjugation of the radial chain -/

theorem radQ_conj (z : ℂ) : radQ (conj z) = conj (radQ z) := by
  unfold radQ
  rw [map_div₀, map_add, map_sub, map_one]

theorem cis_neg_eq_conj (x : ℝ) : cis (-x) = conj (cis x) := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem norm_conj' (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z

theorem diskSol_conj {W : Angle} {T : ℝ≥0} {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) :
    DiskSol (fun t => -W t) T (conj z) (fun u => conj (y u)) := by
  obtain ⟨h0, hm, hd⟩ := h
  refine ⟨by simp only [h0], fun u hu => ?_, fun u hu => ?_⟩
  · have := hm hu
    simp only [D, Metric.mem_ball, dist_zero_right] at this ⊢
    rwa [norm_conj']
  · have := (hd u hu).star
    simp only [Complex.star_def] at this
    refine this.congr_deriv ?_
    simp only [neg_neg]
    rw [map_mul, ← radQ_conj, map_mul, ← cis_neg_eq_conj, neg_neg]

theorem conj_mem_closure_D {v : ℂ} (hv : v ∈ closure D) : conj v ∈ closure D := by
  rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero] at hv ⊢
  rw [mem_closedBall_zero_iff] at hv ⊢
  rwa [norm_conj']

/-- **The inverse map of `−W` is the conjugate of that of `W`.** -/
theorem radialInv_neg {W : Angle} {t : ℝ≥0} (hg1 : diskGenerated W t)
    (hg2 : diskGenerated (fun s => -W s) t) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (fun s => -W s) t v = conj (radialInv W t (conj v)) := by
  have hD : EqOn (radialInv (fun s => -W s) t) (fun v => conj (radialInv W t (conj v))) D := by
    intro v hv
    have hu : conj v ∈ D := by
      simp only [D, Metric.mem_ball, dist_zero_right] at hv ⊢
      rwa [norm_conj']
    have ha := hg1.2.2.1.mapsTo hu
    obtain ⟨y, hy⟩ := ha
    have hgy : radialMap W t (radialInv W t (conj v)) = y t := radialMap_eq hy
    have hinv : radialMap W t (radialInv W t (conj v)) = conj v := hg1.2.2.2.1.1 hu
    have hy2 := diskSol_conj hy
    have hmem : conj (radialInv W t (conj v)) ∈ radialDomain (fun s => -W s) t := ⟨_, hy2⟩
    have hg2y : radialMap (fun s => -W s) t (conj (radialInv W t (conj v))) = v := by
      rw [radialMap_eq hy2, ← hgy, hinv, Complex.conj_conj]
    have := hg2.2.2.2.1.2 hmem
    rw [hg2y] at this
    exact this
  have hc : ContinuousOn (fun v => conj (radialInv W t (conj v))) (closure D) :=
    Complex.continuous_conj.comp_continuousOn (hg1.1.comp Complex.continuous_conj.continuousOn
      fun v hv => conj_mem_closure_D hv)
  exact hD.of_subset_closure hg2.1 hc subset_closure le_rfl hv

/-- **The tip of `−W` is the conjugate tip.** -/
theorem radialTip_neg {W : Angle} {t : ℝ≥0} (hg1 : diskGenerated W t)
    (hg2 : diskGenerated (fun s => -W s) t) :
    radialTip (fun s => -W s) t = conj (radialTip W t) := by
  have hcl : cis (-W t) ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_cis _).le
  unfold radialTip
  rw [radialInv_neg hg1 hg2 hcl, cis_neg_eq_conj, Complex.conj_conj]

/-! ### The mirrored gap -/

theorem cot_pi_sub (a : ℝ) : Real.cot (π - a) = -Real.cot a := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    neg_div]

theorem cotInt_reflect (G : Angle) (t : ℝ≥0) : cotInt (fun s => 2 * π - G s) t = -cotInt G t := by
  unfold cotInt
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only
  rw [show (2 * π - G u.toNNReal) / 2 = π - G u.toNNReal / 2 by ring, cot_pi_sub]

open IGBlueprint.Lib.OneRad in
theorem goodGap_reflect {q ρ μ x : ℝ} {b G : Angle} (h : GoodGap q ρ μ x b G) :
    GoodGap q ρ (-μ) (2 * π - x) (fun t => -b t) (fun t => 2 * π - G t) := by
  obtain ⟨hc, hr, hn, he⟩ := h
  refine ⟨continuous_const.sub hc, fun t => ⟨by linarith [(hr t).2], by linarith [(hr t).1]⟩,
    fun t => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hn t
    refine ⟨?_, h3, ?_⟩
    · filter_upwards [h1] with u hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · simpa only [sub_sub_cancel] using h2
  · beta_reduce
    rw [cotInt_reflect, he t]
    ring

open IGBlueprint.Lib.OneRad in
theorem build_W_reflect (w : ℝ) (G : Angle) (t : ℝ≥0) :
    (build (-w) π (fun s => 2 * π - G s)).W t = -(build w π G).W t := by
  show -w + π + cotInt (fun s => 2 * π - G s) t - (2 * π - G t) =
    -(w + π + cotInt G t - G t)
  rw [cotInt_reflect]
  ring

/-! ### The mirrored landing, path by path -/

open IGBlueprint.Lib.OneRad in
/-- **Landing at the first time the gap reaches `2π`** (path by path). -/
theorem tip_mirror {w : ℝ} {G : Angle} (hGc : Continuous G) (hGr : ∀ t, G t ∈ Icc 0 (2 * π))
    (hG0 : G 0 = π) (hW : Continuous (build w π G).W)
    (hgen1 : ∀ t, diskGenerated (build w π G).W t)
    (hgen2 : ∀ t, diskGenerated (build (-w) π (fun s => 2 * π - G s)).W t)
    (hL : ∀ s T z : ℚ, 0 ≤ s → 0 ≤ T →
      LandTraced (build (-w) π (fun s => 2 * π - G s)).W
        (fun u => 2 * π - G ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z)
    {τ : ℝ≥0} (hτ : G τ = 2 * π) (hb : ∀ t < τ, G t ∈ Ioo 0 (2 * π)) :
    radialTip (build w π G).W τ = cis (w + π) := by
  have hpi := Real.pi_pos
  have hWe : (build (-w) π (fun s => 2 * π - G s)).W = fun s => -(build w π G).W s :=
    funext fun s => build_W_reflect w G s
  have hW2 : Continuous (build (-w) π (fun s => 2 * π - G s)).W := by rw [hWe]; exact hW.neg
  have hτ0 : 0 < τ := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, hG0] at hτ
    linarith
  have hfirst : ∀ t < τ, (fun s => 2 * π - G s) t ≠ 0 := fun t ht h => by
    have := (hb t ht).2
    have h' : 2 * π - G t = 0 := h
    linarith
  have hz : (fun s => 2 * π - G s) τ = 0 := by
    show 2 * π - G τ = 0
    rw [hτ, sub_self]
  have hGc2 : Continuous fun s => 2 * π - G s := continuous_const.sub hGc
  obtain ⟨s, hs0, hsτ, htip⟩ := tip_eq_inv_force (G := fun s => 2 * π - G s) hW2 hgen2 hGc2
    (fun t => by
      show 2 * π - G t ∈ Icc 0 (2 * π)
      exact ⟨by linarith [(hGr t).2], by linarith [(hGr t).1]⟩) hL hτ0 hz hfirst
  have hflow := radialInv_force_build (w := -w) (G := fun s => 2 * π - G s) hGc2
    (s : ℝ).toNNReal
    (hgen2 _).1 (fun t ht => by
      have hlt : t < τ := lt_of_le_of_lt ht (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by exact_mod_cast hs0)]; exact hsτ)
      have := hb t hlt
      show 2 * π - G t ∈ Ioo 0 (2 * π)
      exact ⟨by linarith [this.2], by linarith [this.1]⟩)
  rw [← htip] at hflow
  have hneg := radialTip_neg (hgen1 τ) (by rw [← hWe]; exact hgen2 τ)
  rw [← hWe, hflow] at hneg
  have e : cis (w + π) = conj (cis (-w + π)) := by
    rw [← cis_neg_eq_conj, show -(-w + π) = w + π - 2 * π * ((1 : ℤ) : ℝ) by push_cast; ring,
      cis_sub_int_mul]
  rw [e, hneg, Complex.conj_conj]

/-! ### Almost surely -/

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- **The mirrored landing** (`hLeft` of `ae_landing_of_flow`). -/
theorem ae_mirror_landing {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hland : RightLanding q ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∀ τ : ℝ≥0, r.oneGap τ = 2 * π →
      (∀ t < τ, r.oneGap t ∈ Ioo 0 (2 * π)) → r.tip τ = cis (w + π) := by
  have hx : π ∈ Icc 0 (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ≥0 → QuantumZipper.RS.CPath → ℝ,
      B' = fun t f => -RadTransfer.canonBM0 t f := ⟨_, rfl⟩
  have hB' : IsBrownianReal B' P := by rw [hB'def]; exact hB.neg
  have hBm' : ∀ r, Measurable (B' r) := fun r => by rw [hB'def]; exact (hBm r).neg
  have hBc' : ∀ f, Continuous (B' · f) := fun f => by rw [hB'def]; exact (hBc f).neg
  have hB0' : ∀ f, B' 0 f = 0 := fun f => by
    rw [hB'def]; simp only [RadTransfer.canonBM0_zero, neg_zero]
  -- validity of both processes
  have hv1 : ∀ᵐ f ∂P, (radProc q ρ μ w π RadTransfer.canonBM0 f).life = ⊤ ∧
      (radProc q ρ μ w π RadTransfer.canonBM0 f).valid := by
    have := ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx
    rw [OneUnique.radial_eq_map hρ hx hB hBm hBc RadTransfer.canonBM0_zero] at this
    exact ae_of_ae_map (measurable_radProc hBm hBc hρ).aemeasurable this
  have hv2 : ∀ᵐ f ∂P, (radProc q ρ (-μ) (-w) π B' f).life = ⊤ ∧
      (radProc q ρ (-μ) (-w) π B' f).valid := by
    have := ChartInst.ae_valid_radial (μ := -μ) (w := -w) hq hρ hx
    rw [OneUnique.radial_eq_map hρ hx hB' hBm' hBc' hB0'] at this
    exact ae_of_ae_map (measurable_radProc hBm' hBc' hρ).aemeasurable this
  have hG1 : ∀ᵐ f ∂P, f ∈ Gd q ρ μ π RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact measure_compl_Gd hB hBm hBc hρ hx
  have hG2 : ∀ᵐ f ∂P, f ∈ Gd q ρ (-μ) π B' P := by
    rw [ae_iff]; exact measure_compl_Gd hB' hBm' hBc' hρ hx
  have hL : ∀ s T z : ℚ, ∀ᵐ f ∂P, 0 ≤ s → 0 ≤ T →
      LandTraced (radProc q ρ (-μ) (-w) π B' f).W
        (fun u => (radProc q ρ (-μ) (-w) π B' f).oneGap
          ((s : ℝ).toNNReal + u.toNNReal)) (s : ℝ).toNNReal T z := fun s T z => by
    by_cases hT : (0 : ℝ) ≤ T
    · filter_upwards [ae_landTraced (μ := -μ) (w := -w) hq hρ hland hx hB' hBm' hBc'
        (s : ℝ).toNNReal hT z] with f hf _ _ using hf
    · exact Eventually.of_forall fun f _ h => absurd (by exact_mod_cast h) hT
  filter_upwards [hv1, hv2, hG1, hG2, ae_all_iff.2 fun s => ae_all_iff.2 fun T =>
    ae_all_iff.2 fun z => hL s T z] with f h1 h2 hf1 hf2 hl
  -- identify the mirrored gap
  have g1 := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf1
  have g2 := goodGap_of_mem (P := P) (μ := -μ) hBc' hρ hf2
  have g1' := goodGap_reflect g1
  rw [show 2 * π - π = π by ring] at g1'
  have e1 := gapEq_of_goodGap g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have e2 := gapEq_of_goodGap g2 (hB0' f)
  subst hB'def
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have z1 := goodGap_zero g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have z2 := goodGap_zero g2 (hB0' f)
  have hGeq : gapPath q ρ (-μ) π (fun t f => -RadTransfer.canonBM0 t f) f =
      fun t => 2 * π - gapPath q ρ μ π RadTransfer.canonBM0 f t := by
    funext t
    have := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at this
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  rw [radProc_of_mem hf2, hGeq] at h2 hl
  rw [radProc_of_mem hf1] at h1 ⊢
  intro τ hτ hb
  simp only [LbFin.oneGap_build] at hτ hb hl
  have hW := (continuous_radProc (q := q) (μ := μ) (w := w) (x := π) hBc hρ f).1
  rw [radProc_of_mem hf1] at hW
  exact tip_mirror g1.1 g1.2.1 (goodGap_zero g1 (RadTransfer.canonBM0_zero f)) hW
    (fun t => h1.2.2 t (by rw [h1.1]; exact ENNReal.coe_lt_top))
    (fun t => h2.2.2 t (by rw [h2.1]; exact ENNReal.coe_lt_top)) hl hτ hb

/-- **The landing (L) of node 20.2** for `ρ ≤ crit q`. -/
theorem ae_tip_force {q ρ μ w : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hρc : ρ ≤ crit q)
    (hland : RightLanding q ρ) :
    ∀ᵐ r ∂OneRadial q ρ μ w π, ∃ t, r.tip t = cis (w + π) :=
  ae_landing_of_flow hq hρ hρc hland (ae_force_flow hq hρ) (ae_mirror_landing hq hρ hland)

end IGBlueprint.Lib.N20_2
