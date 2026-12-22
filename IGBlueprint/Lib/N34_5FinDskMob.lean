import IGBlueprint.S34ProjectionData
import IGBlueprint.Lib.N1_1Aut
import IGBlueprint.Lib.N1_1LiftChart
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 34.5, `DiskStep`: the chart of the disk with two marked points

`mob`: the half plane chart of the disk which sends `a` to the origin. `strip_mob`: a chart of the disk with the marks `cis w`, `cis v`
is the Moebius map `cis v * mob a`, and `w - v` is twice the argument of `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_5FinDsk
open IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The chart of the disk which sends `a` to the origin. -/
def mob (a z : ℂ) : ℂ := (z - a) / (z - (starRingEnd ℂ) a)

/-- The inverse chart. -/
def bom (a w : ℂ) : ℂ := (a - w * (starRingEnd ℂ) a) / (1 - w)

variable {a z w : ℂ}

theorem den_im : (z - (starRingEnd ℂ) a).im = z.im + a.im := by simp

theorem den_ne (ha : a ∈ H) (hz : 0 ≤ z.im) : z - (starRingEnd ℂ) a ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  rw [den_im] at h1
  have h2 : 0 < a.im := ha
  simp at h1; linarith

theorem one_sub_mob (ha : a ∈ H) (hz : 0 ≤ z.im) : 1 - mob a z = (a - (starRingEnd ℂ) a) / (z - (starRingEnd ℂ) a) := by
  have h := den_ne ha hz
  unfold mob
  field_simp
  ring

theorem conj_ne (ha : a ∈ H) : a - (starRingEnd ℂ) a ≠ 0 := den_ne ha (le_of_lt ha)

theorem norm_mob (ha : a ∈ H) (hz : z ∈ H) : ‖mob a z‖ < 1 := by
  have h2 : 0 < a.im := ha
  have h3 : 0 < z.im := hz
  have h := den_ne ha h3.le
  unfold mob
  rw [norm_div, div_lt_one (norm_pos_iff.2 h), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem ne_one (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, norm_one] at hw; exact lt_irrefl _ hw

theorem im_bom (ha : a ∈ H) (hw : ‖w‖ < 1) : bom a w ∈ H := by
  have h2 : 0 < a.im := ha
  have h := ne_one hw
  have h1 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h
  have h3 : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  show 0 < (bom a w).im
  have e : (bom a w).im = a.im * (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    unfold bom
    rw [Complex.div_im]
    field_simp
    simp [Complex.normSq_apply]
    ring
  rw [e]
  exact div_pos (mul_pos h2 (by linarith)) h1

theorem mob_bom (ha : a ∈ H) (hw : ‖w‖ < 1) : mob a (bom a w) = w := by
  have h := ne_one hw
  have h1 := conj_ne ha
  have h2 : bom a w - (starRingEnd ℂ) a = (a - (starRingEnd ℂ) a) / (1 - w) := by unfold bom; field_simp; ring
  have h3 : bom a w - a = w * (a - (starRingEnd ℂ) a) / (1 - w) := by unfold bom; field_simp; ring
  unfold mob
  rw [h2, h3]
  field_simp

theorem bom_mob (ha : a ∈ H) (hz : z ∈ H) : bom a (mob a z) = z := by
  have h3 : 0 < z.im := hz
  have h := den_ne ha h3.le
  have h1 := conj_ne ha
  unfold bom
  rw [one_sub_mob ha h3.le]
  unfold mob
  field_simp
  ring

theorem hasDeriv_mob (ha : a ∈ H) (hz : 0 ≤ z.im) :
    HasDerivAt (mob a) ((a - (starRingEnd ℂ) a) / (z - (starRingEnd ℂ) a) ^ 2) z := by
  have h := den_ne ha hz
  have h1 := ((hasDerivAt_id z).sub_const a).div ((hasDerivAt_id z).sub_const ((starRingEnd ℂ) a)) h
  refine h1.congr_deriv ?_
  congr 1
  show _ = _
  simp only [id_eq]
  ring

theorem hasDeriv_bom (hw : ‖w‖ < 1) : HasDerivAt (bom a) ((a - (starRingEnd ℂ) a) / (1 - w) ^ 2) w := by
  have h := ne_one hw
  have h1 := (((hasDerivAt_id w).mul_const ((starRingEnd ℂ) a)).const_sub a).div ((hasDerivAt_id w).const_sub 1) h
  refine h1.congr_deriv ?_
  congr 1
  show _ = _
  simp only [id_eq]
  ring

theorem mem_D {w : ℂ} : w ∈ D ↔ ‖w‖ < 1 := mem_ball_zero_iff

theorem bij_bom (ha : a ∈ H) : IsConformalBijection (bom a) (Metric.ball 0 1) H :=
  ⟨fun w hw => (hasDeriv_bom (mem_ball_zero_iff.1 hw)).differentiableAt.differentiableWithinAt,
    fun w hw => im_bom ha (mem_ball_zero_iff.1 hw),
    fun w hw w' hw' h => by rw [← mob_bom ha (mem_ball_zero_iff.1 hw), h, mob_bom ha (mem_ball_zero_iff.1 hw')],
    fun z hz => ⟨mob a z, mem_ball_zero_iff.2 (norm_mob ha hz), bom_mob ha hz⟩⟩

theorem tendsto_mob : Tendsto (mob a) (cobounded ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ => z - (starRingEnd ℂ) a) (cobounded ℂ) (cobounded ℂ) := tendsto_sub_const_cobounded _
  have h2 := (tendsto_inv₀_cobounded.comp h1).const_mul (a - (starRingEnd ℂ) a)
  rw [mul_zero] at h2
  have h3 := h2.const_sub 1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually (eventually_ne_cobounded 0)] with z hz
  show 1 - (a - (starRingEnd ℂ) a) * (z - (starRingEnd ℂ) a)⁻¹ = (z - a) / (z - (starRingEnd ℂ) a)
  field_simp
  ring

/-- **The charts of the disk with two marked points.** -/
theorem strip_mob {T : SphereMap} {x y : ℝ} (hT : StripChart T disc (cpt x) (cpt y)) (ha : a ∈ H) (h0 : T (pt a) = pt 0) :
    (∀ z ∈ H, T (pt z) = pt (cis y * mob a z)) ∧ cis x = cis y * mob a 0 := by
  obtain ⟨⟨⟨⟨-, -, hb, -, hd⟩, hc⟩, hx, hy⟩, -⟩ := hT
  let F := localCoord T
  have hF : ∀ z ∈ H, ‖F z‖ < 1 ∧ T (pt z) = pt (F z) := fun z hz => by
    obtain ⟨w, hw, he⟩ := hb.mapsTo (mem_image_of_mem pt hz)
    have : F z = w := by show value (T (pt z)) = w; rw [← he]; rfl
    exact ⟨this ▸ mem_D.1 hw, by rw [this, he]⟩
  have hFb : IsConformalBijection F H (Metric.ball 0 1) := by
    refine ⟨fun z hz => ?_, fun z hz => mem_ball_zero_iff.2 (hF z hz).1, fun z hz z' hz' h => ?_, fun w hw => ?_⟩
    · refine (hd z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
      rw [(hF z hz).2]; exact OnePoint.coe_ne_infty _
    · refine OnePoint.coe_injective (hb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') ?_)
      exact (hF z hz).2.trans ((congrArg pt h).trans (hF z' hz').2.symm)
    · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hb.surjOn (mem_image_of_mem pt (show w ∈ D from hw))
      exact ⟨z, hz, by show value (T (pt z)) = w; rw [he]; rfl⟩
  have hF0 : F a = 0 := by show value (T (pt a)) = 0; rw [h0]; rfl
  have hinv := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hFb
  have hb0 : bom a 0 = a := by simp [bom]
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hli := hFb.2.injOn.leftInvOn_invFunOn
  have hmob : DifferentiableOn ℂ (mob a) H := fun z hz => (hasDeriv_mob ha (le_of_lt hz)).differentiableAt.differentiableWithinAt
  obtain ⟨l, hl⟩ := N1_1.rot_of_disc (Θ := F ∘ bom a) (Ψ := mob a ∘ Function.invFunOn F H)
    (hFb.1.comp (bij_bom ha).1 (bij_bom ha).2.mapsTo) (hFb.2.mapsTo.comp (bij_bom ha).2.mapsTo)
    (by show F (bom a 0) = 0; rw [hb0, hF0])
    (hmob.comp hinv.1 hinv.2.mapsTo) (fun w hw => mem_ball_zero_iff.2 (norm_mob ha (hinv.2.mapsTo hw)))
    (by
      show mob a (Function.invFunOn F H 0) = 0
      have : Function.invFunOn F H 0 = a := by rw [← hF0]; exact hli ha
      rw [this]; simp [mob])
    (fun w hw => by
      show mob a (Function.invFunOn F H (F (bom a w))) = w
      rw [hli ((bij_bom ha).2.mapsTo hw), mob_bom ha (mem_ball_zero_iff.1 hw)])
  have hFl : ∀ z ∈ H, F z = l * mob a z := fun z hz => by
    have := hl (mob a z) (mem_ball_zero_iff.2 (norm_mob ha hz))
    rwa [Function.comp_apply, bom_mob ha hz] at this
  -- the value at infinity
  have hpt : Tendsto (fun z => T (pt z)) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (cpt y)) := by
    rw [← hy]
    exact (hc pole N17_2Chart.pole_mem).tendsto.comp N1_1.tendsto_pt_cobounded
  have hne : (cobounded ℂ ⊓ 𝓟 H).NeBot := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (cobounded ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun t => ?_
        simp
      · filter_upwards [eventually_gt_atTop 0] with t ht
        show 0 < ((t : ℂ) * I).im
        simpa using ht
    exact h1.neBot
  have hlv : l = cis y := by
    have h1 : Tendsto (fun z => pt (l * mob a z)) (cobounded ℂ ⊓ 𝓟 H) (𝓝 (pt (l * 1))) :=
      (OnePoint.continuous_coe.tendsto _).comp (((tendsto_mob (a := a)).mono_left inf_le_left).const_mul l)
    have h2 := tendsto_nhds_unique (hpt.congr' (by
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
      rw [(hF z hz).2, hFl z hz])) h1
    rw [mul_one] at h2
    exact (OnePoint.coe_injective h2).symm
  refine ⟨fun z hz => by rw [(hF z hz).2, hFl z hz, hlv], ?_⟩
  -- the value at the origin
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t : ℂ) * I := by fun_prop
    have h := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hH : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) * I ∈ H := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    show 0 < ((t : ℂ) * I).im
    simpa using ht
  have h2 : Tendsto (fun t : ℝ => T (pt ((t : ℂ) * I))) (𝓝[>] 0) (𝓝 (cpt x)) := by
    rw [← hx]
    refine (hc (pt 0) N17_2Chart.pt_zero_mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp h1, ?_⟩)
    exact hH.mono fun t ht => subset_closure (mem_image_of_mem pt ht)
  have h3 : Tendsto (fun t : ℝ => pt (cis y * mob a ((t : ℂ) * I))) (𝓝[>] 0) (𝓝 (pt (cis y * mob a 0))) :=
    (OnePoint.continuous_coe.tendsto _).comp ((((hasDeriv_mob ha le_rfl).continuousAt.tendsto).comp h1).const_mul _)
  have h4 := tendsto_nhds_unique (h2.congr' (hH.mono fun t ht => by rw [(hF _ ht).2, hFl _ ht, hlv])) h3
  exact OnePoint.coe_injective h4

end IGBlueprint.Lib.N34_5FinDsk
