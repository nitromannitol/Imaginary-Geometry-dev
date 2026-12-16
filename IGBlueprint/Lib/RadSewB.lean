import IGBlueprint.Lib.RadSew

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib

/-! # Sewing radial Loewner chains: inverse maps, tips and domains

For a continuous driver `W` and `W' = shiftW W s`:
* `radialInv_add`: `F_{s+r} = F_s ∘ F'_r` on the disk;
* `radialInv_add_closure`: the same on the closed disk when both inverse maps are continuous
  there;
* `radialTip_add`: the tip at `s + r` is `F_s` of the tip of `W'` at `r`;
* `not_mem_image_of_frontier`: boundary values of an injective open map continuous on the closed
  disk avoid the image of the disk. -/

theorem contW {W : Angle} (hW : Continuous W) (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) :=
  (hW.comp continuous_real_toNNReal).continuousOn

theorem continuous_shiftW {W : Angle} (hW : Continuous W) (s : ℝ≥0) : Continuous (shiftW W s) :=
  hW.comp (continuous_const.add continuous_id)

theorem mem_closure_D_cis (a : ℝ) : cis a ∈ closure D := by
  rw [D, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, norm_cis]

variable {W : Angle} (hW : Continuous W)
include hW

theorem radialInv_mem_D {T : ℝ≥0} {w : ℂ} (hw : w ∈ D) : radialInv W T w ∈ D := by
  obtain ⟨y, hy0, hyD, -⟩ := (radialInv_spec (contW hW T) hw).1
  rw [← hy0]; exact hyD ⟨le_rfl, T.coe_nonneg⟩

theorem radialInv_add {s r : ℝ≥0} {w : ℂ} (hw : w ∈ D) :
    radialInv W (s + r) w = radialInv W s (radialInv (shiftW W s) r w) := by
  have hW' := continuous_shiftW hW s
  obtain ⟨h1, h1e⟩ := radialInv_spec (contW hW' r) hw
  set x := radialInv (shiftW W s) r w
  have hxD : x ∈ D := radialInv_mem_D hW' hw
  obtain ⟨h2, h2e⟩ := radialInv_spec (contW hW s) hxD
  set z := radialInv W s x
  have hz : z ∈ radialDomain W (s + r) := mem_radialDomain_add_iff.2 ⟨h2, by rw [h2e]; exact h1⟩
  have hmap : radialMap W (s + r) z = w := by rw [radialMap_add hz, h2e, h1e]
  rw [← hmap, radialInv_radialMap hz]

/-- Values on the closed disk of an inverse map continuous there lie in the closed disk. -/
theorem radialInv_mem_closure {T : ℝ≥0} (hc : ContinuousOn (radialInv W T) (closure D))
    {v : ℂ} (hv : v ∈ closure D) : radialInv W T v ∈ closure D := by
  have h1 : radialInv W T v ∈ closure (radialInv W T '' D) :=
    (hc v hv).mono subset_closure |>.mem_closure_image hv
  have hsub : radialInv W T '' D ⊆ D := by
    rintro _ ⟨w, hw, rfl⟩; exact radialInv_mem_D hW hw
  exact closure_mono hsub h1

theorem radialInv_eq_limit {T : ℝ≥0} {v : ℂ} (hv : v ∈ closure D) (hvD : v ∉ D) {y : ℂ}
    (hy : Tendsto (radialInv W T) (𝓝[D] v) (𝓝 y)) : radialInv W T v = y := by
  have hne : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  unfold radialInv
  simp only [if_neg hvD]
  refine Tendsto.limUnder_eq (hy.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hwD
  simp only [radialInv, if_pos hwD]

/-- Composition on the closed disk. -/
theorem radialInv_add_closure {s r : ℝ≥0} (hcs : ContinuousOn (radialInv W s) (closure D))
    (hcr : ContinuousOn (radialInv (shiftW W s) r) (closure D)) {v : ℂ} (hv : v ∈ closure D) :
    radialInv W (s + r) v = radialInv W s (radialInv (shiftW W s) r v) := by
  by_cases hvD : v ∈ D
  · exact radialInv_add hW hvD
  have hW' := continuous_shiftW hW s
  have hx := radialInv_mem_closure hW' hcr hv
  have h1 : Tendsto (radialInv (shiftW W s) r) (𝓝[D] v)
      (𝓝[closure D] (radialInv (shiftW W s) r v)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hcr v hv).mono subset_closure |>.tendsto,
      Filter.eventually_of_mem self_mem_nhdsWithin fun w hw =>
        subset_closure (radialInv_mem_D hW' hw)⟩
  have h2 := (hcs _ hx).tendsto.comp h1
  refine radialInv_eq_limit hW hv hvD (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hwD
  exact (radialInv_add hW hwD).symm

theorem continuousOn_radialInv_add {s r : ℝ≥0} (hcs : ContinuousOn (radialInv W s) (closure D))
    (hcr : ContinuousOn (radialInv (shiftW W s) r) (closure D)) :
    ContinuousOn (radialInv W (s + r)) (closure D) := by
  have hW' := continuous_shiftW hW s
  refine (hcs.comp hcr fun v hv => radialInv_mem_closure hW' hcr hv).congr fun v hv => ?_
  exact radialInv_add_closure hW hcs hcr hv

theorem radialTip_add {s r : ℝ≥0} (hcs : ContinuousOn (radialInv W s) (closure D))
    (hcr : ContinuousOn (radialInv (shiftW W s) r) (closure D)) :
    radialTip W (s + r) = radialInv W s (radialTip (shiftW W s) r) := by
  unfold radialTip
  rw [radialInv_add_closure hW hcs hcr (mem_closure_D_cis _)]
  rfl

end IGBlueprint.Lib.RadSew

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib

/-- Boundary values of an injective open map, continuous on the closed disk, avoid the image of
the open disk. -/
theorem not_mem_image_of_frontier {F : ℂ → ℂ} (hc : ContinuousOn F (closure D))
    (hinj : InjOn F D) (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (F '' s)) {v : ℂ}
    (hv : v ∈ closure D) (hvD : v ∉ D) : F v ∉ F '' D := by
  rintro ⟨w', hw', heq⟩
  have hw'n : ‖w'‖ < 1 := by simpa [D, mem_ball, dist_zero_right] using hw'
  have hvn : 1 ≤ ‖v‖ := by
    by_contra h; exact hvD (by simpa [D, mem_ball, dist_zero_right] using not_le.1 h)
  set ε := (1 - ‖w'‖) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hB : ball w' ε ⊆ D := by
    intro x hx
    rw [D, mem_ball, dist_zero_right]
    have := norm_le_norm_add_norm_sub' x w'
    rw [mem_ball, dist_eq_norm] at hx
    have : ‖x‖ ≤ ‖w'‖ + ‖x - w'‖ := by
      have := norm_add_le w' (x - w'); simpa using this
    linarith
  have hO : IsOpen (F '' ball w' ε) := hopen _ hB isOpen_ball
  have hFv : F v ∈ F '' ball w' ε := ⟨w', mem_ball_self hεpos, heq⟩
  have hev : ∀ᶠ w in 𝓝[closure D] v, F w ∈ F '' ball w' ε :=
    (hc v hv).tendsto (hO.mem_nhds hFv)
  have hev2 : ∀ᶠ w in 𝓝[D] v, F w ∈ F '' ball w' ε ∧ w ∈ ball v ε ∧ w ∈ D :=
    (hev.filter_mono (nhdsWithin_mono v subset_closure)).and
      ((Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds v hεpos))
        fun w hw => hw : ∀ᶠ w in 𝓝[D] v, w ∈ ball v ε).and
        (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => hw))
  have hne : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  obtain ⟨w, ⟨b, hb, hFb⟩, hwv, hwD⟩ := hev2.exists
  have hwb : w = b := hinj hwD (hB hb) hFb.symm
  subst hwb
  rw [mem_ball, dist_eq_norm] at hb hwv
  have h1 : ‖v - w'‖ ≤ ‖v - w‖ + ‖w - w'‖ := by
    have := norm_add_le (v - w) (w - w'); simpa using this
  have h2 : 1 - ‖w'‖ ≤ ‖v - w'‖ := by
    have := norm_sub_norm_le v w'; linarith
  rw [norm_sub_rev] at hwv
  linarith

end IGBlueprint.Lib.RadSew
