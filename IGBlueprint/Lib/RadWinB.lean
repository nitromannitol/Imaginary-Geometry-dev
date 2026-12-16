import IGBlueprint.Lib.RadWin
import InteractingSLE.Foundations.Loewner.TraceClose

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.SW

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

/-! # Radial generation on a Schramm–Wilson window: boundary values and tip

On a window whose chordal driver starts at `0` and has a continuous Loewner trace `η` up to the
chordal horizon `u T` (`IsLoewnerTraceLT`, continuous on the closed interval), the inverse radial
map at every `t ≤ T` is `M₀ ∘ F_{u t} ∘ G_t` on the disk (`radialInv_eq`), with `F` the chordal
inverse map, `G_t` the chart at time `t` and `M₀` the inverse chart at time `0`. Hence it extends
continuously to the closed disk (`continuousOn_radialInv_closure`: at the pole through `∞`), and
the radial tip is `M₀ (η (u t))` (`radialTip_eq`). -/

theorem mem_closure_D_of_norm {v : ℂ} (hv : ‖v‖ = 1) : v ∈ closure D := by
  rw [D, closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, hv]

theorem not_mem_D_of_norm {v : ℂ} (hv : ‖v‖ = 1) : v ∉ D := by
  rw [D, Metric.mem_ball, dist_zero_right, hv]; exact lt_irrefl 1

theorem mob_sub_real (A C d : ℝ) (p w : ℂ) : mob A C p w - d = mob A (C - d) p w := by
  unfold mob; push_cast; ring

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
  (hc0 : chordDriver A C θ W u T 0 = 0)
include hw hc0

theorem A0_pos : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hw.nonneg⟩

theorem contW {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
  hw.cont.mono (Icc_subset_Icc_right ht)

theorem radialDomain_subset {t : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W t) : z ∈ D := by
  obtain ⟨y, hy0, hyD, -⟩ := hz
  rw [← hy0]; exact hyD ⟨le_rfl, t.coe_nonneg⟩

/-- The inverse radial map is the chart of the chordal inverse map. -/
theorem radialInv_eq {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {w : ℂ} (hwD : w ∈ D) :
    radialInv W t w = mobInv (A 0) (C 0) (cis (θ 0))
      (fwdMapInv (chordDriver A C θ W u T) (u t)
        (mob (A t) (C t - wch A C θ W t) (cis (θ t)) w)) := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  obtain ⟨hz, hzw⟩ := radialInv_spec (hw.contW hc0 ht) hwD
  set z := radialInv W t w
  have hzD : z ∈ D := hw.radialDomain_subset hc0 hz
  have hmap := hw.fwdMap_chart ht hz
  rw [hzw, mob_sub_real] at hmap
  have hnot := (hw.mem_radialDomain_iff ht hzD).1 hz
  have hmem : mob (A 0) (C 0) (cis (θ 0)) z ∈ H \ fwdHull (chordDriver A C θ W u T) (u t) :=
    ⟨hw.im_mob0_pos hzD, hnot⟩
  rw [← hmap, QuantumZipper.RS.fwdMapInv_fwdMap hw.continuous_chordDriver hc0
    (hw.u_mem htm).1 hmem]
  exact (mobInv_mob (hw.A0_pos hc0).ne' (cis_ne_zero _) (hw.mem_D_ne hzD _)).symm

/-- Boundary limits of the chordal inverse maps up to the chordal horizon. -/
theorem hasBdryLimits_chord {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {s : ℝ} (hs : s ∈ Icc 0 (u T)) :
    InteractingSLE.HasBdryLimits (fwdMapInv (chordDriver A C θ W u T) s) := by
  have hc := hw.continuous_chordDriver
  rcases hs.1.eq_or_lt with h0 | hpos
  · subst h0
    intro x hx
    refine ⟨x, ?_⟩
    have h1 : Tendsto (fun w : ℂ => w) (𝓝[H] x) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw'
    exact (InteractingSLE.fwdMapInv_zero_time hc hc0 hw').symm
  · rcases hs.2.lt_or_eq with hlt | heq
    · exact hη.hasBdryLimits hc hc0 hs.1 hlt
    · rw [heq]
      exact InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hc hc0
        (heq ▸ hpos) hηc

theorem tendsto_mobInv0 {y : ℂ} (hy : y ∈ Hbar) :
    Tendsto (mobInv (A 0) (C 0) (cis (θ 0))) (𝓝[Hbar] y)
      (𝓝 (mobInv (A 0) (C 0) (cis (θ 0)) y)) :=
  continuousOn_mobInv (hw.A0_pos hc0) _ y hy

/-- Boundary limits of the inverse radial map at every point of the closed disk. -/
theorem exists_tendsto_radialInv {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {v : ℂ}
    (hv : v ∈ closure D) : ∃ y, Tendsto (radialInv W t) (𝓝[D] v) (𝓝 y) := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  have hc := hw.continuous_chordDriver
  set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t)) with hG
  set F := fwdMapInv (chordDriver A C θ W u T) (u t) with hF
  set M := mobInv (A 0) (C 0) (cis (θ 0)) with hM
  have heq : radialInv W t =ᶠ[𝓝[D] v] fun w => M (F (G w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hwD
    exact hw.radialInv_eq hc0 ht hwD
  have hGH : ∀ w ∈ D, G w ∈ H := fun w hwD =>
    im_mob_pos (hw.A_pos t htm) (norm_cis _) (by simpa [D, Metric.mem_ball, dist_zero_right]
      using hwD)
  have hGt : Tendsto G (𝓝[D] v) (𝓟 H) := tendsto_principal.2
    (Filter.eventually_of_mem self_mem_nhdsWithin hGH)
  have hFH : ∀ ζ ∈ H, F ζ ∈ H := fun ζ hζ =>
    QuantumZipper.RS.fwdMapInv_mem_H hc hc0 (hw.u_mem htm).1 hζ
  by_cases hvp : v = cis (θ t)
  · -- the pole: through infinity
    refine ⟨cis (θ 0), ?_⟩
    have hD : 𝓝[D] v ≤ 𝓝[≠] v := nhdsWithin_mono _ fun w hwD hwv => by
      rw [mem_singleton_iff] at hwv
      rw [hwv, hvp] at hwD
      exact not_mem_D_of_norm (norm_cis _) hwD
    have h1 : Tendsto G (𝓝[D] v) (Bornology.cobounded ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨?_, hGt⟩
      rw [hvp] at hD ⊢
      exact (tendsto_mob_pole (hw.A_pos t htm).ne' (norm_cis _)).mono_left hD
    have h2 := (InteractingSLE.tendsto_fwdMapInv_cobounded hc hc0 (hw.u_mem htm).1).comp h1
    have h3 := (tendsto_mobInv_cobounded (hw.A0_pos hc0) (cis (θ 0)) (C := C 0)).comp h2
    exact h3.congr' heq.symm
  · -- other points of the closed disk
    have hpv : cis (θ t) - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvp)
    have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
    have hGv : G v ∈ Hbar := by
      have : G v ∈ closure (G '' D) := hGc.continuousWithinAt.mem_closure_image hv
      have hsub : closure (G '' D) ⊆ Hbar := by
        rw [← InteractingSLE.closure_H]
        exact closure_mono (image_subset_iff.2 hGH)
      exact hsub this
    have h1 : Tendsto G (𝓝[D] v) (𝓝[H] (G v)) :=
      tendsto_nhdsWithin_iff.2 ⟨hGc.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin hGH⟩
    obtain ⟨y1, hy1⟩ := hw.hasBdryLimits_chord hc0 hη hηc (hw.u_mem htm) (G v) hGv
    have hy1H : y1 ∈ Hbar := by
      have hne : (𝓝[QuantumZipper.H] (G v)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, InteractingSLE.closure_H]; exact hGv
      have hev : ∀ᶠ ζ in 𝓝[QuantumZipper.H] (G v), F ζ ∈ QuantumZipper.H :=
        Filter.eventually_of_mem self_mem_nhdsWithin hFH
      have := mem_closure_of_tendsto hy1 hev
      rw [InteractingSLE.closure_H] at this
      exact this
    have hF' : Tendsto F (𝓝[H] (G v)) (𝓝[Hbar] y1) :=
      tendsto_nhdsWithin_iff.2 ⟨hy1, Filter.eventually_of_mem self_mem_nhdsWithin
        fun ζ hζ => QuantumZipper.H_subset_Hbar (hFH ζ hζ)⟩
    refine ⟨M y1, ?_⟩
    exact ((hw.tendsto_mobInv0 hc0 hy1H).comp (hF'.comp h1)).congr' heq.symm

/-- **Continuity of the inverse radial map up to the circle.** -/
theorem continuousOn_radialInv_closure {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    ContinuousOn (radialInv W t) (closure D) := by
  have hlim := fun v (hv : v ∈ closure D) => hw.exists_tendsto_radialInv hc0 hη hηc ht hv
  have hcont : ContinuousOn (radialInv W t) D :=
    (radialInv_differentiableOn (hw.contW hc0 ht)).continuousOn
  refine (continuousOn_extendFrom subset_rfl hlim).congr fun x hx => ?_
  obtain ⟨y, hy⟩ := hlim x hx
  rw [extendFrom_eq hx hy]
  by_cases hxD : x ∈ D
  · have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact tendsto_nhds_unique (hcont x hxD) hy
  · have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    show radialInv W t x = y
    unfold radialInv
    simp only [if_neg hxD]
    refine (Tendsto.limUnder_eq (hy.congr' ?_)).symm.symm
    filter_upwards [self_mem_nhdsWithin] with w hwD
    simp only [radialInv, if_pos hwD]

end IsWindow

end IGBlueprint.Lib.SW
