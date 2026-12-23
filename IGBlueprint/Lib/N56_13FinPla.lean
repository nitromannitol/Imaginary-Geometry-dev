import IGBlueprint.Lib.N56_13FinDefs
import IGBlueprint.Lib.N56_11FinWin
import IGBlueprint.Lib.N56_11FinPai
import IGBlueprint.Lib.N56_11FinChd
import IGBlueprint.Lib.N55_1FinChd

/-!
# Node 56.13: the disk path of a Brownian driver of variance eight

`pair`: the trace of a chord of variance eight visits no real point at three times (38.1). `window_circle`: so in one half-plane window
the disk path visits no point of the circle at three times. `plainStep`: `PlainStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_13Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SW (IsWindow chordDriver mobInv cis_ne_zero)
open IGBlueprint.Lib.N38_3Fin (Pair Live radStep exists_stage ae_path_of_chordal)

/-- The trace of the driver visits no real point at three times. -/
def Rl (w _u : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧
    ∀ s t u : ℝ≥0, s < t → t < u → η s = η t → η t = η u → (η s).im ≠ 0

theorem pair : Pair 8 0 Rl := by
  intro ν hν
  have h0 : (0 : ℝ) < 8 := by norm_num
  have hc := N55_1Fin.chord_high (K := 8) le_rfl
  have e : critical 8 = chordal 8 (.one .right 0 0) := by
    unfold critical
    rw [show crit 8 = 0 by unfold crit; norm_num]
    exact N14_2.one_pair h0 .right 0
  rw [e] at hc
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage h0 (show (-2 : ℝ) < 0 by norm_num) hν
  filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1) hc] with f h1 h2
  obtain ⟨hg, hW⟩ := h1
  have h5 := hg.1.1
  rw [hg.2.1, hW] at h5
  refine ⟨(Y f).η, h5, hW ▸ hg.2.2.1.1, fun s t u hst htu e1 e2 hi => ?_⟩
  have h6 : (Y f).η s = (((Y f).η s).re : ℂ) := Complex.ext rfl (by simpa using hi)
  exact N56_11Fin.not_three (h2.two ((Y f).η s).re) (N56_11Fin.many_three hg hst htu h6 (e1 ▸ h6) (e2 ▸ e1 ▸ h6))

/-- **One window.** -/
theorem window_circle {W : Angle} {T : ℝ} {θ A C c : ℝ → ℝ} {W₀ U₀ : ℝ≥0 → ℝ} (hT : 0 < T)
    (hw : IsWindow W T θ A C c) (hs : chordDriver A C θ W c T 0 = 0) (hD : Rl W₀ U₀)
    (hd : ∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ W c T v) {s t u : ℝ≥0} (hst : s < t) (htu : t < u) (hu : (u : ℝ) ≤ T)
    (e1 : radialTip W s = radialTip W t) (e2 : radialTip W t = radialTip W u) : radialTip W s ∉ circle := by
  obtain ⟨η, hη, hc, h3⟩ := hD
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT.le⟩
  have hm := hw.strictMonoOn_u
  have hcm : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T → 0 ≤ c t := fun {t} ht => by
    have h := hm.monotoneOn (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) ⟨t.2, ht⟩ t.2
    rwa [hw.u_zero] at h
  have hW0 : W₀ 0 = 0 := by rw [hd 0 (by rw [NNReal.coe_zero]; exact hcm (t := ⟨T, hT.le⟩) le_rfl), NNReal.coe_zero, hs, neg_zero]
  have him : ∀ u, 0 ≤ (η u).im := Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top hη hc.continuousOn hW0
  have htip : ∀ {t : ℝ≥0}, (t : ℝ) ≤ T →
      radialTip W t = mobInv (A 0) (C 0) (cis (θ 0)) (LP.reflectC (η (c t).toNNReal)) := fun {t} ht => by
    obtain ⟨h2, h3⟩ := RadialChordal.window_trace hw (Wc := -W₀)
      (fun v hv => by rw [Pi.neg_apply, hd v hv, neg_neg]) (LP.isGeneratingTrace_reflect hη)
    exact hw.radialTip_eq hs h2 h3 ht
  have him' : ∀ u, 0 ≤ (LP.reflectC (η u)).im := fun u => by simpa [LP.reflectC] using him u
  have hiff : ∀ {s t : ℝ≥0}, (s : ℝ) ≤ T → (t : ℝ) ≤ T → (radialTip W s = radialTip W t ↔ η (c s).toNNReal = η (c t).toNNReal) :=
    fun {s t} hs ht => by
      rw [htip hs, htip ht, (RadialChordal.injOn_mobInv hA (cis_ne_zero _)).eq_iff (him' _) (him' _), LP.reflectC_injective.eq_iff]
  have hlt : ∀ {s t : ℝ≥0}, (s : ℝ) ≤ T → (t : ℝ) ≤ T → s < t → (c s).toNNReal < (c t).toNNReal := fun {s t} hs ht h => by
    rw [Real.toNNReal_lt_toNNReal_iff_of_nonneg (hcm hs)]
    exact hm ⟨s.2, hs⟩ ⟨t.2, ht⟩ (NNReal.coe_lt_coe.2 h)
  have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 htu.le).trans hu
  have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.2 hst.le).trans htT
  have h4 := h3 _ _ _ (hlt hsT htT hst) (hlt htT hu htu) ((hiff hsT htT).1 e1) ((hiff htT hu).1 e2)
  intro hz
  have h5 := SW.norm_mobInv_lt (C := C 0) hA (norm_cis (θ 0)) (w := LP.reflectC (η (c s).toNNReal))
    (by simpa [LP.reflectC] using lt_of_le_of_ne (him _) (Ne.symm h4))
  rw [← htip hsT, mem_sphere_zero_iff_norm.1 hz] at h5
  exact lt_irrefl _ h5

/-- **`PlainStep` holds.** -/
theorem plainStep : PlainStep := by
  intro w
  filter_upwards [radStep 8 0 0 w (by norm_num) (by norm_num) _ pair] with r hr
  rintro a T hT ⟨θ, h3, h4, h5⟩ s t u hst htu hu e1 e2
  obtain ⟨A, C, c, W₀, U₀, k1, k2, k3, k4, -⟩ := hr a T θ hT h3 h4 h5
  exact window_circle (by exact_mod_cast hT) k1 k2 k3 k4 hst htu hu e1 e2

end IGBlueprint.Lib.N56_13Fin
