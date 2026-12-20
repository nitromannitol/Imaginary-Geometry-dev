import IGBlueprint.Lib.N37_3GreenPrimitive

/-! Convert distributional agreement of a correction into pointwise agreement
where the transported source vanishes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm
open IGBlueprint.Lib.N37_3Gr IGBlueprint.Lib.N37_3Gm

def source (a : Stage) (w : ℂ → ℝ) : ℂ → ℝ :=
  ((chartS a).dom : Set ℂ).indicator (lapDen w)

def poleMap (a : Stage) := confMod (chartS a).1 (chartS a).dom

theorem measurable_poleMap (a : Stage) : Measurable (poleMap a) :=
  measurable_confMod (isConformalOnto_chart (isConformal_chartS a))

theorem source_spec {a : Stage} {w : ℂ → ℝ} {y : ℂ} (hy : source a w y ≠ 0) :
    poleMap a y ∈ H ∧ (chartS a).2.1 (poleMap a y) = y ∧ lapDen w y ≠ 0 := by
  have hm : y ∈ ((chartS a).dom : Set ℂ) := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  rw [source, indicator_of_mem hm] at hy
  rw [poleMap, confMod_eqOn hm]
  exact ⟨(isConformal_chartS a).fwd_mem hm, (isConformal_chartS a).inv_fwd hm, hy⟩

theorem source_data (a : Stage) {w : ℂ → ℝ} (hw : N37_3Ed.Cutoff w) :
    Measurable (source a w) ∧ Integrable (source a w) := by
  have h := continuous_lapDen hw.1 hw.2.1
  have hm := (chartS a).dom.isOpen.measurableSet
  exact ⟨h.measurable.indicator hm,
    (h.integrable_of_hasCompactSupport (hasCompactSupport_lapDen hw.2.1)).indicator hm⟩

theorem Correction.pointwise {a : Stage} {w g : ℂ → ℝ} (hg : Correction a w g)
    {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H)
    {u : ℂ → ℝ} (hu : Harmonic A u)
    (he : ∀ z ∈ A, potential (source a w) (poleMap a) z - w ((chartS a).2.1 z) = u z) :
    EqOn g u A := by
  let T := regular hWin g
  have hT : Represents T A g := fun φ _ => N25_2.regular_apply (locInt_harmH hg.1) φ
  have hT' : Represents T A u := by
    intro φ hφ
    rw [hT φ hφ, hg.2 φ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : φ z = 0
    · simp [hz]
    have hm := hφ (subset_tsupport _ hz)
    dsimp only
    rw [greenPot_inv_eq (isConformal_chartS a) _ (hAH hm)]
    exact congrArg (· * φ z) (he z hm)
  intro z hz
  exact (N26_2.hvalue_eq (U := hWin) (T := T) hA hAH (fun y hy => hg.1 y (hAH hy)) hT hz).symm.trans
    (N26_2.hvalue_eq (U := hWin) (T := T) hA hAH hu hT' hz)

theorem Correction.reflect {a : Stage} {w g : ℂ → ℝ} (hg : Correction a w g)
    (hw : N37_3Ed.Cutoff w) {U : ℂ → ℝ} (hU : Harmonic H U)
    {x δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ z ∈ H, ‖z - x‖ < δ →
      w ((chartS a).2.1 z) = U ((chartS a).2.1 z) ∧ lapDen w ((chartS a).2.1 z) = 0) :
    ∃ r > 0, oddAcross r (fun z => U ((chartS a).2.1 (z + x)) + g (z + x)) := by
  let p := fun y => ((x : ℂ) - poleMap a y)⁻¹
  have hd : ∀ y, source a w y ≠ 0 → δ ≤ ‖(x : ℂ) - poleMap a y‖ := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := source_spec hy
    rw [norm_sub_rev]
    by_contra! h
    have he := (hc _ h1 h).2
    rw [h2] at he
    exact h3 he
  have hn : ∀ y, source a w y ≠ 0 → (x : ℂ) - poleMap a y ≠ 0 :=
    fun y hy => norm_pos_iff.1 (hδ.trans_le (hd y hy))
  obtain ⟨hm, hi⟩ := source_data a hw
  have h : LogData (source a w) p δ⁻¹ := by
    refine ⟨hm, hi, (measurable_const.sub (measurable_poleMap a)).inv, by positivity, fun y hy => ?_⟩
    dsimp only [p]
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hδ (hd y hy)
  let A := H ∩ ball (x : ℂ) (δ / 2)
  have ho : IsOpen A := isOpen_H.inter isOpen_ball
  have hs : A ⊆ H := inter_subset_left
  have hsmall (z : ℂ) (hz : z ∈ A) : ‖z - x‖ * δ⁻¹ < 1 / 2 := by
    have h1 := hz.2
    rw [mem_ball, dist_eq_norm] at h1
    rw [← div_eq_mul_inv, div_lt_iff₀ hδ]
    linarith
  let f := fun z => primitive (source a w) p (z - x)
  have hf : DifferentiableOn ℂ f A := fun z hz =>
    ((h.prim_diff (hsmall z hz)).comp z (differentiableAt_id.sub_const _)).differentiableWithinAt
  have hUi : Harmonic H (U ∘ (chartS a).2.1) :=
    harmonicOnNhd_comp_holo isOpen_H isOpen_H hU (isConformal_chartS a).1 (isConformal_chartS a).2.1
  have hlocal : EqOn g (fun z => (f z).im - U ((chartS a).2.1 z)) A := by
    refine hg.pointwise ho hs (fun z hz =>
      (hf.analyticAt (ho.mem_nhds hz)).harmonicAt_im.sub (hUi z (hs hz))) ?_
    intro z hz
    have h1 := hz.2
    rw [mem_ball, dist_eq_norm] at h1
    have h2 := at_real_center h hn (hsmall z hz)
    rw [sub_add_cancel] at h2
    rw [h2, (hc z hz.1 (h1.trans (half_lt_self hδ))).1]
  refine reflects_of_potential (u := fun z => U ((chartS a).2.1 z) + g z) h hn
    (half_pos hδ) ?_
  intro z hz
  have hmz : z + x ∈ A := by
    refine ⟨show 0 < (z + x).im by simpa using (show 0 < z.im from hz.1), ?_⟩
    simpa [mem_ball, dist_eq_norm] using hz.2
  rw [hlocal hmz, add_sub_cancel, at_real_center h hn
    (z := z) (by simpa only [add_sub_cancel_right] using hsmall _ hmz)]
  simp [f,p]

end IGBlueprint.Lib.N37_3Cy
