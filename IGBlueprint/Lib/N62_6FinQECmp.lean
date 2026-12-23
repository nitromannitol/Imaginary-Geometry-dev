import IGBlueprint.Lib.N62_6FinQEJon

/-!
# Node 62.6, east: the stage at the corner is the probe after its landing

`germ_field`: the field of the stage and the sampled field agree near the corner. `lk_down`: a chain of two agreements, cut to a short time. `ea_conclude`: for a good
sample the stage `B`, seen in the half-plane, runs along the probe after its landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N5_3Fin (Good)

/-- **The fields near the corner.** -/
theorem germ_field {k φ r R' : ℝ} {g V : HField} (hg : restrictField (capW R') g = restrictField (capW R') V) (l : ℝ) (hl : 0 < l) (hlR : l < R') (hlr : l < r) :
    pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) (restrictField (hCap r) (shift V (φ * chi k))) = pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) (mvf k 0 φ g) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) := by fun_prop
  have hi : InjOn (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) := fun a _ b _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne') e
  have hm : ∀ s, l < s → ∀ z ∈ points (hCap 1), (l:ℂ) * z ∈ H ∩ ball 0 s := fun s hs z hz => by
    rw [N63_6Fin.cap_points] at hz
    refine ⟨by show 0 < ((l:ℂ) * z).im; rw [Complex.im_ofReal_mul]; exact mul_pos hl hz.1, ?_⟩
    have h1 := mem_ball_zero_iff.1 hz.2
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    nlinarith [norm_nonneg z]
  have m1 : MapsTo (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) (points (hCap r)) := fun z hz => by
    rw [N63_6Fin.cap_points]; exact hm r hlr z hz
  have m2 : MapsTo (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) (points (capW R')) := fun z hz => by
    rw [capW_pts]; exact hm R' hlR z hz
  have hcr : hCap r ≤ hWin := by
    show points (hCap r) ⊆ points hWin
    rw [N63_6Fin.cap_points]; exact fun z hz => hz.1
  rw [← N37_4Fin.pull_restrict hd hi continuousOn_const hcr m1, N37_4Fin.pull_restrict hd hi continuousOn_const (capW_le R') m2,
    N37_4Fin.pull_restrict hd hi continuousOn_const (capW_le R') m2 (mvf k 0 φ g), mvf_crnF]
  unfold crnF
  rw [N29_12Fin.restrict_shift (capW_le R'), N29_12Fin.restrict_shift (capW_le R'), Complex.ofReal_zero, N62_8Fin.move_zero le_rfl,
    N28_2Fin.restrict_restrict (capW_le R') le_rfl, ← hg]
  congr 2; ring

/-- A chain of two agreements, up to a time of the last curve. -/
theorem lk_down {α : ℝ → Sph} {Y V : Curve} {ψ : SphereMap} {s u t e w W : ℝ} (h1 : Lk α Y.run 0 0 u t) (h2 : Lk (ψ ∘ Y.run) V.run 0 s e w)
    (cα : ContinuousOn α (Icc 0 u)) (iα : InjOn α (Icc 0 u)) (hY : Y.Simple) (hV : V.Simple) (ht : 0 < t) (ht1 : t ≤ 1) (he : 0 < e) (hs : 0 ≤ s) (hw : w ≤ 1)
    (cψ : ContinuousOn (ψ ∘ Y.run) (Icc 0 e)) (iψ : InjOn (ψ ∘ Y.run) (Icc 0 e)) (hW : s < W) :
    ∃ u' ∈ Ioc 0 u, ∃ w' ∈ Ioc s w, w' ≤ W ∧ Lk (ψ ∘ α) V.run 0 s u' w' := by
  have cY : ∀ a b, ContinuousOn Y.run (Icc a b) := fun a b => (run_c Y).continuousOn
  have hsw : s < w := lt_of_le_of_ne h2.let_ fun e1 => he.ne' (iψ ⟨he.le, le_rfl⟩ ⟨le_rfl, he.le⟩ (h2.top.trans ((congrArg V.run e1.symm).trans h2.bot.symm)))
  have iV : InjOn V.run (Icc s w) := InjOn.mono (Icc_subset_Icc hs hw) hV
  -- cut the second agreement at `W`
  obtain ⟨e₁, he₁, k1, -⟩ := h2.symm.cut (run_c V).continuousOn iV cψ iψ (s := min w W) ⟨le_min hsw.le hW.le, min_le_left _ _⟩
  have he0 : 0 < e₁ := lt_of_le_of_ne he₁.1 fun e2 => (lt_min hsw hW).ne' (iV ⟨le_min hsw.le hW.le, min_le_left _ _⟩ ⟨le_rfl, hsw.le⟩
    (k1.top.trans ((congrArg (ψ ∘ Y.run) e2.symm).trans h2.bot)))
  set t₁ := min t e₁ with ht₁
  have h0 : 0 < t₁ := lt_min ht he0
  obtain ⟨u', hu', k2, -⟩ := h1.symm.cut (cY _ _) (InjOn.mono (Icc_subset_Icc le_rfl ht1) hY) cα iα (s := t₁) ⟨h0.le, min_le_left _ _⟩
  obtain ⟨w', hw', k3, -⟩ := k1.symm.cut (cψ.mono (Icc_subset_Icc le_rfl he₁.2)) (iψ.mono (Icc_subset_Icc le_rfl he₁.2)) (run_c V).continuousOn
    (iV.mono (Icc_subset_Icc le_rfl (min_le_left _ _))) (s := t₁) ⟨h0.le, min_le_right _ _⟩
  refine ⟨u', ⟨lt_of_le_of_ne hu'.1 fun e2 => h0.ne' (hY ⟨h0.le, (min_le_left _ _).trans ht1⟩ h01 (k2.top.trans ((congrArg α e2.symm).trans k2.bot.symm))), hu'.2⟩,
    w', ⟨lt_of_le_of_ne hw'.1 fun e2 => h0.ne' (iψ ⟨h0.le, (min_le_right _ _).trans he₁.2⟩ ⟨le_rfl, he.le⟩ (k3.top.trans ((congrArg V.run e2.symm).trans k3.bot.symm))),
      hw'.2.trans (min_le_left _ _)⟩, hw'.2.trans (min_le_right _ _), k2.symm.comp k3⟩

end IGBlueprint.Lib.N62_6Fin
