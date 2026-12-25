import IGBlueprint.Lib.N78_ThnSle
import MoT.S12R2B

/-! # 12-R2, third part: the Brownian chord

Almost surely, for all positive rational times `T` at once, the inverse slit map of the trace driven by
`√κ B` at time `T` has a Hölder extension to the closed half-plane (`Slit`): it is the reverse map of the
reversed Brownian motion. The trace has area zero because it is thin. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Complex Filter Topology QuantumZipper
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open scoped ENNReal NNReal

namespace MoT.S12R2

/-- The Carathéodory extension of the reversed driver is the extended slit map. -/
theorem slit_of_car {W V : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ} {F : ℂ → ℂ} (hT : 0 < T) (hW : Continuous W)
    (hW0 : W 0 = 0) (hη : IsSimpleChord η) (hull : fwdHull W T = η '' Ioc 0 T)
    (htip : Tendsto (fun y : ℝ => fwdMapInv W T (y * I)) (𝓝[>] 0) (𝓝 (η T)))
    (hVc : Continuous V) (hV : EqOn (fwdMapInv W T) (revMap V T) H)
    (hF : Blueprint.IsCaratheodoryRevExt V T F)
    (hH : ∀ R : ℝ, 0 < R → IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R)) : Slit η T F := by
  have hFW : EqOn F (fwdMapInv W T) H := fun z hz => (hF.1 hz).trans (hV hz).symm
  have himg : F '' H = H \ η '' Ioc 0 T := by
    rw [hFW.image_eq, RS.image_fwdMapInv_H hW hW0 hT.le, hull]
  have hreal : ∀ x : ℝ, ∀ y ∈ H, F x ≠ F y := by
    intro x y hy h
    have hy0 : 0 < y.im := hy
    rcases (hF.2.2.2.2.2.2 _ (ofReal_Hbar x) y (le_of_lt (α := ℝ) hy)).1 h with
      h1 | ⟨s, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩ <;> [rw [← h1] at hy0; rw [h1] at hy0; rw [h1] at hy0] <;>
      simp at hy0
  have hinj0 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F x = F y → x = y := by
    intro x y hx hy h
    have h00 := Thm14WeldingData.weldingHom_zero V T
    rcases (hF.2.2.2.2.2.2 _ (ofReal_Hbar x) _ (ofReal_Hbar y)).1 h with
      h1 | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ofReal_injective h1
    · have h1' := ofReal_injective h1
      have h2' := ofReal_injective h2
      have hs0 : s = 0 := le_antisymm hs.2 (h1' ▸ hx)
      rw [h1', h2', hs0, h00]
    · have h1' := ofReal_injective h1
      have h2' := ofReal_injective h2
      have hs0 : s = 0 := le_antisymm hs.2 (h2' ▸ hy)
      rw [h1', h2', hs0, h00]
  have htip' : F 0 = η T := by
    have h1 := Thm14WeldingData.tendsto_revMap_of_car hF 0
    simp only [ofReal_zero, zero_add] at h1
    refine tendsto_nhds_unique h1 (htip.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine hV ?_
    show 0 < ((y : ℂ) * I).im
    simpa using hy
  have hne : ∀ t ∈ Ioo 0 T, η t ≠ F 0 := fun t ht h =>
    ht.2.ne (hη.2.2.1 ht.1.le hT.le (h.trans htip'))
  refine ⟨hF.2.1, JS.differentiableOn_of_caratheodoryRevExt hVc hT.le hF,
    JS.injOn_of_caratheodoryRevExt hF, hH, fun z hz h => ?_, hinj0, htip', fun t ht => ?_,
    fun x hx => ?_, ?_⟩
  · have : F z ∈ F '' H := ⟨z, hz, rfl⟩
    rw [himg] at this
    exact this.2 h
  · have hηH : η t ∈ H := hη.2.2.2.1 t ht.1
    obtain ⟨w, hw, hwt⟩ := hF.2.2.1 (le_of_lt (α := ℝ) hηH : η t ∈ Hbar)
    have hw0 : w.im = 0 := by
      by_contra h
      have hwH : w ∈ H := lt_of_le_of_ne (show (0 : ℝ) ≤ w.im from hw) (Ne.symm h)
      have : F w ∈ F '' H := ⟨w, hwH, rfl⟩
      rw [himg] at this
      exact this.2 ⟨t, ⟨ht.1, ht.2.le⟩, hwt.symm⟩
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = w := ⟨w.re, Complex.ext rfl (by simp [hw0])⟩
    rcases lt_or_ge 0 x with hx | hx
    · exact ⟨x, hx, hwt⟩
    · have him : (F x).im ≠ 0 := by rw [hwt]; exact (show (0 : ℝ) < (η t).im from hηH).ne'
      have hxm : zeroMinus V T ≤ x := by
        by_contra h
        exact him ((hF.2.2.2.2.2.1 x).2 (Or.inl (not_le.1 h).le))
      obtain ⟨h1, h2⟩ := Thm14WeldingData.weldingHom_mem_of_car hF ⟨hxm, hx⟩
      refine ⟨_, lt_of_le_of_ne h1 fun h => hne t ht ?_, h2.trans hwt⟩
      rw [← h, ofReal_zero, hwt] at h2
      exact h2.symm
  · by_contra h
    have : F x ∈ F '' H := by rw [himg]; exact ⟨hx, h⟩
    obtain ⟨y, hy, hyx⟩ := this
    exact hreal x y hy hyx.symm
  · refine ⟨zeroPlus V T + 1, by linarith [Thm14WeldingData.zeroPlus_nonneg V T], fun x hx => ?_⟩
    by_contra h
    have h1 := (hF.2.2.2.2.2.1 x).2 (Or.inr (by linarith [not_lt.1 h]))
    exact (show (0 : ℝ) < (F x).im from hx).ne' h1

/-- A thin set in every compact part of `ℍ` has area zero. -/
theorem null_of_thin {S : Set ℂ} (hS : S ⊆ H ∪ {0})
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ H → IGBlueprint.Lib.N78_1Small.ThinSet (S ∩ K)) :
    volume S = 0 := by
  have h1 : ∀ j : ℕ, volume (S ∩ IGBlueprint.Lib.N78_1Small.box j) = 0 := by
    intro j
    obtain ⟨α, C, hα, -, hb⟩ := h _ (IGBlueprint.Lib.N78_1Small.isCompact_box j)
      (IGBlueprint.Lib.N78_1Small.box_subset_H j)
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε ^ α)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => C * ε ^ α) (𝓝 0) (𝓝 (C * 0 ^ α)) :=
        ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto).const_mul C
      rw [Real.zero_rpow hα.ne', mul_zero] at h2
      simpa using (ENNReal.tendsto_ofReal h2).mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    exact (measure_mono (Metric.self_subset_cthickening _)).trans (hb ε hε)
  refine measure_mono_null (t := {0} ∪ ⋃ j, S ∩ IGBlueprint.Lib.N78_1Small.box j) (fun z hz => ?_)
    (measure_union_null (by simp) (measure_iUnion_null h1))
  rcases hS hz with h2 | h2
  · obtain ⟨j, hj⟩ := IGBlueprint.Lib.N78_1Small.exists_box (isCompact_singleton (x := z))
      (singleton_subset_iff.2 h2)
    exact Or.inr (mem_iUnion.2 ⟨j, hz, hj rfl⟩)
  · exact Or.inl h2

/-- **The Brownian chord**: simple, of area zero, with a Hölder slit map at each positive rational time. -/
theorem ae_trace {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {μ : Measure CPath} [IsProbabilityMeasure μ]
    (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ f ∂μ, IsSimpleChord (sleTrace κ canonBM f) ∧ volume (sleTrace κ canonBM f '' Ici 0) = 0 ∧
      ∀ T : ℚ, 0 < T → ∃ F, Slit (sleTrace κ canonBM f) T F := by
  have hrev : ∀ᵐ f ∂μ, ∀ T : ℚ, 0 < T → ∀ F : ℂ → ℂ,
      Blueprint.IsCaratheodoryRevExt
        (drive κ (UnzipInvariance.revBM canonBM (T : ℝ).toNNReal) f) T F →
      ∀ R : ℝ, 0 < R → IsHolderOn F (Icc (-R) R ×ℂ Icc 0 R) := by
    refine ae_all_iff.2 fun T => ?_
    by_cases hT : 0 < T
    · filter_upwards [RS.revMapHolder κ hκ hκ4 T (by exact_mod_cast hT) μ _
        (UnzipInvariance.isBrownianReal_revBM hμ.toIsPreBrownianReal continuous_canonBM
          (T : ℝ).toNNReal)] with f hf _ using hf
    · exact ae_of_all _ fun _ h => absurd h hT
  filter_upwards [hrev, RS.rohdeSchrammSimple κ hκ hκ4.le μ canonBM hμ,
    InteractingSLE.ae_isGeneratingTrace_sleTrace hμ hκ, hμ.eval_zero_ae_eq_zero,
    IGBlueprint.Lib.N78_1Small.sle_small κ hκ (by linarith) μ canonBM hμ] with f h1 h2 h3 h0 h4
  obtain ⟨hη, hull⟩ := h2
  refine ⟨hη, null_of_thin ?_ fun K hK hKH => ?_, fun T hT => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
    · exact Or.inr (by rw [← h]; exact hη.1)
    · exact Or.inl (hη.2.2.2.1 t h)
  · have : sleTrace κ canonBM f '' Ici 0 = range fun t : ℝ≥0 => sleTrace κ canonBM f t := by
      ext z
      exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩, fun ⟨t, h⟩ => ⟨t, t.2, h⟩⟩
    rw [this]
    exact h4 K hK hKH
  · have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hWc : Continuous (drive κ canonBM f) := RS.continuous_drive_path (continuous_canonBM f)
    have hW0 : drive κ canonBM f 0 = 0 := by simp [drive, h0]
    set V := drive κ (UnzipInvariance.revBM canonBM (T : ℝ).toNNReal) f with hVdef
    have hrc : Continuous fun s : ℝ≥0 => UnzipInvariance.revBM canonBM (T : ℝ).toNNReal s f := by
      have hc := continuous_canonBM f
      simp only [UnzipInvariance.revBM_apply]
      exact ((hc.comp (continuous_const.sub continuous_id)).add
        (hc.comp (continuous_id.max continuous_const))).sub continuous_const
    have hVc : Continuous V := RS.continuous_drive_path hrc
    have hV0 : V 0 = 0 := by
      simp [hVdef, drive, UnzipInvariance.revBM_apply]; right; ring
    have hEq : EqOn (fwdMapInv (drive κ canonBM f) T) (revMap V T) H := fun w hw =>
      RS.fwdMapInv_drive_eq_revMap_revBM κ canonBM hT'.le (continuous_canonBM f) h0 hw
    have hKs : IsSimpleCurveHull (revHull V T) := by
      rw [revHull, ← hEq.image_eq, RS.image_fwdMapInv_H hWc hW0 hT'.le, hull T hT'.le,
        diff_diff_cancel_left]
      · exact Thm14FromThm13.isSimpleCurveHull_image_Ioc hη hT'
      · rintro _ ⟨t, ht, rfl⟩
        exact hη.2.2.2.1 t ht.1
    obtain ⟨F, hF⟩ := CaraR.revMapCaratheodory V hVc hV0 T hT' hKs
    have htip := h3.2.2.1 (T : ℝ).toNNReal
    rw [Real.coe_toNNReal _ hT'.le] at htip
    exact ⟨F, slit_of_car hT' hWc hW0 hη (hull T hT'.le) htip hVc hEq hF (h1 T hT F hF)⟩

end MoT.S12R2
