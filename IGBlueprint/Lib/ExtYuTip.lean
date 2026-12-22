import IGBlueprint.Lib.ExtYuLine
import InteractingSLE.Spec.Sec5.Aux61RestartAccess
import InteractingSLE.Foundations.Loewner.YuanCorollary13Finite
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Supplement.RelTransHull
import InteractingSLE.WangWu.ReverseContactBdryGlue

/-!
# The trace just after a time, seen from the mapping-out function

For a Loewner trace that is injective up to `T₁`: a later point in the open half-plane is not in the hull at
time `r`, and the mapping-out function at time `r` sends the later points to the tip `0`. Every driven curve
is, up to every capacity time below its terminal one, a Loewner trace of a continuous driver on the line.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Complex
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C
open InteractingSLE.YuanCorollary13

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {r t T₁ : ℝ}

/-- A later point of the trace in the open half-plane is off the hull. -/
theorem later_notMem (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTrace W η) (hi : InjOn η (Icc 0 T₁))
    (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ T₁) (hH : η t ∈ QuantumZipper.H) : η t ∈ QuantumZipper.H \ fwdHull W r := by
  refine ⟨hH, fun hK => ?_⟩
  obtain ⟨hy, hFy, -⟩ := hη.extendFrom_shift_tip hW hW0 hr (sub_nonneg.2 hrt.le)
  rw [add_sub_cancel] at hFy
  set y := loewnerTip (QuantumZipper.RS.shiftDrive W r) (t - r)
  have hcl : η t ∈ closure (QuantumZipper.H \ fwdHull W r) := by
    have hne : (𝓝[QuantumZipper.H] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_H]; exact hy)
    have hlim := (hη.hasBdryLimits hW hW0 hr).tendsto hy
    rw [hFy] at hlim
    exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun w hw =>
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hr hw)
  have hfr : η t ∈ frontier (QuantumZipper.H \ fwdHull W r) ∩ QuantumZipper.H :=
    ⟨⟨hcl, fun h => (interior_subset h).2 hK⟩, hH⟩
  obtain ⟨s, hs, he⟩ := (InteractingSLE.WangWu.isLoewnerTraceLT_of_isLoewnerTrace hη
    (r + 1)).frontier_compl_fwdHull_inter_H_subset hr (lt_add_one r) hfr
  have := hi ⟨hs.1, hs.2.trans (hrt.le.trans ht)⟩ ⟨hr.trans hrt.le, ht⟩ he
  linarith [hs.2]

/-- The mapping-out function sends the points right after the tip to `0`. -/
theorem later_tendsto (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTrace W η) (hr : 0 ≤ r) :
    Tendsto (fun t => fwdMap W r (η t)) (𝓝[>] r ⊓ 𝓟 {t | η t ∈ QuantumZipper.H \ fwdHull W r}) (𝓝 0) := by
  let γ := loewnerTip (QuantumZipper.RS.shiftDrive W r)
  have hclock : Tendsto (fun t : ℝ => t - r) (𝓝[>] r) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hsub : Tendsto (fun t : ℝ => t - r) (𝓝 r) (𝓝 (r - r)) :=
        (continuous_id.sub continuous_const).tendsto r
      simpa only [sub_self] using hsub.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_nonneg.2 (show r < t from ht).le
  have hγlim : Tendsto (fun t => γ (t - r)) (𝓝[>] r) (𝓝 0) := by
    have h := (hη.continuousWithinAt_shift_Ici hW hW0 hr (le_refl (0 : ℝ))).tendsto.comp hclock
    have hγ0 : γ 0 = 0 := loewnerTip_shiftDrive_zero hW r
    change Tendsto (fun t => γ (t - r)) (𝓝[>] r) (𝓝 (γ 0)) at h
    rwa [hγ0] at h
  refine (hγlim.mono_left inf_le_left).congr' ?_
  have h1 : ∀ᶠ t in 𝓝[>] r ⊓ 𝓟 {t | η t ∈ QuantumZipper.H \ fwdHull W r}, r < t :=
    (eventually_mem_nhdsWithin (a := r) (s := Ioi r)).filter_mono inf_le_left
  have h2 : ∀ᶠ t in 𝓝[>] r ⊓ 𝓟 {t | η t ∈ QuantumZipper.H \ fwdHull W r}, η t ∈ QuantumZipper.H \ fwdHull W r :=
    (eventually_principal.2 fun _ h => h).filter_mono inf_le_right
  filter_upwards [h1, h2] with t ht' hηt
  obtain ⟨hγbar, hFγ, _⟩ := hη.extendFrom_shift_tip hW hW0 hr (sub_nonneg.2 ht'.le)
  rw [add_sub_cancel] at hFγ
  have hγH : γ (t - r) ∈ QuantumZipper.H := by
    by_contra hnot
    have hreal : (γ (t - r)).im = 0 := le_antisymm (not_lt.1 hnot) hγbar
    exact hη.extendFrom_not_mem hW hW0 hr hreal (hFγ ▸ hηt)
  have hFcont := (isConformalBijection_fwdMapInv hW hW0 hr).1.continuousOn
  rw [extendFrom_H_eq hFcont hγH] at hFγ
  have hG := QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hr hγH
  rw [hFγ] at hG
  exact hG.symm

/-- Points of the trace on the real line are not alive, if the trace is in the open half-plane at a dense
set of times. -/
theorem trace_not_alive (hW : Continuous W) (hW0 : W 0 = 0) (hη : IsLoewnerTrace W η) (hr : 0 ≤ r)
    (hgen : ∀ a b, 0 ≤ a → a < b → b ≤ r → ∃ t ∈ Ioo a b, η t ∈ QuantumZipper.H) {x : ℝ} {v : ℝ → ℂ}
    (hv : QuantumZipper.IsForwardSol W (x : ℂ) r v) : (x : ℂ) ∉ η '' Icc 0 r := by
  rintro ⟨u, hu, he⟩
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0, hη.1] at he
    have h1 := hv.2 0 ⟨le_rfl, le_rfl⟩
    rw [← he, hW0, intervalIntegral.integral_same, ofReal_zero, sub_zero, add_zero] at h1
    exact h1.1 h1.2
  · refine Supp8.RelTrans.notMem_closure_fwdHull_of_isForwardSol hW hr hv ?_
    rw [← he, hη.2.2 r hr]
    have h1 : u ∈ closure {t : ℝ | t ∈ Icc 0 r ∧ η t ∈ QuantumZipper.H} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, b, ha, hab, hb, hd⟩ : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ r ∧ ∀ t ∈ Ioo a b, dist u t < ε := by
        rcases lt_or_ge u r with h2 | h2
        · refine ⟨u, min r (u + ε), hu.1, lt_min h2 (by linarith), min_le_left _ _, fun t ht => ?_⟩
          have := ht.2.trans_le (min_le_right _ _)
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1]
        · refine ⟨max 0 (r - ε), r, le_max_left _ _, max_lt h0 (by linarith), le_rfl, fun t ht => ?_⟩
          have := (le_max_right _ _).trans_lt ht.1
          have h3 : u = r := le_antisymm hu.2 h2
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]
      obtain ⟨t, ht, htH⟩ := hgen a b ha hab hb
      exact ⟨t, ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, htH⟩, hd t ht⟩
    have hAc : IsCompact (η '' Icc 0 r) := isCompact_Icc.image_of_continuousOn (hη.2.1.mono Icc_subset_Ici_self)
    have h2 : ContinuousWithinAt η {t : ℝ | t ∈ Icc 0 r ∧ η t ∈ QuantumZipper.H} u :=
      (hη.2.1 u hu.1).mono fun t ht => ht.1.1
    refine h2.mem_closure h1 fun t ht => ?_
    by_contra hn
    exact (InteractingSLE.HalfPlaneSep.H_diff_fillH_subset_H_diff hAc.isClosed ⟨ht.2, hn⟩).2
      (mem_image_of_mem η ht.1)

/-- **A driven curve is, up to a time beyond `T`, a Loewner trace of a continuous driver on the line.** -/
theorem exists_stopped_trace {γ : ℝ → ℂ} (hγ : IsDrivenCurve γ) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < capLife γ) :
    ∃ (V : ℝ → ℝ) (η : ℝ → ℂ) (T₁ : ℝ), Continuous V ∧ V 0 = 0 ∧ (T : ℝ) < T₁ ∧
      ENNReal.ofReal T₁ < capLife γ ∧ (∀ r ∈ Icc 0 T₁, V r = segDriver γ r.toNNReal) ∧ IsLoewnerTrace V η ∧
      ∀ r ∈ Icc 0 T₁, η r = γ (capInv γ r) := by
  obtain ⟨T₃, h1, h2⟩ := exists_real_btwn_of_lt hT
  obtain ⟨T₂, h3, h4⟩ := exists_between h1
  obtain ⟨T₁, h5, h6⟩ := exists_between h3
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hT1 : 0 ≤ T₁ := hT0.trans h5.le
  have hlt : ∀ a : ℝ, 0 ≤ a → a < T₃ → ENNReal.ofReal a < capLife γ := fun a _ h =>
    (ENNReal.ofReal_le_ofReal h.le).trans_lt h2
  have h2' : ENNReal.ofReal T₂ < ENNReal.ofReal T₃ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hT0.trans h3.le)).2 h4
  have hLT := (hγ.isGeneratingTrace h2).isLoewnerTraceLT h2'
  have hWc : Continuous (frozenDrive (segDriver γ) T₂) :=
    continuous_frozenDrive_of_lt hγ.segDriver_spec.2.1 (hlt T₂ (hT0.trans h3.le) h4)
  have hW0 : frozenDrive (segDriver γ) T₂ 0 = 0 := by
    rw [frozenDrive_zero (hT0.trans h3.le), hγ.segDriver_spec.1]
  refine ⟨extDrive (frozenDrive (segDriver γ) T₂) T₁, extTrace (frozenDrive (segDriver γ) T₂)
    (fun s : ℝ => capTrace γ s.toNNReal) T₁, T₁, continuous_extDrive hWc, extDrive_zero hW0 hT1, h5,
    hlt T₁ hT1 (h6.trans h4), fun r hr => ?_, hLT.isLoewnerTrace_ext hWc hW0 hT1 h6, fun r hr => ?_⟩
  · rw [extDrive_eq hr.2, frozenDrive_eq ⟨hr.1, hr.2.trans h6.le⟩]
  · rw [extTrace_eq hr.2, capTrace, Real.coe_toNNReal _ hr.1]

end IGBlueprint.Lib.ExtYu
