import IGBlueprint.Lib.N26_1FinCut
import IGBlueprint.Lib.N22_1FinPathDef

/-!
# Node 22.1, weight zero: a passive separator follows every solution started from it

`canon_from`: a separator which is passive up to `T` (`passiveTo T`) agrees on `[S, T]` with a
solution of the separator equation on `[S, T]` which has the same value at `S`.
`passiveUp_of_WP`: the separator equation on windows with left ends tending to `-∞` gives
`PassiveUp`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N22_1Zer

open IGBlueprint IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N21_3Fin (WP WP_of_old passiveTo_refl)

/-- The separator equation on a smaller window. -/
theorem WP_sub {U Z : ℝ → ℝ} {s t a b : ℝ} (h : WP U Z s t) (ha : s ≤ a) (hab : a ≤ b)
    (hb : b ≤ t) : WP U Z a b := by
  have hst : s ≤ t := ha.trans (hab.trans hb)
  have i1 : IntervalIntegrable (fun u => Real.cot (Z u / 2)) volume s a := h.1.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hst]; exact Icc_subset_Icc le_rfl (hab.trans hb))
  have i2 : IntervalIntegrable (fun u => Real.cot (Z u / 2)) volume a b := h.1.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hst]; exact Icc_subset_Icc ha hb)
  refine ⟨i2, ?_, fun u hu => ?_⟩
  · filter_upwards [h.2.1] with u hu huI using hu ⟨ha.trans huI.1, huI.2.trans hb⟩
  · have e1 := h.2.2 u ⟨ha.trans hu.1, hu.2.trans hb⟩
    have e2 := h.2.2 a ⟨ha, hab.trans hb⟩
    have e3 := intervalIntegral.integral_add_adjacent_intervals i1 (i2.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hu.2))
    linarith

section Canon

variable {e : PlaneRay} {S T : ℝ} {Y : ℝ → ℝ} (hU : Continuous e.U)
  (hX : ∀ t ≤ T, e.X t ∈ Icc 0 fullTurn) (hp : e.passiveTo T)
  (hYc : ContinuousOn Y (Icc S T)) (hYI : ∀ t ∈ Icc S T, Y t ∈ Icc 0 (2 * π))
  (hY : WP e.U Y S T)
include hU hX hp hYc hYI hY

/-- While the separator is ahead, the weighted difference does not increase. -/
theorem canon_step {s : ℝ} (hsS : S ≤ s) (hsT : s ≤ T) (hs : 0 < e.X s - Y s) :
    ∀ᶠ t in 𝓝[>] s, t ≤ T →
      Real.exp (t / 2) * (e.X t - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s) := by
  have hXs := cut_mem hX hsT
  have h1 := N26_1Fin.cut_upper hU hp hXs.1 (by
    have := (hYI s ⟨hsS, hsT⟩).1
    unfold PlaneRay.cut; rw [fullTurn_eq]; linarith)
  filter_upwards [h1, self_mem_nhdsWithin] with t h1 hst htT
  have hst : s < t := hst
  have hhs : 0 ≤ Real.exp (s / 2) * (e.X s - Y s) := (mul_pos (Real.exp_pos _) hs).le
  have hsub : {y | ∃ x, e.cut s ≤ x ∧ e.oldPoint s t x y} ⊆
      {y | Real.exp (t / 2) * (2 * π - y - Y t) ≤ Real.exp (s / 2) * (e.X s - Y s)} := by
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨Z, hZ, hZc, hZs, hZt, -, -⟩ := WP_of_old hU hst.le hxy
    have h := WP.le hst.le hZ (WP_sub hY hsS hst.le htT) hZc
      (hYc.mono (Icc_subset_Icc hsS htT))
    rw [hZs, hZt] at h
    refine h.trans (max_le hhs ?_)
    unfold PlaneRay.cut at hx
    rw [fullTurn_eq] at hx
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h := closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) (h1 htT)
  simp only [mem_ofPred_eq, PlaneRay.cut, fullTurn_eq, sub_sub_cancel] at h
  exact h

theorem canon_le (h0 : e.X S ≤ Y S) {t0 : ℝ} (ht : t0 ∈ Icc S T) : e.X t0 ≤ Y t0 := by
  have hXc : ContinuousOn e.X (Icc S t0) :=
    (continuousOn_X hU hX hp.1).mono fun v hv => mem_Iic.2 (hv.2.trans ht.2)
  have hYc' : ContinuousOn Y (Icc S t0) := hYc.mono (Icc_subset_Icc le_rfl ht.2)
  by_contra hcon
  have hpos0 : 0 < e.X t0 - Y t0 := by linarith [not_le.1 hcon]
  let h : ℝ → ℝ := fun t => Real.exp (t / 2) * (e.X t - Y t)
  have hh : ContinuousOn h (Icc S t0) :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (t / 2)).continuousOn.mul (hXc.sub hYc')
  have key : ∀ s ∈ Icc S t0, (∀ v ∈ Icc s t0, 0 < e.X v - Y v) → h t0 ≤ h s := fun s hs hpos => by
    have hcl : IsClosed ({v | h v ≤ h s} ∩ Icc s t0) := by
      have := (hh.mono (Icc_subset_Icc hs.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := h s))
      rwa [inter_comm] at this
    have hsub := hcl.Icc_subset_of_forall_mem_nhdsWithin (show h s ≤ h s from le_rfl)
      fun v hv => by
        have h1 := canon_step hU hX hp hYc hYI hY (hs.1.trans hv.2.1) (hv.2.2.le.trans ht.2)
          (hpos v ⟨hv.2.1, hv.2.2.le⟩)
        filter_upwards [h1, Ioo_mem_nhdsGT hv.2.2] with t h2 htt
        exact le_trans (h2 (htt.2.le.trans ht.2)) hv.1
    exact hsub ⟨hs.2, le_rfl⟩
  have hKc : IsCompact (Icc S t0 ∩ (fun v => e.X v - Y v) ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      ((hXc.sub hYc').preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u, hu, hmax⟩ := hKc.exists_isGreatest
    ⟨S, ⟨le_rfl, ht.1⟩, sub_nonpos.2 h0⟩
  have hu0 : e.X u - Y u ≤ 0 := hu.2
  have hlt : u < t0 := lt_of_le_of_ne hu.1.2 fun he => by rw [he] at hu0; linarith
  have hlim : Tendsto h (𝓝[Ioo u t0] u) (𝓝 (h u)) :=
    (hh u hu.1).mono_left (nhdsWithin_mono _ fun v hv => ⟨hu.1.1.trans hv.1.le, hv.2.le⟩)
  have hne : (𝓝[Ioo u t0] u).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hlt]; infer_instance
  have h1 : h t0 ≤ h u := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine key s ⟨hu.1.1.trans hs.1.le, hs.2.le⟩ fun v hv => ?_
    by_contra hc
    exact absurd (hmax ⟨⟨hu.1.1.trans (hs.1.le.trans hv.1), hv.2⟩, not_lt.1 hc⟩)
      (not_le.2 (hs.1.trans_le hv.1))
  have h2 : h u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hu0
  have h3 : 0 < h t0 := mul_pos (Real.exp_pos _) hpos0
  linarith

/-- **A passive separator is the solution started from it.** -/
theorem canon_from (h0 : e.X S = Y S) {t : ℝ} (ht : t ∈ Icc S T) : e.X t = Y t := by
  refine le_antisymm (canon_le hU hX hp hYc hYI hY h0.le ht) ?_
  have h := canon_le (e := N21_3Fin.refl e) (Y := fun u => 2 * π - Y u) (S := S) (T := T) hU.neg
    (fun t ht => by
      have := hX t ht
      constructor <;> simp only [N21_3Fin.refl] <;> linarith [this.1, this.2]) (passiveTo_refl hp)
    (continuousOn_const.sub hYc) (fun t ht => by
      have := hYI t ht
      constructor <;> linarith [this.1, this.2]) hY.reflect
    (by simp only [N21_3Fin.refl, fullTurn_eq]; linarith) ht
  simp only [N21_3Fin.refl, fullTurn_eq] at h
  linarith

end Canon

/-- `WP` only reads the separator on the window. -/
theorem WP_congr {U U' Z Z' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (h : WP U Z s t)
    (hU : ∀ u ∈ Icc s t, U u = U' u) (hZ : ∀ u ∈ Icc s t, Z u = Z' u) : WP U' Z' s t := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  refine ⟨h.1.congr fun u hu => ?_, ?_, fun u hu => ?_⟩
  · rw [uIoc_of_le hst] at hu
    simp only [hZ u (Ioc_subset_Icc_self hu)]
  · filter_upwards [h.2.1] with u hu huI
    rw [← hZ u huI]; exact hu huI
  · rw [← hZ u hu, ← hZ s hs, ← hU u hu, ← hU s hs, h.2.2 u hu]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    simp only [hZ v ⟨hv.1, hv.2.trans hu.2⟩]

/-- **The separator equation on large windows.** -/
theorem passiveUp_of_WP {e : PlaneRay} {T : ℝ} (hX : Continuous e.X)
    (h : ∀ S ≤ T, ∃ S' ≤ S, WP e.U e.X S' T) : PassiveUp e T := by
  intro S hS
  obtain ⟨S', hS', h1⟩ := h S hS
  obtain ⟨hi, hae, heq⟩ := WP_sub h1 hS' hS le_rfl
  have hpos : ∀ᵐ v ∂(volume.restrict (Ioc S T)), 0 < Real.sin (e.X v / 2) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with v hv hvI
    have := hv (Ioc_subset_Icc_self hvI)
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [this.1]) (by linarith [this.2])
  refine ⟨hpos, ?_, fun t ht => by linarith [heq t ht]⟩
  have hc : IntegrableOn (fun v => |Real.cot (e.X v / 2)| + 1) (Ioc S T) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).1 hi
    exact this.abs.add (integrable_const 1)
  refine hc.mono' ?_ ?_
  · have := hX.measurable
    exact (by fun_prop : Measurable fun v => (Real.sin (e.X v / 2))⁻¹).aestronglyMeasurable
  · filter_upwards [hpos] with v hv
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv), Real.cot_eq_cos_div_sin, abs_div,
      abs_of_pos hv, inv_eq_one_div, div_add_one hv.ne', div_le_div_iff_of_pos_right hv]
    have h2 := Real.sin_sq_add_cos_sq (e.X v / 2)
    have h3 := abs_nonneg (Real.cos (e.X v / 2))
    have h4 := sq_abs (Real.cos (e.X v / 2))
    nlinarith

end IGBlueprint.Lib.N22_1Zer
