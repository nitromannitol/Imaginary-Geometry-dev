import IGBlueprint.Lib.ExtMillerWuSw

/-!
# Node 38.3: the flow at a zero of the gap

At a zero `σ` of the gap the living points are `(r₀, ∞)` and the flow carries a right neighbourhood of `r₀` onto a right
neighbourhood of `0`: it moves no two points apart, and the distance to the image of `0⁺` decreases in time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

variable {w T V : ℝ → ℝ} {x y σ : ℝ}

/-- A swallowed point has a first time at which it is swallowed. -/
theorem first_dead (hw : Continuous w) (hw0 : w 0 = 0) (hx : 0 < x) (hσ : 0 ≤ σ) (h : ¬ Alive w x σ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ σ ∧ ¬ Alive w x t ∧ ∀ s : ℝ, 0 ≤ s → s < t → Alive w x s := by
  set D : Set ℝ := {s | 0 ≤ s ∧ ¬ Alive w x s} with hD
  have hne : D.Nonempty := ⟨σ, hσ, h⟩
  have hbd : BddBelow D := ⟨0, fun s hs => hs.1⟩
  have ht0 : 0 ≤ sInf D := le_csInf hne fun s hs => hs.1
  have hal : ∀ s : ℝ, 0 ≤ s → s < sInf D → Alive w x s := fun s hs hst => by
    by_contra h
    exact absurd (csInf_le hbd ⟨hs, h⟩) (not_le.2 hst)
  have hna : ¬ Alive w x (sInf D) := fun h => by
    obtain ⟨t', h1, h2⟩ := alive_open hw ht0 h
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne h1
    exact hs.2 (h2.mono hst.le)
  refine ⟨sInf D, lt_of_le_of_ne ht0 fun h0 => hna ?_, csInf_le hbd ⟨hσ, h⟩, hna, hal⟩
  rw [← h0]
  refine alive_of_forall_lt hw le_rfl fun s hs => ?_
  rw [le_antisymm hs.2 hs.1, hw0]; exact hx

/-- The distance of a living point to the image of `0⁺` decreases in time. -/
theorem dist_anti (hp : Pth w T V) (hy : 0 < y) (h : Alive w y σ) {s : ℝ} (hs : 0 ≤ s) (hsσ : s ≤ σ) :
    cflow w y σ - T σ ≤ cflow w y s - T s := by
  have hσ := hs.trans hsσ
  obtain ⟨δ, hδ, hr⟩ := exists_reg hp.wc h hσ
  have h1 := hr.c_eq hp hδ (s := σ) ⟨hσ, le_rfl⟩
  have h2 := hr.c_eq hp hδ (s := s) ⟨hs, hsσ⟩
  rw [hr.fl_cflow hp.wc hδ ⟨hσ, le_rfl⟩] at h1
  rw [hr.fl_cflow hp.wc hδ ⟨hs, hsσ⟩] at h2
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hy.le
  refine intervalIntegral.integral_mono_interval le_rfl hs hsσ (ae_of_all _ fun u => ?_) (hp.ii_bT hδ y hσ)
  exact div_nonneg zero_le_two (mul_nonneg (hδ.le.trans (le_fl w δ y u)) (hp.Tnn u))

theorem cflow_zero (hw : Continuous w) (hw0 : w 0 = 0) (h : Alive w y σ) (hσ : 0 ≤ σ) : cflow w y 0 = y := by
  have := ((h.isPosSol hw).2 0 ⟨le_rfl, hσ⟩).2
  rw [this, hw0]; simp

/-- **At a zero of the gap a living point is no further from the driver than it was from any swallowed point.** -/
theorem flow_le (hp : Pth w T V) (hw0 : w 0 = 0) (hσ : 0 ≤ σ) (hT : T σ = 0) (hy : 0 < y) (h : Alive w y σ)
    (hxy : x < y) (hx : 0 < x → ¬ Alive w x σ) : cflow w y σ ≤ y - x := by
  rcases le_or_gt x 0 with h0 | h0
  · have h1 := dist_anti hp hy h le_rfl hσ
    rw [hT, hp.T0, cflow_zero hp.wc hw0 h hσ] at h1
    linarith
  obtain ⟨t, ht0, htσ, hna, hal⟩ := first_dead hp.wc hw0 h0 hσ (hx h0)
  have h1 := dist_anti hp hy h ht0.le htσ
  rw [hT, gap_zero hp h0 ht0 hna hal, sub_zero, sub_zero] at h1
  refine h1.trans (not_lt.1 fun hlt => hna ?_)
  -- otherwise the flow of `x` stays away from `0` up to `t`
  set c := (cflow w y t - (y - x)) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hcont : ContinuousWithinAt (cflow w y) (Icc 0 t) t :=
    ((h.mono htσ).isPosSol hp.wc).1 t ⟨ht0.le, le_rfl⟩
  have hev : ∀ᶠ s in 𝓝[Icc 0 t] t, y - x + c < cflow w y s :=
    hcont.eventually_const_lt (by rw [hc]; linarith)
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set s₀ := max 0 (t - η / 2) with hs₀
  have hs₀0 : 0 ≤ s₀ := le_max_left _ _
  have hs₀t : s₀ < t := max_lt ht0 (by linarith)
  refine (hal s₀ hs₀0 hs₀t).of_forall_le_cflow hp.wc hs₀0 hc0 fun u hu hxu => ?_
  have hu0 := hs₀0.trans hu.1
  have h2 : y - x + c < cflow w y u := by
    refine hb ⟨?_, hu0, hu.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
    have := (le_max_right 0 (t - η / 2)).trans hu.1
    linarith
  have h3 := (cflow_lt_and_sub_le hp.wc hxu hxy hu0 ⟨hu0, le_rfl⟩).2
  linarith

/-- **The flow at a zero of the gap, near the last swallowed point.** -/
theorem flow_window (hp : Pth w T V) (hw0 : w 0 = 0) (hσ : 0 ≤ σ) (hT : T σ = 0) {e c : ℝ} (he : 0 < e)
    (hal : Alive w e σ) (hc : 0 < c) :
    ∃ r₀ r₁ : ℝ, 0 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ ≤ 2 * e ∧ (∀ x, r₀ < x → Alive w x σ) ∧ cflow w r₁ σ ≤ c ∧
      0 < cflow w r₁ σ ∧ StrictMonoOn (fun x => cflow w x σ) (Ioi r₀) ∧
      LipschitzOnWith 1 (fun x => cflow w x σ) (Ioi r₀) ∧
      Ioo 0 (cflow w r₁ σ) ⊆ (fun x => cflow w x σ) '' Ioo r₀ r₁ := by
  have hw := hp.wc
  set A : Set ℝ := {x | 0 < x ∧ Alive w x σ} with hA
  have hbd : BddBelow A := ⟨0, fun x hx => hx.1.le⟩
  have hne : A.Nonempty := ⟨e, he, hal⟩
  set r₀ := sInf A with hr₀
  have h0 : 0 ≤ r₀ := le_csInf hne fun x hx => hx.1.le
  have hre : r₀ ≤ e := csInf_le hbd (show e ∈ A from ⟨he, hal⟩)
  have hup : ∀ x, r₀ < x → Alive w x σ := fun x hx => by
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx
    exact ha.2.of_le hw hax.le hσ
  have hσm : σ ∈ Icc 0 σ := ⟨hσ, le_rfl⟩
  have hpos : ∀ x, r₀ < x → 0 < cflow w x σ := fun x hx => (hup x hx).cflow_pos hw hσm
  have hstep : ∀ x y, r₀ < x → x < y → cflow w x σ < cflow w y σ ∧ cflow w y σ - cflow w x σ ≤ y - x :=
    fun x y hx hxy => cflow_lt_and_sub_le hw (hup x hx) hxy hσ hσm
  have hle : ∀ y, r₀ < y → cflow w y σ ≤ y - r₀ := fun y hy => by
    have : r₀ ≤ y - cflow w y σ := le_of_forall_lt_imp_le_of_dense fun x hx => by
      have := flow_le hp hw0 hσ hT (h0.trans_lt hy) (hup y hy) (hx.trans hy) fun hx0 hax =>
        absurd (csInf_le hbd (show x ∈ A from ⟨hx0, hax⟩)) (not_le.2 hx)
      linarith
    linarith
  have hmono : StrictMonoOn (fun x => cflow w x σ) (Ioi r₀) := fun x hx y _ hxy => (hstep x y hx hxy).1
  have hlip : LipschitzOnWith 1 (fun x => cflow w x σ) (Ioi r₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases lt_trichotomy x y with h | h | h
    · have := hstep x y hx h
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 this.1), abs_sub_comm, abs_of_pos (sub_pos.2 h)]
      exact this.2
    · simp [h]
    · have := hstep y x hy h
      rw [abs_of_pos (sub_pos.2 this.1), abs_of_pos (sub_pos.2 h)]
      exact this.2
  have hm : 0 < min e c := lt_min he hc
  have hr : r₀ < r₀ + min e c := by linarith
  refine ⟨r₀, r₀ + min e c, h0, hr, by linarith [min_le_left e c], hup, ?_, hpos _ hr, hmono, hlip, fun v hv => ?_⟩
  · linarith [hle _ hr, min_le_right e c]
  · set y := r₀ + min (v / 2) (min e c / 2) with hy
    have hy0 : r₀ < y := by
      have : 0 < min (v / 2) (min e c / 2) := lt_min (half_pos hv.1) (half_pos hm)
      linarith
    have hy1 : y < r₀ + min e c := by linarith [min_le_right (v / 2) (min e c / 2)]
    have hyv : cflow w y σ ≤ v := by linarith [hle y hy0, min_le_left (v / 2) (min e c / 2), hv.1]
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc hy1.le
      (hlip.continuousOn.mono fun x hx => hy0.trans_le hx.1) ⟨hyv, hv.2.le⟩
    refine ⟨x, ⟨hy0.trans_le hx.1, lt_of_le_of_ne hx.2 fun h => ?_⟩, hxv⟩
    rw [h] at hxv
    exact hv.2.ne hxv.symm

end IGBlueprint.Lib.N38_3Fin
