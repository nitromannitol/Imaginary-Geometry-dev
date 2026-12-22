import IGBlueprint.Lib.ExtZhanGirB

/-! # Pathwise comparison of two Bessel-type equations -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

theorem contOn_int {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T) (u : ℝ) :
    ContinuousOn (fun t => u + ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hf (left_mem_uIcc)
  rw [uIcc_of_le hT] at h
  exact continuousOn_const.add h

theorem sub_int {f : ℝ → ℝ} {T : ℝ} (hf : IntervalIntegrable f volume 0 T) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable f volume s t ∧ IntervalIntegrable f volume 0 s ∧ IntervalIntegrable f volume 0 t :=
  have h : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ T → IntervalIntegrable f volume p q :=
    fun {p q} hp hpq hq => hf.mono_set (by
      rw [uIcc_of_le hpq, uIcc_of_le (hp.trans (hpq.trans hq))]
      exact Icc_subset_Icc hp hq)
  ⟨h hs hst ht, h le_rfl hs (hst.trans ht), h le_rfl (hs.trans hst) ht⟩

/-- One-sided comparison. -/
theorem one_side {d f g : ℝ → ℝ} {u u0 T : ℝ} (hu : 0 ≤ u) (hu0 : u0 ≤ u)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hd : ∀ t ∈ Icc 0 T, d t = u0 + ∫ s in (0 : ℝ)..t, f s)
    (h : ∀ᵐ s, s ∈ Ioc 0 T → 0 < d s → f s ≤ |g s|) :
    ∀ t ∈ Icc 0 T, d t ≤ u + ∫ s in (0 : ℝ)..t, |g s| := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  by_contra hcon
  rw [not_le] at hcon
  have hcd : ContinuousOn d (Icc 0 T) := (contOn_int hT hf u0).congr hd
  have hcG := contOn_int hT hg.abs u
  set G := fun t => u + ∫ s in (0 : ℝ)..t, |g s| with hG
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hG0 : ∀ r ∈ Icc 0 T, 0 ≤ G r := fun r hr =>
    add_nonneg hu (intervalIntegral.integral_nonneg hr.1 fun _ _ => abs_nonneg _)
  let S : Set ℝ := {r ∈ Icc 0 t | d r - G r ≤ 0}
  have hSc : IsCompact S := by
    have : IsClosed S := ((hcd.sub hcG).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact isCompact_Icc.of_isClosed_subset this fun r hr => hr.1
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by
    have h1 := hd 0 ⟨le_rfl, hT⟩
    simp only [intervalIntegral.integral_same, add_zero] at h1
    simp [hG, h1, hu0]⟩
  obtain ⟨s, hsS, hsm⟩ := hSc.exists_isGreatest ⟨0, h0S⟩
  have hst : s ≤ t := hsS.1.2
  obtain ⟨i1, i2, i3⟩ := sub_int hf hsS.1.1 hst ht.2
  obtain ⟨j1, j2, j3⟩ := sub_int hg.abs hsS.1.1 hst ht.2
  have hle : ∫ r in s..t, f r ≤ ∫ r in s..t, |g r| := by
    refine intervalIntegral.integral_mono_ae_restrict hst i1 j1 ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [h] with r hr hrs
    have hrT : r ∈ Icc 0 T := ⟨hsS.1.1.trans hrs.1.le, hrs.2.trans ht.2⟩
    refine hr ⟨hsS.1.1.trans_lt hrs.1, hrT.2⟩ ?_
    by_contra hneg
    have : r ∈ S := ⟨⟨hrT.1, hrs.2⟩, by linarith [hG0 r hrT, not_lt.1 hneg]⟩
    exact absurd (hsm this) (not_le.2 hrs.1)
  have e1 := intervalIntegral.integral_add_adjacent_intervals i2 i1
  have e2 := intervalIntegral.integral_add_adjacent_intervals j2 j1
  have d1 := hd t ht
  have d2 := hd s (hsub hsS.1)
  have h3 := hsS.2
  simp only [hG] at h3 hcon
  linarith

/-- Two-sided comparison for the Bessel equations. -/
theorem compare {U U0 g : ℝ → ℝ} {c u T : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hU : ∀ t ∈ Icc 0 T, 0 < U t) (hU0 : ∀ t ∈ Icc 0 T, 0 ≤ U0 t)
    (hU0' : ∀ᵐ s, s ∈ Ioc 0 T → 0 < U0 s) (i1 : IntervalIntegrable (fun s => 1 / U s) volume 0 T)
    (i2 : IntervalIntegrable (fun s => 1 / U0 s) volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (hd : ∀ t ∈ Icc 0 T, U t - U0 t = u + ∫ s in (0 : ℝ)..t, (c * (1 / U s - 1 / U0 s) + g s)) :
    ∀ t ∈ Icc 0 T, |U t - U0 t| ≤ u + ∫ s in (0 : ℝ)..t, |g s| := by
  have hf := ((i1.sub i2).const_mul c).add hg
  intro t ht
  refine abs_le.2 ⟨?_, ?_⟩
  · have := one_side (d := fun t => -(U t - U0 t)) (f := fun s => -(c * (1 / U s - 1 / U0 s) + g s))
      (u0 := -u) hu (by linarith) hf.neg hg (fun t ht => by
        rw [hd t ht, intervalIntegral.integral_neg]; ring) (by
      filter_upwards [hU0'] with s hs hsT hpos
      have a1 := hU s ⟨hsT.1.le, hsT.2⟩
      have : 1 / U0 s ≤ 1 / U s := one_div_le_one_div_of_le a1 (by linarith)
      have := mul_nonneg hc (sub_nonneg.2 this)
      have := neg_abs_le (g s)
      linarith) t ht
    linarith
  · exact one_side (d := fun t => U t - U0 t) hu le_rfl hf hg hd (by
      filter_upwards [hU0'] with s hs hsT hpos
      have a1 := hs hsT
      have : 1 / U s ≤ 1 / U0 s := one_div_le_one_div_of_le a1 (by linarith)
      have := mul_nonneg hc (sub_nonneg.2 this)
      have := le_abs_self (g s)
      linarith) t ht

/-- A continuity argument. -/
theorem bootstrap {φ : ℝ → ℝ} {T : ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, (∀ s ∈ Ico 0 t, 0 < φ s) → 0 < φ t) : ∀ t ∈ Icc 0 T, 0 < φ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hφt⟩ := hcon
  let S : Set ℝ := {r ∈ Icc 0 T | φ r ≤ 0}
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun r hr => hr.1
  obtain ⟨s, hsS, hsm⟩ := hSc.exists_isLeast ⟨t, ht, hφt⟩
  refine absurd (h s hsS.1 fun r hr => ?_) (not_lt.2 hsS.2)
  by_contra hr'
  exact absurd (hsm ⟨⟨hr.1, hr.2.le.trans hsS.1.2⟩, not_lt.1 hr'⟩) (not_le.2 hr.2)

/-- The flow is Lipschitz in the driver. -/
theorem Alive.X_lip {W W' : ℝ → ℝ} (h : Alive W) (h' : Alive W') {x δ T : ℝ} (hx : 0 < x)
    (hW : ∀ t ∈ Icc 0 T, |W t - W' t| ≤ δ) : ∀ t ∈ Icc 0 T, |X W x t - X W' x t| ≤ 2 * δ := by
  intro t ht
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hW t ht)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have i1 : IntervalIntegrable (fun s => 2 / X W x s) volume 0 T := by
    simpa using intervalIntegrable_of_Ici (h.contOn_div hx 2 1) le_rfl hT
  have i2 : IntervalIntegrable (fun s => 2 / X W' x s) volume 0 T := by
    simpa using intervalIntegrable_of_Ici (h'.contOn_div hx 2 1) le_rfl hT
  have key : ∀ {W W' : ℝ → ℝ}, Alive W → Alive W' → (∀ t ∈ Icc 0 T, |W t - W' t| ≤ δ) →
      IntervalIntegrable (fun s => 2 / X W x s) volume 0 T →
      IntervalIntegrable (fun s => 2 / X W' x s) volume 0 T → X W x t - X W' x t ≤ 2 * δ := by
    intro W W' h h' hW i1 i2
    have hY : ∀ t ∈ Icc 0 T, (X W x t + W t) - (X W' x t + W' t) - δ =
        (-δ) + ∫ s in (0 : ℝ)..t, (2 / X W x s - 2 / X W' x s) := fun t ht => by
      rw [h.X_eq hx ht.1, h'.X_eq hx ht.1, intervalIntegral.integral_sub (sub_int i1 le_rfl ht.1 ht.2).1
        (sub_int i2 le_rfl ht.1 ht.2).1]; ring
    have h1 := one_side (d := fun t => (X W x t + W t) - (X W' x t + W' t) - δ) (g := fun _ => 0)
      (u := 0) (u0 := -δ) le_rfl (by linarith) (i1.sub i2) intervalIntegrable_const hY
      (ae_of_all _ fun s hs hpos => by
        have a1 := h.X_pos hx hs.1.le
        have a2 := h'.X_pos hx hs.1.le
        have a3 := abs_le.1 (hW s ⟨hs.1.le, hs.2⟩)
        have a4 : X W' x s ≤ X W x s := by linarith [a3.2]
        have : 2 / X W x s ≤ 2 / X W' x s := div_le_div_of_nonneg_left (by norm_num) a2 a4
        simp only [abs_zero]; linarith) t ht
    simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at h1
    have := abs_le.1 (hW t ht)
    linarith [this.1]
  have k1 := key h h' hW i1 i2
  have k2 := key h' h (fun t ht => by rw [abs_sub_comm]; exact hW t ht) i2 i1
  exact abs_le.2 ⟨by linarith, k1⟩

end IGBlueprint.Lib.ExtZhan
