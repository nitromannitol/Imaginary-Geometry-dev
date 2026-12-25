import Mathlib

/-!
# Comparisons for the centred real Loewner equation

Two solutions keep the order of their starting points, and a nonnegative solution grows at most linearly.
-/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology

/-! ### Comparisons -/

/-- Two solutions of the centred equation keep the order of their starting points. -/
theorem loewner_le {V f g : ℝ → ℝ} {a b t : ℝ}
    (hfc : ContinuousOn f (Icc 0 t)) (hgc : ContinuousOn g (Icc 0 t))
    (hif : IntervalIntegrable (fun r => (f r)⁻¹) volume 0 t)
    (hig : IntervalIntegrable (fun r => (g r)⁻¹) volume 0 t)
    (hf : ∀ r ∈ Icc 0 t, f r = a - V r + 2 * ∫ s in (0 : ℝ)..r, (f s)⁻¹)
    (hg : ∀ r ∈ Icc 0 t, g r = b - V r + 2 * ∫ s in (0 : ℝ)..r, (g s)⁻¹)
    (hab : a ≤ b) (hg0 : ∀ r ∈ Icc 0 t, 0 ≤ g r)
    (hne : ∀ᵐ s ∂volume, s ∈ Ioc 0 t → g s ≠ 0) :
    ∀ r ∈ Icc 0 t, f r ≤ g r := by
  intro r1 hr1
  by_contra hlt
  push Not at hlt
  have ht : 0 ≤ t := hr1.1.trans hr1.2
  have h0mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  set S : Set ℝ := Icc 0 r1 ∩ (fun r => f r - g r) ⁻¹' Iic 0 with hS
  have hsub : Icc 0 r1 ⊆ Icc 0 t := Icc_subset_Icc_right hr1.2
  have hScl : IsClosed S :=
    ((hfc.sub hgc).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hr1.1⟩, ?_⟩
    show f 0 - g 0 ≤ 0
    rw [hf 0 h0mem, hg 0 h0mem]
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    linarith
  have hSbdd : BddAbove S := ⟨r1, fun s hs => hs.1.2⟩
  set s0 := sSup S with hs0
  have hs0S : s0 ∈ S := hScl.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs0t : s0 ∈ Icc 0 t := hsub hs0S.1
  have hs01 : s0 ≤ r1 := hs0S.1.2
  have hsubI : ∀ c ∈ Icc 0 t, ∀ d ∈ Icc 0 t, uIcc c d ⊆ uIcc 0 t := fun c hc d hd => by
    rw [uIcc_of_le ht]; exact uIcc_subset_Icc hc hd
  have hif1 : IntervalIntegrable (fun r => (f r)⁻¹) volume s0 r1 := hif.mono_set (hsubI _ hs0t _ hr1)
  have hig1 : IntervalIntegrable (fun r => (g r)⁻¹) volume s0 r1 := hig.mono_set (hsubI _ hs0t _ hr1)
  have hadd : ∀ {h : ℝ → ℝ}, IntervalIntegrable h volume 0 t →
      ∫ s in (0 : ℝ)..r1, h s = (∫ s in (0 : ℝ)..s0, h s) + ∫ s in s0..r1, h s := fun {h} hh =>
    (intervalIntegral.integral_add_adjacent_intervals (hh.mono_set (hsubI _ h0mem _ hs0t))
      (hh.mono_set (hsubI _ hs0t _ hr1))).symm
  have hint : ∫ s in s0..r1, (f s)⁻¹ ≤ ∫ s in s0..r1, (g s)⁻¹ := by
    refine intervalIntegral.integral_mono_ae_restrict hs01 hif1 hig1 ?_
    have h1 : ∀ᵐ s ∂volume.restrict (Icc s0 r1), s ≠ s0 :=
      ae_restrict_of_ae (Measure.ae_ne volume s0)
    have h2 : ∀ᵐ s ∂volume.restrict (Icc s0 r1), s ∈ Ioc 0 t → g s ≠ 0 := ae_restrict_of_ae hne
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hs3
    have hss : s0 < s := lt_of_le_of_ne hs3.1 (Ne.symm hs1)
    have hst : s ∈ Icc 0 t := ⟨hs0t.1.trans hs3.1, hs3.2.trans hr1.2⟩
    have hfg : g s < f s := by
      by_contra hc
      push Not at hc
      have : s ∈ S := ⟨⟨hst.1, hs3.2⟩, by show f s - g s ≤ 0; linarith⟩
      exact absurd (le_csSup hSbdd this) (not_le.2 hss)
    have hgs : 0 < g s :=
      lt_of_le_of_ne (hg0 s hst) (Ne.symm (hs2 ⟨hs0t.1.trans_lt hss, hst.2⟩))
    exact inv_anti₀ hgs hfg.le
  have e1 := hf r1 hr1
  have e2 := hg r1 hr1
  have e3 := hf s0 hs0t
  have e4 := hg s0 hs0t
  rw [hadd hif] at e1
  rw [hadd hig] at e2
  have h5 : f s0 - g s0 ≤ 0 := hs0S.2
  linarith

/-- A nonnegative solution of `e = c + U + 2 ∫ 1/e` with `|U| ≤ M` grows at most linearly. -/
theorem le_of_reflected {e U : ℝ → ℝ} {c t M : ℝ}
    (hec : ContinuousOn e (Icc 0 t)) (hie : IntervalIntegrable (fun r => (e r)⁻¹) volume 0 t)
    (he : ∀ r ∈ Icc 0 t, e r = c + U r + 2 * ∫ s in (0 : ℝ)..r, (e s)⁻¹)
    (hU0 : U 0 = 0) (hU : ∀ r ∈ Icc 0 t, |U r| ≤ M) :
    ∀ r ∈ Icc 0 t, e r ≤ max 1 c + 2 * M + 2 * r := by
  intro r1 hr1
  have ht : 0 ≤ t := hr1.1.trans hr1.2
  have h0mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hU 0 h0mem)
  set S : Set ℝ := Icc 0 r1 ∩ e ⁻¹' Iic (max 1 c) with hS
  have hsub : Icc 0 r1 ⊆ Icc 0 t := Icc_subset_Icc_right hr1.2
  have hScl : IsClosed S := (hec.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, hr1.1⟩, ?_⟩
    show e 0 ≤ max 1 c
    rw [he 0 h0mem, hU0]
    simp
  have hSbdd : BddAbove S := ⟨r1, fun s hs => hs.1.2⟩
  set s0 := sSup S with hs0
  have hs0S : s0 ∈ S := hScl.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs0t : s0 ∈ Icc 0 t := hsub hs0S.1
  have hs01 : s0 ≤ r1 := hs0S.1.2
  have hsubI : ∀ c' ∈ Icc 0 t, ∀ d ∈ Icc 0 t, uIcc c' d ⊆ uIcc 0 t := fun c' hc d hd => by
    rw [uIcc_of_le ht]; exact uIcc_subset_Icc hc hd
  have hie1 : IntervalIntegrable (fun r => (e r)⁻¹) volume s0 r1 := hie.mono_set (hsubI _ hs0t _ hr1)
  have hadd : ∫ s in (0 : ℝ)..r1, (e s)⁻¹ = (∫ s in (0 : ℝ)..s0, (e s)⁻¹) + ∫ s in s0..r1, (e s)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals (hie.mono_set (hsubI _ h0mem _ hs0t))
      hie1).symm
  have hint : ∫ s in s0..r1, (e s)⁻¹ ≤ ∫ _ in s0..r1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_ae_restrict hs01 hie1 intervalIntegrable_const ?_
    have h1 : ∀ᵐ s ∂volume.restrict (Icc s0 r1), s ≠ s0 :=
      ae_restrict_of_ae (Measure.ae_ne volume s0)
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with s hs1 hs3
    have hss : s0 < s := lt_of_le_of_ne hs3.1 (Ne.symm hs1)
    have hbig : max 1 c < e s := by
      by_contra hc
      push Not at hc
      have : s ∈ S := ⟨⟨hs0t.1.trans hs3.1, hs3.2⟩, hc⟩
      exact absurd (le_csSup hSbdd this) (not_le.2 hss)
    exact inv_le_one_of_one_le₀ ((le_max_left 1 c).trans hbig.le)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hint
  have e1 := he r1 hr1
  have e3 := he s0 hs0t
  rw [hadd] at e1
  have h5 : e s0 ≤ max 1 c := hs0S.2
  have h6 := (abs_le.1 (hU r1 hr1)).2
  have h7 := (abs_le.1 (hU s0 hs0t)).1
  have h8 := hs0t.1
  linarith

end IGBlueprint.Lib.BoundaryPoint.Many
