import IGBlueprint.Lib.N29_4
import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N11_1RepConvHid
import IGBlueprint.Lib.N11_1RepConvFar
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 48.3, `DriveStep`: comparison of two marks

`half_max`: a one-sided maximum principle on the half-plane. `mark_le`: a conformal self map near the identity whose boundary values
respect two marks, except where a small barrier is large, moves the mark by little.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open InnerProductSpace (HarmonicOnNhd HarmonicAt)
open QuantumZipper (isOpen_H)

namespace IGBlueprint.Lib.N48_3Fin

local notation "QH" => QuantumZipper.H

/-- **Maximum principle on the half-plane**, with upper limits at the boundary and at infinity. -/
theorem half_max {D : ℂ → ℝ} (hD : HarmonicOnNhd D QH) (hb : ∀ x : ℝ, ∀ η > 0, ∀ᶠ z in 𝓝[QH] (x : ℂ), D z ≤ η)
    (hi : ∀ η > 0, ∀ᶠ z in cocompact ℂ ⊓ 𝓟 QH, D z ≤ η) : ∀ z ∈ QH, D z ≤ 0 := by
  intro z₀ hz₀
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ QH, R < ‖z‖ → D z ≤ ε := by
    have h1 := hi ε hε
    rw [← Metric.cobounded_eq_cocompact, eventually_inf_principal, ← comap_norm_atTop, eventually_comap, eventually_atTop] at h1
    obtain ⟨R, h2⟩ := h1
    exact ⟨R, fun z hz hzR => h2 _ hzR.le z rfl hz⟩
  set r := max R ‖z₀‖ + 1 with hr
  have hrR : R < r := by have := le_max_left R ‖z₀‖; linarith
  have hr0 : ‖z₀‖ < r := by have := le_max_right R ‖z₀‖; linarith
  have hO : IsOpen (QH ∩ ball (0 : ℂ) r) := isOpen_H.inter isOpen_ball
  have key := N11_1FinMax.harm_max hO (isBounded_ball.subset inter_subset_right) (w := fun z => D z - ε)
    (fun z hz => (hD z hz.1).sub (InnerProductSpace.harmonicAt_const ε)) (fun p hp η hη => ?_) z₀ ⟨hz₀, by simpa using hr0⟩
  · linarith
  · rw [frontier, hO.interior_eq] at hp
    have hp1 : 0 ≤ p.im := by
      have h1 : closure (QH ∩ ball (0 : ℂ) r) ⊆ {z : ℂ | 0 ≤ z.im} :=
        closure_minimal (fun z hz => le_of_lt (show 0 < z.im from hz.1)) (isClosed_le continuous_const Complex.continuous_im)
      exact h1 hp.1
    rcases hp1.eq_or_lt with h0 | h0
    · have e : p = ((p.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h0])
      have h1 := hb p.re η hη
      rw [← e] at h1
      filter_upwards [nhdsWithin_mono p inter_subset_left h1] with z hz
      linarith
    · have h1 : r ≤ ‖p‖ := by
        by_contra h
        exact hp.2 ⟨h0, by simpa using h⟩
      have h2 : ∀ᶠ z in 𝓝[QH ∩ ball (0 : ℂ) r] p, R < ‖z‖ :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds (hrR.trans_le h1))).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2, self_mem_nhdsWithin] with z hz hz'
      linarith [hR z hz'.1 hz]

/-- **Two marks which are respected up to a barrier are close.** -/
theorem mark_le {ψ : ℂ → ℂ} {β : ℂ → ℝ} {σ u v ε C : ℝ} (hσ : σ = 1 ∨ σ = -1) (hC : 0 ≤ C) (hψ : DifferentiableOn ℂ ψ QH) (hm : MapsTo ψ QH QH)
    (hn : ∀ z ∈ QH, ‖ψ z - z‖ ≤ C) (hn' : ∀ᶠ ρ : ℝ in atTop, ‖ψ (ρ * I) - ρ * I‖ ≤ C / ρ) (hβ : HarmonicOnNhd β QH) (hβ0 : ∀ z ∈ QH, 0 ≤ β z)
    (hβi : ∀ᶠ ρ : ℝ in atTop, ρ * β (ρ * I) ≤ ε)
    (hb : ∀ x : ℝ, (∀ᶠ z in 𝓝[QH] (x : ℂ), 1 ≤ β z) ∨ 0 < σ * (x - u) ∨ ∃ y : ℝ, Tendsto ψ (𝓝[QH] (x : ℂ)) (𝓝 y) ∧ 0 < σ * (v - y)) :
    σ * (u - v) ≤ Real.pi * ε := by
  have hπ := Real.pi_pos
  have a0 : ∀ (w : ℝ) {z : ℂ}, z ∈ QH → 0 ≤ (z - w).arg ∧ (z - w).arg ≤ Real.pi := fun w z hz => by
    have h1 : 0 < (z - (w : ℂ)).im := by simpa using (show 0 < z.im from hz)
    exact ⟨(N29_4.arg_mem_of_im_pos h1).1, (N29_4.arg_mem_of_im_pos h1).2.le⟩
  set D : ℂ → ℝ := fun z => σ * ((z - u).arg - (ψ z - v).arg) - Real.pi * β z with hD
  have hDh : HarmonicOnNhd D QH := fun z hz => by
    have h1 : HarmonicAt (fun z : ℂ => (ψ z - v).arg) z :=
      N4_1.harmonicAt_comp (m := fun w : ℂ => (w - (v : ℝ)).arg) (f := ψ) (N11_1Rep.harm_arg v _ (hm hz)) (hψ.analyticAt (isOpen_H.mem_nhds hz))
    have h2 := ((N11_1Rep.harm_arg u z hz).sub h1).const_smul (c := σ)
    have h3 := (hβ z hz).const_smul (c := Real.pi)
    exact h2.sub h3
  -- upper limits at the boundary
  have hDb : ∀ x : ℝ, ∀ η > 0, ∀ᶠ z in 𝓝[QH] (x : ℂ), D z ≤ η := fun x η hη => by
    rcases hb x with h | h | ⟨y, hy, h⟩
    · filter_upwards [h, self_mem_nhdsWithin] with z h1 hz
      have h2 := a0 u hz; have h3 := a0 v (hm hz)
      have h4 : Real.pi ≤ Real.pi * β z := le_mul_of_one_le_right hπ.le h1
      simp only [hD]
      rcases hσ with rfl | rfl <;> linarith
    · rcases hσ with rfl | rfl
      · have h1 := N11_1Rep.tendsto_arg_left (b := u) (x := x) (by linarith)
        filter_upwards [h1.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with z h2 hz
        have h3 := a0 v (hm hz); have h4 := mul_nonneg hπ.le (hβ0 z hz)
        simp only [hD]; linarith
      · have h1 := N11_1Rep.tendsto_arg_right (b := u) (x := x) (by linarith)
        filter_upwards [h1.eventually (lt_mem_nhds (show Real.pi - η < Real.pi by linarith)), self_mem_nhdsWithin] with z h2 hz
        have h3 := a0 v (hm hz); have h4 := mul_nonneg hπ.le (hβ0 z hz)
        simp only [hD]; linarith
    · have hy' : Tendsto ψ (𝓝[QH] (x : ℂ)) (𝓝[QH] (y : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hy, by
        filter_upwards [self_mem_nhdsWithin] with z hz using hm hz⟩
      rcases hσ with rfl | rfl
      · have h1 := (N11_1Rep.tendsto_arg_right (b := v) (x := y) (by linarith)).comp hy'
        filter_upwards [h1.eventually (lt_mem_nhds (show Real.pi - η < Real.pi by linarith)), self_mem_nhdsWithin] with z h2 hz
        have h3 := a0 u hz; have h4 := mul_nonneg hπ.le (hβ0 z hz)
        simp only [hD]; simp only [Function.comp_apply] at h2; linarith
      · have h1 := (N11_1Rep.tendsto_arg_left (b := v) (x := y) (by linarith)).comp hy'
        filter_upwards [h1.eventually (gt_mem_nhds hη), self_mem_nhdsWithin] with z h2 hz
        have h3 := a0 u hz; have h4 := mul_nonneg hπ.le (hβ0 z hz)
        simp only [hD]; simp only [Function.comp_apply] at h2; linarith
  -- the upper limit at infinity
  have hDi : ∀ η > 0, ∀ᶠ z in cocompact ℂ ⊓ 𝓟 QH, D z ≤ η := fun η hη => by
    set e := min (1 / 2) (η / 2) with he
    have he0 : 0 < e := lt_min (by norm_num) (by linarith)
    set K := C + |u| + |v| with hK
    have h1 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 QH, 3 * K / e + K < ‖z‖ := by
      refine Eventually.filter_mono inf_le_left ?_
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [h1, mem_inf_of_right (mem_principal_self QH)] with z hz hzH
    have h2 := N11_1Rep.arg_far (f := ψ z) (z := z) (p := v) (m := u) (D := K) (ε := e) (hm hzH) hzH he0 (min_le_left _ _)
      ((hn z hzH).trans (by rw [hK]; linarith [abs_nonneg u, abs_nonneg v])) (by rw [hK]; linarith [abs_nonneg u]) (by rw [hK]; linarith [abs_nonneg v]) hz
    have h3 := abs_le.1 h2
    have h4 : e ≤ η / 2 := min_le_right _ _
    have h5 := mul_nonneg hπ.le (hβ0 z hzH)
    simp only [hD]
    rcases hσ with rfl | rfl <;> linarith [h3.1, h3.2]
  have key := half_max hDh hDb hDi
  -- the coefficient at infinity
  obtain ⟨R, hR⟩ := eventually_atTop.1 hn'
  have hIH : ∀ ρ : ℝ, 0 < ρ → (ρ : ℂ) * I ∈ QH := fun ρ hρ => by show 0 < ((ρ : ℂ) * I).im; simpa using hρ
  have l1 := N29_4.tendsto_arg_sub (fun z => z) (C := 0) (R := 1) one_pos le_rfl (fun ρ hρ => ⟨hIH ρ (by linarith), by simp⟩) u
  have l2 := N29_4.tendsto_arg_sub ψ (C := C) (R := max R 1) (by positivity) hC
    (fun ρ hρ => ⟨hm (hIH ρ (by linarith [le_max_right R 1])), hR ρ ((le_max_left _ _).trans hρ)⟩) v
  have l3 := (l1.sub l2).const_mul σ
  refine le_of_tendsto l3 ?_
  filter_upwards [hβi, eventually_gt_atTop 0] with ρ h1 hρ
  have h2 := mul_le_mul_of_nonneg_left (key _ (hIH ρ hρ)) hρ.le
  simp only [hD, mul_zero] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hπ.le
  nlinarith

end IGBlueprint.Lib.N48_3Fin
