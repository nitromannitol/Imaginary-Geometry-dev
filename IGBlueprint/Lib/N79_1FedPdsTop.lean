import IGBlueprint.Lib.N79_1FedPdsArc

/-!
# `StayRule` of node 79.1

`stayRule_of_wide`: `StayRule` from `WideArc`. For `n = 0` the two lines have one angle and join (`go_on`). For `n ≠ 0` the angles differ by `n` whole turns, and the lines
have no common arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwf (Apart)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid flat_spec restrict_twice small_win small_le near_mono)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.AnnularCut (halfDisc)

variable {q : ℝ}

/-- Stopped curves of two curves without a common arc have no common arc. -/
theorem no_arc {A B : Curve} {S S' : Set Sph} (H : Apart A B) (hT : 0 < A.firstTime S') {σ₁ σ₂ : ℝ} (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂) (h2 : σ₂ < 1)
    (hon : ∀ σ ∈ Icc σ₁ σ₂, (A.through S').run σ ∈ (B.through S).trace) : False := by
  have hTA := N37_3.firstTime_mem A S'
  have hTB := N37_3.firstTime_mem B S
  obtain ⟨t, ht, hn⟩ := H (A.firstTime S' * σ₁) (A.firstTime S' * σ₂) (mul_nonneg hT.le h0) (mul_lt_mul_of_pos_left h1 hT)
    ((mul_le_of_le_one_right hT.le h2.le).trans hTA.2)
  have e : A.firstTime S' * (t / A.firstTime S') = t := mul_div_cancel₀ _ hT.ne'
  have i : t / A.firstTime S' ∈ Icc σ₁ σ₂ := ⟨(le_div_iff₀ hT).2 (by linarith [ht.1]), (div_le_iff₀ hT).2 (by linarith [ht.2])⟩
  obtain ⟨s, hs, h3⟩ := hon _ i
  have h4 : (A.through S').run (t / A.firstTime S') = A.run t := (N1_1.part_run A hTA ⟨h0.trans i.1, i.2.trans h2.le⟩).trans (by rw [e])
  have h5 : (B.through S).run s = B.run (B.firstTime S * s) := N1_1.part_run B hTB hs
  exact hn ⟨B.firstTime S * s, ⟨mul_nonneg hTB.1 hs.1, (mul_le_of_le_one_right hTB.1 hs.2).trans hTB.2⟩, by rw [← h5, h3, h4]⟩

/-- Two lines whose angles differ by whole turns have no common arc. -/
theorem wide_apart (hw : WideArc) (hq : flowing q) {v x x' θ θ' : ℝ} {n : ℤ} (hn : n ≠ 0) (hθ : θ' = θ + n * (2 * π)) (h : ((flat v).word q x θ).ready)
    (h' : ((flat v).word q x' θ').ready) : ∀ᵐ g ∂(flat v).law, Apart ((flat v).line q x' θ' g) ((flat v).line q x θ g) := by
  have hp := Real.two_pi_pos
  rcases lt_or_gt_of_ne hn with h1 | h1
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have hm' : (n : ℝ) = -(m : ℝ) := by have := congrArg (Int.cast (R := ℝ)) hm; push_cast at this; linarith
    have m1 : 1 ≤ m := by omega
    have m2 : (1:ℝ) ≤ m := by exact_mod_cast m1
    have e : θ = θ' + m * (2 * π) := by rw [hθ, hm']; ring
    subst e
    rcases le_or_gt x x' with h2 | h2
    · exact (ordered_apart hq h2 (by nlinarith) h' h).mono fun _ a => a.1
    · exact (hw q hq v x x' θ' m h2 m1 h h').mono fun _ a => a.2
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h1.le
    have hm' : (n : ℝ) = (m : ℝ) := by rw [hm]; simp
    have m1 : 1 ≤ m := by omega
    have m2 : (1:ℝ) ≤ m := by exact_mod_cast m1
    rw [hm'] at hθ
    subst hθ
    rcases le_or_gt x' x with h2 | h2
    · exact (ordered_apart hq h2 (by nlinarith) h h').mono fun _ a => a.2
    · exact (hw q hq v x' x θ m h2 m1 h' h).mono fun _ a => a.1

/-- **`StayRule` from `WideArc`.** -/
theorem stayRule_of_wide (hw : WideArc) : N79_1FedPtd.StayRule := by
  intro q hq v n c ε y c' ε' y' hε hε' hcc hy hy' hr hr'
  have hχ : 0 < chi q := N43_1Fin.chi_pos hq
  have hv := flat_valid v
  have r1 := flat_ready hq hr
  obtain ⟨t1, f1⟩ := flat_facts hq r1
  obtain ⟨t2, f2⟩ := flat_facts hq hr'
  have hS : halfD c' ε' ⊆ halfD c ε := image_mono fun ζ hζ => ⟨hζ.1, by simpa using small_le hcc (ζ := ζ) (r := 0) (by simpa using hζ.2)⟩
  have key : ∀ᵐ h ∂(flat v).law, ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 →
      (∀ σ ∈ Icc σ₁ σ₂, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace) →
      ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace := by
    have hang : -(n * (2 * π * chi q)) / chi q = -(n * (2 * π)) := by field_simp
    have hpos : ∀ h, ((flat v).line q (-(y' : ℝ)) 0 h).start = pt ((-(y' : ℝ) : ℝ) : ℂ) → ((flat v).line q (-(y' : ℝ)) 0 h).trace ⊆ closure half →
        0 < ((flat v).line q (-(y' : ℝ)) 0 h).firstTime (halfD c' ε')ᶜ := fun h h1 h2 => N79Edges.firstTime_pos h1 h2 (N79_1Clo.neg_near hy')
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_div] at r1 t1 f1 ⊢
      filter_upwards [f1, f2, N79_1Cov.pair_join hq hv hr' r1] with h a1 a2 a3 σ₁ σ₂ h0 h1 h2 hon
      exact go_on a3 t2 a2.1 a1.1 a2.2.1 a1.2.1 a1.2.2.2 hS (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon
    · filter_upwards [f2, wide_apart hw hq hn (by rw [hang]; ring) r1 hr'] with h a2 a3 σ₁ σ₂ h0 h1 h2 hon
      exact (no_arc a3 (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon).elim
  filter_upwards [key, flat_shift hq v _ hy hr, (flat_spec hq v hy' hr').2] with h k1 k2 k3
  simp only
  rw [k2, restrict_twice (small_win hcc) (disc_le _ _), k3]
  exact k1

end IGBlueprint.Lib.N79_1FedPds
