import IGBlueprint.Lib.N79_1FedPdsEdg

/-!
# `StayEdge` of node 79.1: the assembly

`stayEdge_of_tip`: for `n = 0` the two lines have one angle and join (`go_on`). For `n ≠ 0` no common arc ends at a real point (`turn_edge`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPds

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1FedPsd (flat flatLine)
open IGBlueprint.Lib.N79_1FedRwl (flat_valid flat_spec restrict_twice small_win small_le)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1FedCon (disc_le)
open IGBlueprint.AnnularCut (halfDisc)

/-- Stopped curves: the common arc of the whole curves. -/
theorem no_edge {A B : Curve} {S S' : Set Sph} (hT : 0 < A.firstTime S')
    (H : ∀ t₁ t₂ p : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < 1 → A.run t₂ = pt (p : ℂ) → ¬ ∀ t ∈ Icc t₁ t₂, A.run t ∈ B.trace) {σ₁ σ₂ x : ℝ} (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂)
    (h2 : σ₂ < 1) (hx : (A.through S').run σ₂ = pt (x : ℂ)) (hon : ∀ σ ∈ Icc σ₁ σ₂, (A.through S').run σ ∈ (B.through S).trace) : False := by
  have hTA := N37_3.firstTime_mem A S'
  have hTB := N37_3.firstTime_mem B S
  have rA : ∀ s ∈ unitInterval, (A.through S').run s = A.run (A.firstTime S' * s) := fun s hs => N1_1.part_run A hTA hs
  have k : A.firstTime S' * σ₂ < A.firstTime S' := mul_lt_of_lt_one_right hT h2
  refine H (A.firstTime S' * σ₁) (A.firstTime S' * σ₂) x (mul_nonneg hT.le h0) (mul_lt_mul_of_pos_left h1 hT) (k.trans_le hTA.2)
    (by rw [← rA σ₂ ⟨h0.trans h1.le, h2.le⟩]; exact hx) fun t ht => ?_
  have e : A.firstTime S' * (t / A.firstTime S') = t := mul_div_cancel₀ _ hT.ne'
  have i : t / A.firstTime S' ∈ Icc σ₁ σ₂ := ⟨(le_div_iff₀ hT).2 (by linarith [ht.1]), (div_le_iff₀ hT).2 (by linarith [ht.2])⟩
  obtain ⟨s, hs, h3⟩ := hon _ i
  rw [rA _ ⟨h0.trans i.1, i.2.trans h2.le⟩, e] at h3
  have h5 : (B.through S).run s = B.run (B.firstTime S * s) := N1_1.part_run B hTB hs
  exact ⟨B.firstTime S * s, ⟨mul_nonneg hTB.1 hs.1, (mul_le_of_le_one_right hTB.1 hs.2).trans hTB.2⟩, by rw [← h5, h3]⟩

/-- **`StayEdge` from `TipPart`.** -/
theorem stayEdge_of_tip (hTip : TipPart) : N79_1FedPtd.StayEdge := by
  intro q hq v n c ε y c' ε' y' hε hε' hcc hy hy' hr hr'
  have hv := flat_valid v
  have r1 := flat_ready hq hr
  obtain ⟨t1, f1⟩ := flat_facts hq r1
  obtain ⟨t2, f2⟩ := flat_facts hq hr'
  have hS : halfD c' ε' ⊆ halfD c ε := image_mono fun ζ hζ => ⟨hζ.1, by simpa using small_le hcc (ζ := ζ) (r := 0) (by simpa using hζ.2)⟩
  have hχ : 0 < chi q := N43_1Fin.chi_pos hq
  have hang : -(n * (2 * π * chi q)) / chi q = -(n * (2 * π)) := by field_simp
  have hpos : ∀ h, ((flat v).line q (-(y' : ℝ)) 0 h).start = pt ((-(y' : ℝ) : ℝ) : ℂ) → ((flat v).line q (-(y' : ℝ)) 0 h).trace ⊆ closure half →
      0 < ((flat v).line q (-(y' : ℝ)) 0 h).firstTime (halfD c' ε')ᶜ := fun h h1 h2 => N79Edges.firstTime_pos h1 h2 (N79_1Clo.neg_near hy')
  have key : ∀ᵐ h ∂(flat v).law, ∀ σ₁ σ₂ : ℝ, 0 ≤ σ₁ → σ₁ < σ₂ → σ₂ < 1 →
      (∃ x : ℝ, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ₂ = pt x) →
      (∀ σ ∈ Icc σ₁ σ₂, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace) →
      ∃ σ₃, σ₂ < σ₃ ∧ σ₃ ≤ 1 ∧ ∀ σ ∈ Icc σ₂ σ₃, (((flat v).line q (-(y' : ℝ)) 0 h).through (halfD c' ε')ᶜ).run σ ∈
        (((flat v).line q (-(y : ℝ)) (-(n * (2 * π * chi q)) / chi q) h).through (halfD c ε)ᶜ).trace := by
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_div] at r1 t1 f1 ⊢
      filter_upwards [f1, f2, N79_1Cov.pair_join hq hv hr' r1] with h a1 a2 a3 σ₁ σ₂ h0 h1 h2 _ hon
      exact go_on a3 t2 a2.1 a1.1 a2.2.1 a1.2.1 a1.2.2.2 hS (hpos h a2.2.2.1 a2.2.2.2) h0 h1 h2 hon
    · filter_upwards [f2, turn_edge hTip hq hn (by rw [hang]; ring) r1 hr'] with h a2 a3 σ₁ σ₂ h0 h1 h2 hx hon
      obtain ⟨x, hx⟩ := hx
      exact (no_edge (hpos h a2.2.2.1 a2.2.2.2) a3 h0 h1 h2 hx hon).elim
  filter_upwards [key, flat_shift hq v _ hy hr, (flat_spec hq v hy' hr').2] with h k1 k2 k3
  simp only
  rw [k2, restrict_twice (small_win hcc) (disc_le _ _), k3]
  exact k1

end IGBlueprint.Lib.N79_1FedPds
