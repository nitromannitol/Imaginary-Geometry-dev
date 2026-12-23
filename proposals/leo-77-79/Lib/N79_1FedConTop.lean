import IGBlueprint.Lib.N79_1FedConOne
import IGBlueprint.Lib.N79_1FedConCrv
import IGBlueprint.Lib.N79_1CovHlf

/-!
# `ContactStep` of node 79.1

`contactStep_of`: from `CoverHalf`. `contactStep : ContactStep`: the exact text.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1FedCon

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Fed (Cht Back Reads Runs ContactStep)
open IGBlueprint.Lib.N79_1Cov (discOut CoverHalf)

theorem contactStep_of (hCov : CoverHalf) : ContactStep := by
  intro q hq w hw b hb v hv Υ Φ a x₀ δ c ε hC hB hflat F hF
  obtain ⟨hr₀, hmap, hline⟩ := steps_word hq hw
  set b₀ := stepsOf q w with hb₀d
  have hb₀ : b₀.valid := stepsOf_valid q w
  have h₀ : ∀ x : ℝ, |x - x₀| < δ → x ∉ b₀.changes ∧ b₀.value x = v := fun x hx =>
    ⟨fun h => (hflat x hx).2.1 (N42_1Fin.breaks_iff.1 h), (hflat x hx).2.2⟩
  have hA : ∀ᵐ h ∂b₀.law, ∀ x r : ℚ, 0 < (r : ℝ) → |(x : ℝ) - x₀| + 4 * r ≤ δ → (∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) →
      (b₀.word q x 0).ready → ∃ N : Curve, N.Simple ∧ ((b₀.line q x 0 h).through (discOut x r)).subarc N ∧ N.trace ⊆ Pts x r ∧
        Hits q b c ε (fun y => F y (coordField (AnnularCut.halfDisc c ε) Φ a (chi q) h)) (N.map (onPt Υ)) := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun r => ?_
    by_cases h : 0 < (r : ℝ) ∧ |(x : ℝ) - x₀| + 4 * r ≤ δ ∧ (∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x r z) + c‖ < ε) ∧ (b₀.word q x 0).ready
    · filter_upwards [one_spot hCov hq hb₀ hb hC hB h₀ hv hF h.1 h.2.1 h.2.2.1 h.2.2.2] with g hg _ _ _ _ using hg
    · exact Eventually.of_forall fun g h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  have hall := ae_of_ae_map measurable_snd.aemeasurable (hmap.symm ▸ hA.and (hCov q hq b₀ hb₀ 0 0 hr₀))
  filter_upwards [hline, hall] with k hk ⟨h1, h2, h3⟩ τ hτ x₁ hx₁ hx₁δ hx₁ε
  rw [← hk] at h2 h3
  -- a disc about the contact on which everything is fine
  have hball : (x₁ : ℂ) ∈ ball (x₀ : ℂ) δ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx₁δ
  have hev : ∀ᶠ z in 𝓝 (x₁ : ℂ), ‖Υ z + c‖ < ε :=
    ((hC.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hball)).add continuousAt_const).norm.eventually_lt continuousAt_const hx₁ε
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r, r0, r1⟩ := exists_rat_btwn (show (0:ℝ) < min (ρ / 5) ((δ - |x₁ - x₀|) / 5) from lt_min (by linarith) (by linarith))
  have r2 : (r : ℝ) < ρ / 5 := r1.trans_le (min_le_left _ _)
  have r3 : (r : ℝ) < (δ - |x₁ - x₀|) / 5 := r1.trans_le (min_le_right _ _)
  obtain ⟨x', k1, k2, t, t', k3, k4, k5, k6, k7⟩ := h3 τ hτ x₁ hx₁
    (by rw [(lims_b₀ hb₀ h₀ hx₁δ).1, (lims_b₀ hb₀ h₀ hx₁δ).2]) r r0
  have hin : |(x' : ℝ) - x₀| + 4 * r ≤ δ := by
    have := abs_sub_le (x' : ℝ) x₁ x₀
    linarith
  have hD : ∀ z : ℂ, ‖z‖ < 4 → ‖Υ (spot x' r z) + c‖ < ε := fun z hz => hρ' _ (by
    rw [mem_ball, dist_eq_norm]
    have h4 : ‖spot x' r z - x₁‖ ≤ ‖spot x' r z - ((x' : ℝ) : ℂ)‖ + ‖(((x' : ℝ) - x₁ : ℝ) : ℂ)‖ := by
      refine le_trans (le_of_eq ?_) (norm_add_le _ _)
      congr 1; push_cast; ring
    rw [spot_norm r0, Complex.norm_real, Real.norm_eq_abs] at h4
    nlinarith)
  obtain ⟨N, n1, n2, n3, n4⟩ := h1 x' r r0 hin hD k2
  have hN : ∀ s ∈ N.trace, ∃ z ∈ ball (x₀ : ℂ) δ, 0 ≤ z.im ∧ s = pt z := fun s hs => by
    obtain ⟨z, z1, z2, rfl⟩ := n3 hs
    exact ⟨_, spot_mem r0 hin (by linarith), by rw [spot_im]; exact mul_nonneg r0.le z2, rfl⟩
  have hyr : (((Υ x₁).re : ℝ) : ℂ) = Υ x₁ := Complex.ext rfl (by simp [hC.real x₁ hx₁δ])
  obtain ⟨y, ⟨y1, y2⟩, u, u', u0, u1, u2, u3, u4, u5⟩ := chase (Q := fun y : ℚ => |y - c| < ε ∧ (b.word q (-y) 0).ready)
    (L := fun y => F y (coordField (AnnularCut.halfDisc c ε) Φ a (chi q) k.2)) (F := onPt Υ) h2 n1
    (onPt_cont isOpen_ball hC.diff.continuousOn fun s hs => (hN s hs).imp fun z hz => ⟨hz.1, hz.2.2⟩)
    (fun s hs s' hs' e => by
      obtain ⟨z, z1, -, rfl⟩ := hN s hs
      obtain ⟨z', z1', -, rfl⟩ := hN s' hs'
      exact congrArg pt (hC.inj z1 z1' (OnePoint.coe_injective e)))
    k3 k4 k5 k6 (N63_1Fin.subarc_trans k7 n2) (fun σ hσ hs => by
      obtain ⟨y, y1, y2, h⟩ := n4 σ hσ (Υ x₁).re (by rw [hs, hx₁, hyr]; rfl)
      exact ⟨y, ⟨y1, y2⟩, h⟩)
  exact ⟨y, y1, y2, u, u', u0, u1, u2, u3, fun s hs => hN _ (u5 s hs), u4⟩

/-- **`ContactStep`.** -/
theorem contactStep : ContactStep := contactStep_of N79_1Cov.coverHalf

end IGBlueprint.Lib.N79_1FedCon
