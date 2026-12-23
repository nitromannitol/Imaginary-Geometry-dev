import IGBlueprint.Lib.N78_1GapZero
import IGBlueprint.Lib.N27_1WallGap

/-! The near landing of a flow ray at its own wall, with the integer of the landing (78.1, GapZero). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric
attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

theorem lam_ne {q : ℝ} (hk : flowing q) : lam q ≠ 0 := by
  unfold lam
  have h : 0 < Real.sqrt q := Real.sqrt_pos.2 hk.1
  exact (div_pos Real.pi_pos h).ne'

theorem wall_near_gap (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 4) (c : ℝ) (hc : c = lam q ∨ c = -lam q) :
    0 < maximal (Seed.flow q 0 0) (around hWin Complex.I) (fun _ => c)
      {x | (∃ y : ℝ, |y - Complex.I.re| < Complex.I.im ∧ Ray.lands hWin Complex.I x.1 (realPt y) ∧
        let α := Ray.limitPath hWin Complex.I x.1
        α.start = pt Complex.I ∧ α.finish = pt (y : ℂ) ∧
          α.openTrace ⊆ pt '' (H ∩ Metric.ball (Complex.I.re : ℂ) (5 / 2 * Complex.I.im)) ∧
          ∃ σ ∈ Ioo (0:ℝ) 1, InjOn α.run (Icc σ 1) ∧
            Disjoint (α.run '' Ico 0 σ) (α.run '' Icc σ 1)) ∧
        LandIdx Complex.I x.1 (if c = lam q then 1 else 0)} := by
  have hk : flowing q := ⟨hq.1, hq.2⟩
  obtain ⟨e, he⟩ : ∃ e : Side, e.sign * lam q = c := by
    rcases hc with rfl | rfl
    · exact ⟨.right, one_mul _⟩
    · exact ⟨.left, neg_one_mul _⟩
  have htrial := (IGBlueprint.n27_1 q hk).1 e (Ioo (-1) 1) isOpen_Ioo ⟨by norm_num, by norm_num⟩
  unfold WallTrial at htrial
  beta_reduce at htrial
  rw [he] at htrial
  obtain ⟨B, -, hB, hBpos⟩ := htrial
  have h23 : N27_1.H23 := IGBlueprint.n23_1
  have hp := N27_1.flow_good' hk
  have hU := N27_1.properData_aroundI c
  have hex := N27_1.exhausts_exhauster N30_2Fin.h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := N27_1.maximal_spec N30_2Fin.h22 hp hU
  have hgeo := N27_1.SimpleLink.ae_geometricTo_of_exitLaws hlaw fun i =>
    N27_1.exitJoint_spec N30_2Fin.h22 hp hU (hex.1 i).1
  have hsl := N27_1.FreshLift.ae_simpleLift_stages N30_2Fin.h22 h23 hp
    (show (Seed.flow q 0 0).q < 4 from hk.2) hU
  refine lt_of_lt_of_le hBpos (measure_mono_ae ?_)
  filter_upwards [hcons, hgeo, hsl, fine_ae q hk (fun _ => c) hU hex] with y hc' hg hs hfy hyB
  obtain ⟨hR, ⟨s, hf⟩, x, hx, -, hl, hw⟩ := hB hyB
  have hgap : LandIdx Complex.I y.1 (if c = lam q then 1 else 0) := by
    have hj : (if c = lam q then (1:ℤ) else 0) = e.select (0:ℤ) 1 := by
      have h0 : lam q ≠ 0 := lam_ne hk
      cases e
      · have hc' : c = -lam q := he.symm.trans (neg_one_mul _)
        rw [if_neg fun h => h0 (by linarith [hc'.symm.trans h])]
        rfl
      · have hc' : c = lam q := he.symm.trans (one_mul _)
        rw [if_pos hc']
        rfl
    rw [← he] at hw
    have ht := (N27_1.ray_wallGap_iff hk hWin Complex.I y.1 x e).1 hw
    intro y' hl'
    have hne : ({t | Ray.live (around hWin Complex.I) y.1 t} : Set ℝ).Nonempty := hfy.use.1.2.1
    have := late_nb hfy.use.1.1 hne
    have e' : y' = x := by
      have h := tendsto_nhds_unique (pos_tendsto Complex.I_im hfy.use hl')
        (pos_tendsto Complex.I_im hfy.use hl)
      exact_mod_cast h
    rw [e', hj]
    exact ht
  have hin : ∀ t, Ray.live (around hWin Complex.I) y.1 t →
      Ray.atPoint hWin Complex.I y.1 t ∈ H ∩ Metric.ball 0 (5 / 2) := by
    intro t ht
    obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hex hc'
    have h1 := N27_1.FreshClear.atPoint_mem hex hc' hg ht
    have h2 := N27_1.FreshClear.norm_lt_of_rangeAt hmono hstep hg hR ht
    have h3 := N27_1.mem_aroundI.1 h1
    simp at h3
    refine ⟨show 0 < (Ray.atPoint hWin Complex.I y.1 t).im by linarith, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hI : Complex.I ∈ H := show (0:ℝ) < Complex.I.im by simp
  refine ⟨⟨x, ?_, hl, ?_⟩, hgap⟩
  · rw [Complex.I_re, Complex.I_im, sub_zero, abs_lt]
    exact hx
  · have h := near_limit (S := H ∩ Metric.ball 0 (5 / 2)) hI hex hc' hg hs hl hf inter_subset_left hin
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_zero, mul_one]
    exact h

end IGBlueprint.Lib.N78_1
