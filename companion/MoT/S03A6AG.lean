import MoT.S03A6AE
import MoT.S03A6AF

/-!
# 3.A6a, part G: points of the domain off the real line, and points of the edge
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A6A

open MoT.Anc MoT.S03A1B MoT.S03F1 MoT.S03A5

variable {U : Window} {γ p : ℝ} {μ : Measure (Fld U)} {g : ℂ → ℂ → ℝ}

variable (hg : Cts U g) (hμ : IsGauss U (lk 1 g) μ id) (hl : ∀ᵐ h ∂μ, QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h))
include hg hμ hl

/-- **A point of the domain off the real line.** -/
theorem near_inner (h0 : 0 < p) (h1 : p < 1) {z₀ : ℂ} (hz : z₀ ∈ points U) (him : z₀.im ≠ 0) :
    ∃ t ∈ 𝓝 z₀, ∃ b < ⊤, Maj γ p μ t b := by
  obtain ⟨δ, hδ, hU⟩ := Metric.isOpen_iff.1 (isOpen_points U) z₀ hz
  have hy : 0 < |z₀.im| := abs_pos.2 him
  set r := min δ |z₀.im| / 4 with hr
  have hr0 : 0 < r := by positivity
  have r1 : 4 * r ≤ δ := by rw [hr]; linarith [min_le_left δ |z₀.im|]
  have r2 : 4 * r ≤ |z₀.im| := by rw [hr]; linarith [min_le_right δ |z₀.im|]
  have e : Real.exp (-(-Real.log r)) = r := by rw [neg_neg, Real.exp_log hr0]
  have hsub : Metric.closedBall z₀ (2 * r) ⊆ points U := (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨M, hM, hb⟩ := bdd2 (A := points U) hg (isCompact_closedBall z₀ (2 * r)) hsub
  have hB : Box U g z₀ (-Real.log r) (|Real.log 1| + |Real.log ((2 * ‖z₀‖ + 4 * r) / r)| + M) := by
    refine box_of one_pos hM (by rwa [e]) (by rwa [e]) ?_
    rw [e]
    intro z hz w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hz hw
    constructor
    · have a1 := (Complex.abs_im_le_norm _).trans hz
      have a2 := (Complex.abs_im_le_norm _).trans hw
      have a3 := Complex.abs_im_le_norm (z - star w)
      have e3 : (z - star w).im = z.im + w.im := by simp
      rw [e3] at a3
      rw [Complex.sub_im] at a1 a2
      have a4 : |2 * z₀.im| = 2 * |z₀.im| := by rw [abs_mul, abs_two]
      have a5 : |2 * z₀.im| ≤ |z.im + w.im| + (|z.im - z₀.im| + |w.im - z₀.im|) := by
        have := abs_sub (z.im + w.im) ((z.im - z₀.im) + (w.im - z₀.im))
        rw [show z.im + w.im - ((z.im - z₀.im) + (w.im - z₀.im)) = 2 * z₀.im by ring] at this
        linarith [abs_add_le (z.im - z₀.im) (w.im - z₀.im)]
      linarith
    · rw [div_mul_cancel₀ _ hr0.ne']
      have a1 := norm_sub_le z (star w)
      rw [norm_star] at a1
      have a2 := norm_add_le (z - z₀) z₀
      have a3 := norm_add_le (w - z₀) z₀
      rw [sub_add_cancel] at a2 a3
      linarith
  obtain ⟨C, hC, H⟩ := box_lim (γ := γ) h0 h1 (|Real.log 1| + |Real.log ((2 * ‖z₀‖ + 4 * r) / r)| + M)
  obtain ⟨F, f1, f2, f3⟩ := H U g μ hg hμ hl z₀ _ hB
  exact ⟨_, Metric.ball_mem_nhds z₀ (Real.exp_pos _), _, ENNReal.ofReal_lt_top, F, f1, f2, f3⟩

/-- **A point of the edge.** -/
theorem near_edge (h0 : 0 < p) (h1 : p < 1) (hf : 1 < fexp γ p) {J : Set ℝ} (hJ : FlatEdge U J) (hg' : Cont2 g (points U ∪ onLine J)) {x : ℝ}
    (hx : x ∈ J) : ∃ t ∈ 𝓝 (x : ℂ), ∃ b < ⊤, Maj γ p μ t b := by
  obtain ⟨δ, hδ, M, c, hB, hc⟩ := edge_boxes hJ hg' hx
  exact ⟨_, Metric.ball_mem_nhds _ hδ, sum_boxes hg hμ hl h0 h1 hf hδ hB hc⟩

end MoT.S03A6A
