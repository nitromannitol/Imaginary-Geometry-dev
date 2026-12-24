import IGBlueprint.Lib.N78_MyqDet
import IGBlueprint.Lib.N78_MynZip
import IGBlueprint.Lib.N78_Myp

/-!
# Node 78.1, `HeadWordStep`: the argument of the head on the wall

`arg_free`: beyond the mark of the head the argument of the derivative of the head chart tends to 0. The chart is real there up to infinity, so on the whole ray the argument is
near one multiple of the full turn, and at infinity it is 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mxw IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N14_1FinTrcFwd (img)
open IGBlueprint.Lib.N37_4Fin (Edge)

attribute [-instance] IGBlueprint.curveTopology

/-- A lift which tends to 0 at infinity tends to 0 on every free ray. -/
theorem ray_zero {f : ℂ → ℂ} {a : ℂ → ℝ} (ha : Lift H f a) (la : Tendsto a (cocompact ℂ ⊓ 𝓟 H) (𝓝 0)) {σ : Side} {m : ℝ}
    (hE : Edge f {x : ℝ | σ.sign * m < σ.sign * x}) {x : ℝ} (hx : σ.sign * m < σ.sign * x) : Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨ω, o1, o2, o3⟩ := hE.exists_turn ⟨x, hx⟩
  obtain ⟨k, hk⟩ := N78_Mua.lift_sub_const (τ := ω) (τ' := a) ⟨o1, o2⟩ ha
  -- a far point of the ray
  have h1 : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 H, |a z| < 1 := by
    have := la (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [this] with z hz
    have hz : a z ∈ ball (0 : ℝ) 1 := hz
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hz
  rw [← Metric.cobounded_eq_cocompact, eventually_inf_principal] at h1
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h1
  obtain ⟨x', hx1, hx2⟩ : ∃ x' : ℝ, σ.sign * m < σ.sign * x' ∧ R < |x'| := by
    have hs : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
    refine ⟨σ.sign * (max |m| |R| + 1), ?_, ?_⟩
    · rw [← mul_assoc, hs, one_mul]
      have : σ.sign * m ≤ |m| := by cases σ <;> simp only [Side.sign] <;> [linarith [neg_abs_le m]; linarith [le_abs_self m]]
      linarith [le_max_left |m| |R|]
    · have : |σ.sign| = 1 := by cases σ <;> simp [Side.sign]
      rw [abs_mul, this, one_mul, abs_of_nonneg (by positivity)]
      linarith [le_max_right |m| |R|, le_abs_self R]
  have hnb := N37_4Fin.Lfa.neBot_real x'
  have h2 : ∀ᶠ z in 𝓝[H] (x' : ℂ), |a z| < 1 := by
    have h3 : (closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (x' : ℂ) := isClosed_closedBall.isOpen_compl.mem_nhds (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, not_le]; exact hx2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with z hz hzH using hR hz hzH
  have h4 : ∀ᶠ z in 𝓝[H] (x' : ℂ), |ω z| < 1 := by
    filter_upwards [o3 x' hx1 (Metric.ball_mem_nhds 0 one_pos)] with z hz
    have hz : ω z ∈ ball (0 : ℝ) 1 := hz
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hz
  obtain ⟨z, ⟨h5, h6⟩, hzH⟩ := ((h2.and h4).and self_mem_nhdsWithin).exists
  have h7 := hk z hzH
  have hk0 : k = 0 := by
    by_contra hne
    have h8 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h9 : |(k : ℝ)| * (2 * π) < 2 := by
      have e : (k : ℝ) * (2 * π) = ω z - a z ∨ (k : ℝ) * (2 * π) = a z - ω z := by
        first
          | exact Or.inl (by linarith)
          | exact Or.inr (by linarith)
      have h10 : |(k : ℝ) * (2 * π)| < 2 := by
        rcases abs_lt.1 h5 with ⟨u1, u2⟩
        rcases abs_lt.1 h6 with ⟨v1, v2⟩
        rcases e with e | e <;> rw [e, abs_lt] <;> constructor <;> linarith
      rwa [abs_mul, abs_of_pos (show (0:ℝ) < 2 * π by positivity)] at h10
    nlinarith [Real.pi_gt_three]
  refine (o3 x hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := hk z hz
  rw [hk0] at this
  simpa using this.symm

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- **Beyond the mark of the head the argument vanishes.** -/
theorem arg_free (h : N78_Myq.Cut w a t) (hG : a ∈ GoodSt) (S : PrefixStop) {σ : Side} {x : ℝ} (hx : σ.sign * img a t σ 0 < σ.sign * x) :
    Tendsto (headArg (some S) (a.segment t)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  obtain ⟨U, hU, hch⟩ := segChart_chord hG h.pos
  have hUh : U ⊆ half := fun q hq => (IGBlueprint.Lib.N78_Myp.comp_sub hU hq).1
  obtain ⟨d, i, m, p⟩ := N78_Myp.chart_facts hUh hch.1
  obtain ⟨h1, h2⟩ := h.arg S
  refine ray_zero (f := localCoord (segChart (a.segment t))) h1 ?_ (σ := σ) (m := img a t σ 0) ⟨?_, ?_, d, i, m, fun y hy => ?_⟩ hx
  · refine (N78_Myq.log_lim h.live.driver_cont h.live.driver_zero t).congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using (h2 hz).symm
  · exact isOpen_lt continuous_const (by fun_prop)
  · refine ⟨fun u hu v hv s hs => ?_⟩
    simp only [mem_ofPred_eq] at hu hv ⊢
    cases σ <;> simp only [Side.sign] at hu hv ⊢ <;> linarith [hs.1, hs.2]
  · obtain ⟨u, -, e⟩ := N78_Myn.zip_out hG h.pos hy
    have e : segChart (a.segment t) (realPt y) = pt (u : ℂ) := (h.chart (N9_8.realPt_mem_closure_half y)).trans e
    have hc : Tendsto (fun z : ℂ => segChart (a.segment t) (pt z)) (𝓝[H] (y : ℂ)) (𝓝 (pt (u : ℂ))) := by
      rw [← e]
      refine (hch.1.2 _ (N9_8.realPt_mem_closure_half y)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩
    have hc' : Tendsto (localCoord (segChart (a.segment t))) (𝓝[H] (y : ℂ)) (𝓝 (u : ℂ)) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (hc.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz using (p z hz).symm
    have := (Complex.continuous_im.tendsto _).comp hc'
    rwa [Complex.ofReal_im] at this

end IGBlueprint.Lib.N78_Mzb
