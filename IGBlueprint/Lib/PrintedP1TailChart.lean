import IGBlueprint.Lib.PrintedP1SameLemma
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N8_2ArcFarChart

/-! The disc chart of one old time near a circle point, as a map of a half disc: it lies in the
exterior at the old time, its image stays near one point of the plane, and for every later time the
whole image is in the exterior or outside it. -/

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal
namespace IGBlueprint.PrintedIV.Tail
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3

variable {e : PlaneRay}

/-- The upper half disc about zero. -/
def halfBall (d : ℝ) : Set ℂ := ball (0 : ℂ) d ∩ QuantumZipper.H

/-- The chart of time `s` in the coordinate `θ + v` of the upper half plane. -/
noncomputable def tchart (e : PlaneRay) (s θ : ℝ) (v : ℂ) : ℂ :=
  chart (e.inv s) (Complex.exp (Complex.I * ((θ : ℂ) + v)))

theorem isOpen_halfBall (d : ℝ) : IsOpen (halfBall d) :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

theorem convex_halfBall (d : ℝ) : Convex ℝ (halfBall d) :=
  (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

theorem halfBall_mono {d d' : ℝ} (h : d ≤ d') : halfBall d ⊆ halfBall d' := fun _ hv =>
  ⟨ball_subset_ball h hv.1, hv.2⟩

theorem norm_exp_chartArg (θ : ℝ) (v : ℂ) :
    ‖Complex.exp (Complex.I * ((θ : ℂ) + v))‖ = Real.exp (-v.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem chartArg_mem {θ : ℝ} {v : ℂ} (hv : 0 < v.im) :
    Complex.exp (Complex.I * ((θ : ℂ) + v)) ∈ (puncDisc : Set ℂ) := by
  refine ⟨?_, Complex.exp_ne_zero _⟩
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_exp_chartArg, Real.exp_lt_one_iff]
  linarith

variable {s θ : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
include hf

theorem tchart_mem {v : ℂ} (hv : 0 < v.im) : tchart e s θ v ∈ e.exterior s :=
  chart_mem_exterior hf (chartArg_mem hv)

theorem jCoord_tchart {v : ℂ} (hv : 0 < v.im) :
    e.jCoord s (tchart e s θ v) = Complex.exp (Complex.I * ((θ : ℂ) + v)) :=
  jCoord_chart hf (chartArg_mem hv)

theorem differentiableAt_tchart {v : ℂ} (hv : 0 < v.im) :
    DifferentiableAt ℂ (tchart e s θ) v := by
  have h1 := (isConformalBijection_chart hf).1
  have h2 : DifferentiableAt ℂ (chart (e.inv s)) (Complex.exp (Complex.I * ((θ : ℂ) + v))) :=
    (h1 _ (chartArg_mem hv)).differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (chartArg_mem hv))
  have h3 : DifferentiableAt ℂ (fun v : ℂ => Complex.exp (Complex.I * ((θ : ℂ) + v))) v := by
    fun_prop
  exact h2.comp v h3

theorem injOn_tchart {d : ℝ} (hd : d ≤ π) : InjOn (tchart e s θ) (halfBall d) := by
  intro v hv w hw h
  have h1 := congrArg (e.jCoord s) h
  rw [jCoord_tchart hf hv.2, jCoord_tchart hf hw.2] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : v = w + (n : ℂ) * (2 * π) := by
    have h3 : Complex.I * v = Complex.I * (w + (n : ℂ) * (2 * π)) := by
      linear_combination hn
    exact mul_left_cancel₀ Complex.I_ne_zero h3
  have h3 : v.re - w.re = (n : ℝ) * (2 * π) := by
    have := congrArg Complex.re h2
    simp [Complex.mul_re] at this
    linarith
  have h4 : |v.re - w.re| < 2 * π := by
    have a := (abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv.1)
    have b := (abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.1)
    calc |v.re - w.re| ≤ |v.re| + |w.re| := abs_sub _ _
      _ < 2 * π := by linarith
  have hn0 : n = 0 := by
    rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at h4
    have h5 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
    have h6 : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 h6
  rw [h2, hn0]
  simp

/-- The boundary values of the chart at the flat side are points of the old trace. -/
theorem tchart_boundary (hK : IsClosed (pt '' e.trace s)) :
    ∃ b : ℝ → ℂ, Continuous b ∧ (∀ x, b x ∈ e.trace s) ∧
      (∀ x : ℝ, e.inv s (cpt (θ + x)) = pt (b x)) ∧
      ∀ x : ℝ, Tendsto (tchart e s θ) (𝓝[{v : ℂ | 0 ≤ v.im}] (x : ℂ)) (𝓝 (b x)) := by
  have hU : IsComp (pt '' e.trace s)ᶜ (e.domain s) :=
    ⟨pole, fun ⟨_, _, h0⟩ => OnePoint.coe_ne_infty _ h0, rfl⟩
  have hbv : ∀ x : ℝ, ∃ z ∈ e.trace s, e.inv s (cpt (θ + x)) = pt z := by
    intro x
    have hc : cis (θ + x) ∈ circle := by
      rw [circle, mem_sphere_zero_iff_norm]
      exact Complex.norm_exp_ofReal_mul_I _
    obtain ⟨z, hz, h⟩ := ArcNonconstancy.mapsTo_of_isComp hK hU hf.1 (mem_image_of_mem pt hc)
    exact ⟨z, hz, h.symm⟩
  choose b hb hbe using hbv
  have hcl : ∀ v : ℂ, 0 ≤ v.im → pt (Complex.exp (Complex.I * ((θ : ℂ) + v))) ∈ closure disc := by
    intro v hv
    refine ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt ?_)
    rw [mem_closedBall_zero_iff, norm_exp_chartArg, Real.exp_le_one_iff]
    linarith
  have hcis : ∀ x : ℝ, Complex.exp (Complex.I * ((θ : ℂ) + x)) = cis (θ + x) := by
    intro x
    unfold cis
    push_cast
    rw [mul_comm]
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hlim : ∀ x : ℝ, Tendsto (tchart e s θ) (𝓝[{v : ℂ | 0 ≤ v.im}] (x : ℂ)) (𝓝 (b x)) := by
    intro x
    have h1 : Tendsto (fun v : ℂ => pt (Complex.exp (Complex.I * ((θ : ℂ) + v))))
        (𝓝[{v : ℂ | 0 ≤ v.im}] (x : ℂ)) (𝓝[closure disc] (cpt (θ + x))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Continuous (fun v : ℂ => pt (Complex.exp (Complex.I * ((θ : ℂ) + v)))) :=
          hpt.comp (by fun_prop)
        have h3 := (h2.tendsto (x : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := {v : ℂ | 0 ≤ v.im}))
        rw [hcis] at h3
        exact h3
      · filter_upwards [self_mem_nhdsWithin] with v hv using hcl v hv
    have h4 : cpt (θ + x) ∈ closure disc := by
      have := hcl (x : ℂ) (by simp)
      rwa [hcis] at this
    have h5 := (hf.1.2 _ h4).tendsto.comp h1
    rw [hbe x] at h5
    have h6 : ContinuousAt value (pt (b x)) := by
      rw [ContinuousAt, pt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
      exact tendsto_id
    exact (h6.tendsto.comp h5)
  refine ⟨b, ?_, hb, hbe, hlim⟩
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : ContinuousOn (fun y : ℝ => e.inv s (cpt (θ + y))) univ := by
    refine hf.1.2.comp_continuous (hpt.comp ?_) (fun y => ?_) |>.continuousOn
    · unfold cis
      fun_prop
    · have := hcl (y : ℂ) (by simp)
      rwa [hcis] at this
  have h2 : Continuous (fun y : ℝ => e.inv s (cpt (θ + y))) := continuousOn_univ.1 h1
  have h3 : Tendsto (fun y : ℝ => pt (b y)) (𝓝 x) (𝓝 (pt (b x))) := by
    have h4 := h2.tendsto x
    simp only [hbe] at h4
    exact h4
  have h5 : ContinuousAt value (pt (b x)) := by
    rw [ContinuousAt, pt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
    exact tendsto_id
  exact h5.tendsto.comp h3

omit hf in
/-- A connected set which avoids the trace of a later time is in the exterior or misses it. -/
theorem exterior_dichotomy {u : ℝ} {A : Set ℂ} (hA : IsPreconnected A)
    (hav : ∀ z ∈ A, z ∉ e.trace u) {z : ℂ} (hz : z ∈ A) (hze : z ∈ e.exterior u) :
    A ⊆ e.exterior u := by
  intro y hy
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : pt '' A ⊆ (pt '' e.trace u)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
    exact hav a ha (pt_injective h ▸ ha')
  have h2 : IsPreconnected (pt '' A) := hA.image _ hpt.continuousOn
  have h3 := h2.subset_connectedComponentIn (mem_image_of_mem pt hz) h1
  have h4 : pt z ∈ connectedComponentIn (pt '' e.trace u)ᶜ pole := hze
  rw [← connectedComponentIn_eq h4] at h3
  exact h3 (mem_image_of_mem pt hy)

end IGBlueprint.PrintedIV.Tail
