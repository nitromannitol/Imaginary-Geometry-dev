import IGBlueprint.Lib.N34_5FinSamLvl
import InteractingSLE.Foundations.Complex.Kernel

/-!
# Node 34.5, step `RadStep`: normalized charts

`Nm S f`: `f` is the normalized conformal map of the unit disk onto `S`.
* `Nm.chart`: it is a normalized disk chart at the level `-log |f'(0)|`.
* `chart_mono`: a smaller domain has a larger level; domains in each other with one level are equal (Schwarz).
* `level_far`, `level_near`: the level of a large domain is low, the level of a domain with a boundary point near the origin is high.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexOrder
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper.CA.Koebe (koebeCovConst)

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint

/-- The normalized conformal map onto a domain. -/
def Nm (S : Set ℂ) (f : ℂ → ℂ) : Prop := IsConformalBijection f (ball 0 1) S ∧ f 0 = 0 ∧ 0 < deriv f 0

variable {U V : Window} {s t R : ℝ} {F G : SphereMap} {f : ℂ → ℂ}

theorem Nm.pos {S : Set ℂ} (h : Nm S f) : 0 < ‖deriv f 0‖ := norm_pos_iff.2 h.2.2.ne'

theorem Nm.chart (h : Nm (points U) f) : normalizedDisk U (-Real.log ‖deriv f 0‖) (atInfinity f) := by
  have hc : IsConnected (points U) := by
    rw [← h.1.2.image_eq]
    exact (((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)).image _ h.1.1.continuousOn
  have hf : localCoord (atInfinity f) = f := rfl
  refine ⟨⟨⟨OnePoint.isOpenMap_coe _ isOpen_ball, ?_⟩, ⟨OnePoint.isOpenMap_coe _ U.isOpen, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ OnePoint.continuous_coe.continuousOn
  · exact hc.image _ OnePoint.continuous_coe.continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, h.1.2.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact congrArg pt (h.1.2.injOn hz hw (OnePoint.coe_injective e))
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h.1.2.surjOn hw
    exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ((OnePoint.isOpenEmbedding_coe.continuousAt_iff (f := pt) (g := atInfinity f)).1 ?_)
    exact OnePoint.continuous_coe.continuousAt.comp (h.1.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
  · rintro z ⟨w, hw, e⟩ -
    rw [hf, ← OnePoint.coe_injective e]
    exact h.1.1.differentiableAt (isOpen_ball.mem_nhds hw)
  · exact congrArg pt h.2.1
  · rw [hf, neg_neg, Real.exp_log h.pos]
    exact Complex.eq_coe_norm_of_nonneg h.2.2.le

theorem exists_nm {S : Set ℂ} (h1 : IsOpen S) (h2 : IsConnected S) (h3 : IsSimplyConnected S) (h4 : S ≠ univ) (h5 : (0 : ℂ) ∈ S) :
    ∃ f, Nm S f := by
  obtain ⟨f, h6, h7, h8⟩ := InteractingSLE.exists_isConformalBijection_ball_onto h1 h2 h3 h4 h5
  exact ⟨f, h6, h7, h8⟩

/-- **A smaller domain has a larger level**, and the levels are equal only for equal domains. -/
theorem chart_mono (h' : normalizedDisk U s F) (h : normalizedDisk V t G) (hUV : points V ⊆ points U) :
    s ≤ t ∧ (s = t → points U ⊆ points V) := by
  obtain ⟨u, hd, -, hu⟩ := N30_1FinKoebe.bdry_chart h'.1 (chart_diff h) (chart_inj h)
    fun z hz => mem_image_of_mem pt (hUV (chart_val h hz).1)
  have h0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hn : D ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hm : MapsTo u D D := fun z hz => mem_ball_zero_iff.2 (hu z hz).1
  have u0 : u 0 = 0 := by
    refine OnePoint.coe_injective (h'.1.2.2.1.injOn (mem_image_of_mem pt (hm h0)) (mem_image_of_mem pt h0) ?_)
    rw [(hu 0 h0).2, ← (chart_val h h0).2, h.2.1]
    exact h'.2.1.symm
  have he : ∀ z ∈ D, localCoord F (u z) = localCoord G z := fun z hz => by
    show value (F (pt (u z))) = localCoord G z
    rw [(hu z hz).2]; rfl
  have h1 : localCoord F ∘ u =ᶠ[𝓝 0] localCoord G := by filter_upwards [hn] with z hz using he z hz
  have h2 : HasDerivAt u (deriv u 0) 0 := (hd.differentiableAt hn).hasDerivAt
  have h3 : HasDerivAt (localCoord F) (Real.exp (-s) : ℂ) (u 0) := by
    rw [u0, ← h'.2.2]
    exact ((chart_diff h').differentiableAt hn).hasDerivAt
  have h4 : (Real.exp (-s) : ℂ) * deriv u 0 = (Real.exp (-t) : ℂ) := by
    rw [← (h3.comp 0 h2).deriv, h1.deriv_eq, h.2.2]
  have hm' : MapsTo u (ball 0 1) (closedBall (u 0) 1) := by rw [u0]; exact fun z hz => ball_subset_closedBall (hm hz)
  have h5 : ‖deriv u 0‖ ≤ 1 := by
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (f := u) (c := 0) (R₁ := 1) (R₂ := 1) hd hm' one_pos
    simpa using this
  refine ⟨?_, fun hst w hw => ?_⟩
  · have h6 := congrArg norm h4
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _)] at h6
    have h7 : Real.exp (-t) ≤ Real.exp (-s) := by
      rw [← h6]; exact mul_le_of_le_one_right (Real.exp_pos _).le h5
    linarith [Real.exp_le_exp.1 h7]
  · have h6 : deriv u 0 = 1 := by
      rw [hst] at h4
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (h4.trans (mul_one _).symm)
    have h7 := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div (f := u) (c := 0) (z₀ := 0) (R₁ := 1) (R₂ := 1) hd hm'
      (mem_ball_self one_pos) (by rw [dslope_same, h6]; simp)
    obtain ⟨_, ⟨z, hz, rfl⟩, h8⟩ := h'.1.2.2.1.surjOn (mem_image_of_mem pt hw)
    have h9 : u z = z := by
      have := h7 hz
      simpa [u0, h6] using this
    have h10 : pt w = pt (localCoord G z) := by rw [← h8, ← (hu z hz).2, h9]
    rw [OnePoint.coe_injective h10]
    exact (chart_val h hz).1

theorem Nm.level_eq (h' : Nm (points U) f) {g : ℂ → ℂ} (h : Nm (points V) g) (hUV : points V ⊆ points U)
    (e : -Real.log ‖deriv f 0‖ = -Real.log ‖deriv g 0‖) : points U = points V :=
  Subset.antisymm ((chart_mono h'.chart h.chart hUV).2 e) hUV

/-- The level of a domain which contains a large disk. -/
theorem Nm.level_far {S : Set ℂ} (h : Nm S f) (hS : S ≠ univ) (hR : 0 < R) (hb : ball 0 R ⊆ S) :
    -Real.log ‖deriv f 0‖ ≤ -Real.log R := by
  have h1 := InteractingSLE.infDist_compl_image_le h.1.1 h.1.2.injOn (mem_ball_self one_pos)
  rw [h.1.2.image_eq, h.2.1, norm_zero] at h1
  have h2 : R ≤ infDist (0 : ℂ) Sᶜ := (le_infDist (nonempty_compl.2 hS)).2 fun y hy => by
    by_contra h3
    exact hy (hb (mem_ball'.2 (not_le.1 h3)))
  have h3 : R ≤ ‖deriv f 0‖ := by linarith
  linarith [Real.log_le_log hR h3]

/-- The level of a domain which misses a point near the origin. -/
theorem Nm.level_near {S : Set ℂ} (h : Nm S f) {w : ℂ} (hw : w ∉ S) : koebeCovConst * ‖deriv f 0‖ ≤ ‖w‖ := by
  have h1 := InteractingSLE.koebe_mul_le_infDist_compl_image h.1.1 h.1.2.injOn (mem_ball_self one_pos)
  rw [h.1.2.image_eq, h.2.1, norm_zero, sub_zero, mul_one] at h1
  refine h1.trans ((infDist_le_dist_of_mem hw).trans (le_of_eq ?_))
  rw [dist_zero_left]

end IGBlueprint.Lib.N34_5Fin
