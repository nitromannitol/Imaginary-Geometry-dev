import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N28_2P7Land
import IGBlueprint.Lib.N29_6FinBank
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.N4_1BVReflect

/-!
# Node 28.2, piece P3: the landing chart read in the exterior chart

`side_angle_mono`: a holomorphic map of a disc around the origin which sends the upper half into the unit disc and the
diameter to the unit circle turns the diameter in the positive direction. `side_bank_angle`: a chart of a component of the
complement of a trace, with a flat piece of its boundary on the trace, is in the exterior chart a nondecreasing angle on
this flat piece.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N28_2P7
open IGBlueprint.Lib.N21_3 (puncDisc)

/-- **The diameter turns in the positive direction.** -/
theorem side_angle_mono {G : ℂ → ℂ} {δ a₀ : ℝ} (hδ : 0 < δ) (hG : DifferentiableOn ℂ G (ball 0 δ))
    (h1 : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → ‖G z‖ ≤ 1) (h2 : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → ‖G z‖ = 1)
    (h0 : G 0 = cis a₀) : ∃ ε > 0, ε ≤ δ ∧ ∃ θ : ℝ → ℝ, θ 0 = a₀ ∧ ContinuousOn θ (Ioo (-ε) ε) ∧
      MonotoneOn θ (Ioo (-ε) ε) ∧ ∀ x ∈ Ioo (-ε) ε, G x = cis (θ x) := by
  have hcis : cis a₀ ≠ 0 := Complex.exp_ne_zero _
  have hq0 : G 0 / cis a₀ = 1 := by rw [h0, div_self hcis]
  have hc : ContinuousAt (fun z => G z / cis a₀) 0 :=
    ((hG.differentiableAt (ball_mem_nhds 0 hδ)).continuousAt).div_const _
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), G z / cis a₀ ∈ Complex.slitPlane := by
    refine hc.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    show G 0 / cis a₀ ∈ _
    rw [hq0]; exact Complex.one_mem_slitPlane
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 hs
  set ε := min ε₀ δ with hε
  have he : 0 < ε := lt_min hε₀ hδ
  have hbδ : ball (0 : ℂ) ε ⊆ ball 0 δ := ball_subset_ball (min_le_right _ _)
  have hbs : ∀ z ∈ ball (0 : ℂ) ε, G z / cis a₀ ∈ Complex.slitPlane := fun z hz =>
    hb z (ball_subset_ball (min_le_left _ _) hz)
  let A : ℂ → ℂ := fun z => a₀ + -Complex.I * Complex.log (G z / cis a₀)
  have hA : DifferentiableOn ℂ A (ball 0 ε) :=
    (((hG.mono hbδ).div_const _).clog hbs |>.const_mul _).const_add _
  have hGA : ∀ z ∈ ball (0 : ℂ) ε, G z = Complex.exp (A z * Complex.I) := fun z hz => by
    have e1 : A z * Complex.I = a₀ * Complex.I + Complex.log (G z / cis a₀) := by
      show ((a₀ : ℂ) + -Complex.I * Complex.log (G z / cis a₀)) * Complex.I = _
      linear_combination (-Complex.log (G z / cis a₀)) * Complex.I_mul_I
    rw [e1, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hbs z hz))]
    show _ = cis a₀ * _
    rw [mul_div_cancel₀ _ hcis]
  have hnorm : ∀ z ∈ ball (0 : ℂ) ε, ‖G z‖ = Real.exp (-(A z).im) := fun z hz => by
    rw [hGA z hz, Complex.norm_exp]; simp
  have hreal : ∀ x ∈ Ioo (-ε) ε, ((x : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  have him : ∀ x ∈ Ioo (-ε) ε, (A x).im = 0 := fun x hx => by
    have h3 := hnorm x (hreal x hx)
    rw [h2 _ (hbδ (hreal x hx)) (Complex.ofReal_im x), eq_comm, Real.exp_eq_one_iff] at h3
    linarith
  have hd : ∀ x ∈ Ioo (-ε) ε, HasDerivAt (fun s : ℝ => (A s).re) (deriv A x).re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hA.differentiableAt (isOpen_ball.mem_nhds (hreal x hx))).hasDerivAt.comp_ofReal)
  have hpos : ∀ x ∈ Ioo (-ε) ε, 0 ≤ (deriv A x).re := fun x hx => by
    have hD : HasDerivAt A (deriv A x) ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hA.differentiableAt (isOpen_ball.mem_nhds (hreal x hx))).hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I (0 : ℝ) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add (x : ℂ)
    have h4 : HasDerivAt (fun s : ℝ => (A ((x : ℂ) + (s : ℂ) * Complex.I)).im) (deriv A x).re 0 := by
      have h5 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD.comp (0 : ℝ) h3)
      have h6 : Complex.imCLM (deriv A x * Complex.I) = (deriv A x).re := by simp
      rw [h6] at h5
      exact h5
    refine ge_of_tendsto h4.tendsto_slope_zero_right ?_
    have hc : Tendsto (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have := h3.continuousAt.tendsto
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually (isOpen_ball.mem_nhds (hreal x hx)), self_mem_nhdsWithin] with s hs hs0
    have hs0 : 0 < s := hs0
    have h6 := h1 _ (hbδ hs) (by simpa using hs0)
    rw [hnorm _ hs, Real.exp_le_one_iff] at h6
    rw [zero_add, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 hs0.le) ?_
    have h7 : (A ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0 := by simpa using him x hx
    rw [h7]; linarith
  refine ⟨ε, he, min_le_right _ _, fun x => (A x).re, ?_, fun x hx => (hd x hx).continuousAt.continuousWithinAt, ?_,
    fun x hx => ?_⟩
  · show ((a₀ : ℂ) + -Complex.I * Complex.log (G ((0 : ℝ) : ℂ) / cis a₀)).re = a₀
    rw [Complex.ofReal_zero, hq0, Complex.log_one]; simp
  · refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioo] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hx; rw [(hd x hx).deriv]; exact hpos x hx
  · rw [hGA x (hreal x hx)]
    unfold cis
    congr 2
    exact Complex.ext (by simp) (by simp [him x hx])

/-- **The flat piece in the exterior chart.** -/
theorem side_bank_angle {K : Set ℂ} (hK : Hull K) {χ : ℂ → ℂ} {r a₀ : ℝ} (hr : 0 < r) (hc : ContinuousOn χ (Kd r))
    (hd : DifferentiableOn ℂ χ H) (hin : ∀ z ∈ Kd r, 0 < z.im → χ z ∈ ext K) (hw : ∀ x : ℝ, |x| ≤ r → χ x ∈ K)
    (hu : ∀ ζ ∈ circle, mapOf K (pt ζ) = pt (χ 0) → ζ = cis a₀) :
    ∃ ε > 0, ε ≤ r ∧ ∃ θ : ℝ → ℝ, θ 0 = a₀ ∧ ContinuousOn θ (Ioo (-ε) ε) ∧
      MonotoneOn θ (Ioo (-ε) ε) ∧ ∀ x ∈ Ioo (-ε) ε, mapOf K (cpt (θ x)) = pt (χ x) := by
  have hKd : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → z ∈ Kd r := fun z hz hi =>
    ⟨(mem_ball_zero_iff.1 hz).le, hi.le⟩
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r → |x| ≤ r := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hx; exact hx.le
  have hKx : ∀ x : ℝ, |x| ≤ r → (x : ℂ) ∈ Kd r := fun x hx => Seat.real_mem hx
  have hnear : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r →
      ∀ᶠ z in 𝓝[QuantumZipper.H] (t : ℂ), z ∈ ball (0 : ℂ) r ∧ 0 < z.im := fun t ht => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht), self_mem_nhdsWithin] with z h1 h2
    exact ⟨h1, h2⟩
  have hχt : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) r → Tendsto χ (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (χ t)) := fun t ht =>
    (hc t (hKx t (hreal t ht))).tendsto.mono_left (nhdsWithin_le_iff.2
      ((hnear t ht).mono fun z hz => hKd z hz.1 hz.2))
  have hJ : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → J K (χ z) ∈ (puncDisc : Set ℂ) := fun z hz hi =>
    hK.J_mem (hin z (hKd z hz hi) hi)
  obtain ⟨G, hG, hGE, hG1⟩ := N4_1BVReflect.disk_extension_of_norm_limit (g := fun z => J K (χ z)) (x := 0) hr
    (by
      rw [Complex.ofReal_zero]
      exact hK.J_diff.comp (hd.mono inter_subset_right) fun z hz => hin z (hKd z hz.1 hz.2) hz.2)
    (by
      rw [Complex.ofReal_zero]
      exact fun z hz => (mem_punc.1 (hJ z hz.1 hz.2)).2)
    (by
      rw [Complex.ofReal_zero]
      intro t ht
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη, hnr⟩ := hK.J_near (show 1 - ε < 1 by linarith)
      filter_upwards [hnear t ht, (hχt t ht).eventually (ball_mem_nhds _ hη)] with z hz hz2
      have h1 := hnr (χ z) (hin z (hKd z hz.1 hz.2) hz.2) ⟨χ t, hw t (hreal t ht), hz2⟩
      have h2 := (mem_punc.1 (hJ z hz.1 hz.2)).1
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
  rw [Complex.ofReal_zero] at hG hGE hG1
  have hval : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) r → mapOf K (pt (G x)) = pt (χ x) := fun x hx => by
    have hx1 : ‖G x‖ = 1 := hG1 x hx (Complex.ofReal_im x)
    have hx0 : G x ≠ 0 := fun h => by rw [h, norm_zero] at hx1; exact zero_ne_one hx1
    rw [hK.mapOf_eq hx1.le hx0]
    congr 1
    have hev : ∀ᶠ z in 𝓝[QuantumZipper.H] (x : ℂ), G z = J K (χ z) :=
      (hnear x hx).mono fun z hz => hGE ⟨hz.1, hz.2⟩
    have h1 : Tendsto G (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝[closedBall 0 1 \ {0}] (G x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((hG.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · filter_upwards [hnear x hx, hev] with z hz he
        rw [he]
        have := mem_punc.1 (hJ z hz.1 hz.2)
        exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
    have h2 := (hK.F_cont (G x) ⟨mem_closedBall_zero_iff.2 hx1.le, hx0⟩).tendsto.comp h1
    have hne : NeBot (𝓝[QuantumZipper.H] (x : ℂ)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have : closure (QuantumZipper.H : Set ℂ) = {z | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]
      exact (Complex.ofReal_im x).ge
    refine tendsto_nhds_unique (h2.congr' ?_) (hχt x hx)
    filter_upwards [hnear x hx, hev] with z hz he
    show F K (G z) = χ z
    rw [he]; exact hK.F_J (hin z (hKd z hz.1 hz.2) hz.2)
  have hz0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by rw [Complex.ofReal_zero]; exact mem_ball_self hr
  have h0 : G 0 = cis a₀ := by
    have h1 := hval 0 hz0
    rw [Complex.ofReal_zero] at h1 hz0
    exact hu _ (mem_sphere_zero_iff_norm.2 (hG1 0 hz0 rfl)) h1
  obtain ⟨ε, hε, hεr, θ, t1, t2, t3, t4⟩ := side_angle_mono hr hG
    (fun z hz hi => by rw [hGE ⟨hz, hi⟩]; exact (mem_punc.1 (hJ z hz hi)).1.le) hG1 h0
  refine ⟨ε, hε, hεr, θ, t1, t2, t3, fun x hx => ?_⟩
  show mapOf K (pt (cis (θ x))) = _
  rw [← t4 x hx]
  refine hval x ?_
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hx.1], hx.2.trans_le hεr⟩

end IGBlueprint.Lib.N28_2P3
