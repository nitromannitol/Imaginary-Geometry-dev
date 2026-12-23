import IGBlueprint.Lib.N9_3FinSide

/-!
# Node 10.6, part G: the side derivative is bounded below

`sideD_ge`: `sideD c x ≥ 1 / 48` at a point `x ≠ 0` off a simple half-plane chord (Schwarz
reflection and Koebe for the chart of the incident pocket at its base point).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N10_6Fin

open IGBlueprint IGBlueprint.Lib.N6_6Region
open N9_8 (ispec)

variable {c : Curve} {x : ℝ}

/-- **The side derivative is bounded below.** -/
theorem sideD_ge (hs : c.Simple) (hc : halfChord c) (hx : realPt x ∉ c.trace) :
    1 / 48 ≤ sideD c x := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 (x := x) hx
  obtain ⟨d, hd, hd1, hd2⟩ := N6_6.realDerivatives hp.1 (N6_5Fin.sign_mem _) hp.2.2.1
  have hsd : sideD c x = |x| / d := by
    rw [N6_6.sideD_eq hp, N6_6.realInv_at hp, hd2.deriv, abs_div, abs_mul, N6_5Fin.abs_sign, div_one,
      abs_inv, abs_of_pos hd, div_eq_mul_inv]
  set σ := p.side.sign with hσ
  have hσa : |σ| = 1 := N6_5Fin.abs_sign _
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_self, abs_mul, hσa, one_mul]
  have hcb := N17_2Chart.conformal (N6_4Fin.pole_dom hp.1) hp.1.2.2.2.2.1
  have hchartpt := fun {z : ℂ} (hz : 0 < z.im) =>
    N17_2Chart.chart_pt (N6_4Fin.pole_dom hp.1) hp.1.2.2.2.2.1 hz
  -- the values on the closed half ball
  have hreal : ∀ z ∈ ball (σ : ℂ) 1, z.im = 0 →
      ∃ t : ℝ, t ≠ 0 ∧ p.chart (pt z) = realPt t := by
    intro z hz hz0
    have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
    have hray : z.re ∈ p.side.ray := by
      rw [mem_ball, dist_eq_norm, hzr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
      show 0 < σ * z.re
      have h1 : |σ * z.re - 1| < 1 := by
        have : σ * z.re - 1 = σ * (z.re - σ) := by rw [mul_sub, hσ2]
        rw [this, abs_mul, hσa, one_mul]
        simpa using hz
      linarith [(abs_lt.1 h1).1]
    have hb : p.chart (realPt z.re) ∈ p.base := mem_image_of_mem _ ⟨z.re, hray, rfl⟩
    obtain ⟨t, ht, hte⟩ := hp.1.2.2.2.2.2.1 hb
    refine ⟨t, ?_, ?_⟩
    · rintro rfl
      have : 0 < p.side.sign * 0 := ht
      simp at this
    · rw [hzr]; exact hte.symm
  have hup : ∀ z ∈ QuantumZipper.H, 0 < (localCoord p.chart z).im := fun z hz =>
    N17_2Chart.mem_half.1 (dom_in hp.1 (hcb.2.1 hz)).1
  have hcases : ∀ z ∈ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1, z ∈ QuantumZipper.H ∨ z.im = 0 :=
    fun z hz => (show 0 ≤ z.im from hz.1).eq_or_lt.symm.imp id Eq.symm
  have hne : ∀ z ∈ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1,
      p.chart (pt z) = pt (localCoord p.chart z) ∧ localCoord p.chart z ≠ 0 := by
    intro z hz
    rcases hcases z hz with h | h
    · refine ⟨hchartpt h, fun e => ?_⟩
      have := hup z h
      rw [e] at this; simp at this
    · obtain ⟨t, ht, hte⟩ := hreal z hz.2 h
      have e : localCoord p.chart z = (t : ℂ) := by show value (p.chart (pt z)) = _; rw [hte]; rfl
      exact ⟨by rw [hte, e]; rfl, by rw [e]; exact_mod_cast ht⟩
  have hmem : ∀ z ∈ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1, pt z ∈ closure half := by
    intro z hz
    rcases hcases z hz with h | h
    · exact subset_closure ⟨z, h, rfl⟩
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hzr]; exact N9_8.realPt_mem_closure_half _
  have hsub : QuantumZipper.H ∩ ball (σ : ℂ) 1 ⊆ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1 :=
    fun z hz => ⟨QuantumZipper.H_subset_Hbar hz.1, hz.2⟩
  have hcont : ContinuousOn (localCoord p.chart) (QuantumZipper.Hbar ∩ ball (σ : ℂ) 1) := by
    intro z hz
    have h1 := (hp.1.2.2.2.2.1.1.1.2).comp OnePoint.continuous_coe.continuousOn hmem z hz
    have h2 : ContinuousAt value (p.chart (pt z)) := by
      rw [(hne z hz).1]; exact SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => p.chart (pt z)) h2 h1
  have hinj : InjOn (localCoord p.chart) (QuantumZipper.Hbar ∩ ball (σ : ℂ) 1) := by
    intro z hz w hw e
    have h1 : p.chart (pt z) = p.chart (pt w) := by rw [(hne z hz).1, (hne w hw).1, e]
    exact OnePoint.coe_injective (hp.1.2.2.2.2.1.2 (hmem z hz) (hmem w hw) h1)
  have hr0 : {z | z ∈ ball (σ : ℂ) 1 ∧ z.im = 0} ⊆ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1 :=
    fun z hz => ⟨show 0 ≤ z.im from hz.2.ge, hz.1⟩
  obtain ⟨G, hG, hGe, hGk⟩ := N9_2Koebe.koebe_boundary (K := {0}) one_pos
    (hcb.1.mono inter_subset_left) hcont
    (fun z hz hz0 => by
      obtain ⟨t, -, hte⟩ := hreal z hz hz0
      show (value (p.chart (pt z))).im = 0
      rw [hte]; exact Complex.ofReal_im t)
    (fun z hz => hup z hz.1) (hinj.mono hsub) (hinj.mono hr0) (singleton_nonempty _)
    (fun w hw => by rw [hw]; simp) (fun z hz e => (hne z hz).2 e)
  have hσm : (σ : ℂ) ∈ ball (σ : ℂ) 1 := mem_ball_self one_pos
  have hval : localCoord p.chart σ = (x : ℂ) := by
    show value (p.chart (realPt σ)) = _
    rw [hp.2.2.1]; rfl
  have hinf : infDist (localCoord p.chart σ) {(0 : ℂ)} = |x| := by
    rw [infDist_singleton, hval, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  rw [hinf, mul_one] at hGk
  have hder : HasDerivAt (fun y : ℝ => (G y).re) (deriv G σ).re σ := by
    have h1 : HasDerivAt G (deriv G σ) (σ : ℂ) :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hσm)).hasDerivAt
    exact h1.real_of_complex
  have heq : (fun y : ℝ => (G y).re) =ᶠ[𝓝 σ] p.atReal := by
    have h1 : ∀ᶠ y : ℝ in 𝓝 σ, (y : ℂ) ∈ ball (σ : ℂ) 1 :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hσm)
    filter_upwards [h1] with y hy
    have h2 : (y : ℂ) ∈ QuantumZipper.Hbar ∩ ball (σ : ℂ) 1 :=
      ⟨show (0 : ℝ) ≤ (y : ℂ).im by simp, hy⟩
    rw [hGe h2]
    rfl
  have hdd : (deriv G σ).re = d := (heq.hasDerivAt_iff.1 hder).unique hd1
  have h5 : d ≤ ‖deriv G (σ : ℂ)‖ := by
    rw [← hdd]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h6 : QuantumZipper.CA.Koebe.koebeCovConst * d ≤ |x| :=
    le_trans (mul_le_mul_of_nonneg_left h5 QuantumZipper.CA.Koebe.koebeCovConst_pos.le) hGk
  rw [hsd, le_div_iff₀ hd]
  unfold QuantumZipper.CA.Koebe.koebeCovConst at h6
  exact h6

end IGBlueprint.Lib.N10_6Fin
