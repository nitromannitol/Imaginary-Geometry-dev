import IGBlueprint.Lib.N14_1TransitionBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- The local Schwarz reflection of an injective upper-half-disk map that
has real boundary values is injective on its full reflected disk. -/
theorem reflected_disk_injective {f G : ℂ → ℂ} {ρ : ℝ}
    (hi : InjOn f (QuantumZipper.Hbar ∩ ball (0 : ℂ) ρ))
    (hG : EqOn G f (QuantumZipper.Hbar ∩ ball (0 : ℂ) ρ))
    (hconj : ∀ z ∈ ball (0 : ℂ) ρ, G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (G z))
    (hup : ∀ z ∈ ball (0 : ℂ) ρ, 0 < z.im → 0 < (G z).im)
    (hreal : ∀ z ∈ ball (0 : ℂ) ρ, z.im = 0 → (G z).im = 0) :
    InjOn G (ball (0 : ℂ) ρ) := by
  have hnonneg (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hz' : 0 ≤ z.im) : 0 ≤ (G z).im := by
    rcases hz'.lt_or_eq with h | h
    · exact (hup z hz h).le
    · rw [hreal z hz h.symm]
  have hdown (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hz' : z.im < 0) : (G z).im < 0 := by
    have hzC := QuantumZipper.CA.conj_mem_ball_ofReal (x := 0) hz
    have h := hconj ((starRingEnd ℂ) z) hzC
    rw [Complex.conj_conj] at h
    rw [h,Complex.conj_im,neg_lt_zero]
    exact hup ((starRingEnd ℂ) z) hzC (by simpa using hz')
  have hupper (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hz' : 0 ≤ z.im)
      (w : ℂ) (hw : w ∈ ball (0 : ℂ) ρ) (hw' : 0 ≤ w.im) (he : G z = G w) : z = w :=
    hi ⟨hz',hz⟩ ⟨hw',hw⟩ ((hG ⟨hz',hz⟩).symm.trans (he.trans (hG ⟨hw',hw⟩)))
  intro z hz w hw he
  by_cases hz' : 0 ≤ z.im <;> by_cases hw' : 0 ≤ w.im
  · exact hupper z hz hz' w hw hw' he
  · have hh := hdown w hw (lt_of_not_ge hw')
    rw [← he] at hh
    exact False.elim (not_lt_of_ge (hnonneg z hz hz') hh)
  · have hh := hdown z hz (lt_of_not_ge hz')
    rw [he] at hh
    exact False.elim (not_lt_of_ge (hnonneg w hw hw') hh)
  · have hzC := QuantumZipper.CA.conj_mem_ball_ofReal (x := 0) hz
    have hwC := QuantumZipper.CA.conj_mem_ball_ofReal (x := 0) hw
    have hEq : G ((starRingEnd ℂ) z) = G ((starRingEnd ℂ) w) := by rw [hconj z hz,hconj w hw,he]
    have h := hupper _ hzC (by simpa using (lt_of_not_ge hz').le)
      _ hwC (by simpa using (lt_of_not_ge hw').le) hEq
    simpa only [Complex.conj_conj] using congrArg (starRingEnd ℂ) h

/-- An actual local normalized transition has a shrinking cap on which the
principal argument of its derivative is a continuous lift calibrated to
zero on the entire open real diameter, including the common root. -/
theorem exists_calibrated_halfDisk {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ f (halfDisk ρ)) (hm : MapsTo f (halfDisk ρ) H)
    (hc : ContinuousOn f (QuantumZipper.Hbar ∩ ball (0 : ℂ) ρ))
    (hi : InjOn f (QuantumZipper.Hbar ∩ ball (0 : ℂ) ρ))
    (hr : ∀ z ∈ ball (0 : ℂ) ρ, z.im = 0 → (f z).im = 0) :
    ∃ δ > 0, δ < ρ ∧ ∃ a : ℂ → ℝ, Lift (halfDisk δ) f a ∧
      ∀ t ∈ Ioo (-δ) δ, Tendsto a (𝓝[halfDisk δ] (t : ℂ)) (𝓝 0) := by
  obtain ⟨G,hGd,hGF,hGc⟩ := QuantumZipper.CA.exists_reflection_extension
    (g := f) (x := 0) (r := ρ) hd hc hr
  have hGup (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hz' : 0 < z.im) : 0 < (G z).im := by
    rw [hGF ⟨hz'.le,hz⟩]
    exact hm ⟨hz',hz⟩
  have hGreal (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (hz' : z.im = 0) : (G z).im = 0 := by
    rw [hGF ⟨hz'.ge,hz⟩]
    exact hr z hz hz'
  have hGinj := reflected_disk_injective hi hGF hGc hGup hGreal
  have hGat (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : DifferentiableAt ℂ G z :=
    (hGd z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hG'im (t : ℝ) (ht : (t : ℂ) ∈ ball (0 : ℂ) ρ) : (deriv G t).im = 0 := by
    refine N4_5.im_deriv_eq_zero (hGat _ ht).hasDerivAt ?_
    filter_upwards [(Complex.continuous_ofReal.tendsto t).eventually (isOpen_ball.mem_nhds ht)] with y hy
    exact hGreal _ hy (by simp)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hG'0 : 0 ≤ (deriv G 0).re := by
    have h : HasDerivAt G (deriv G 0) (0 : ℂ) := (hGat _ h0).hasDerivAt
    refine N4_5.re_deriv_nonneg (t := 0) (by simpa only [Complex.ofReal_zero] using h) (by simpa using hGreal _ h0 (by simp)) ?_
    have hc' : Tendsto (fun y : ℝ => (0 : ℂ) + (y : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      have h : Continuous fun y : ℝ => (0 : ℂ) + (y : ℂ) * Complex.I := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hc'.eventually (isOpen_ball.mem_nhds h0),eventually_mem_nhdsWithin] with y hy hy0
    exact hGup _ hy (by simpa using (hy0 : 0 < y))
  have hG'ne : deriv G 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGinj h0
  have him0 : (deriv G 0).im = 0 := by simpa using hG'im 0 h0
  have hpos : 0 < (deriv G 0).re := lt_of_le_of_ne hG'0 fun he => hG'ne (Complex.ext he.symm him0)
  have hG'c (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : ContinuousAt (deriv G) z :=
    ((hGd.deriv isOpen_ball) z hz).differentiableAt (isOpen_ball.mem_nhds hz) |>.continuousAt
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.1
    ((Complex.continuous_re.continuousAt.comp (hG'c _ h0)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hpos))
  let δ := min ε ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδρ : δ < ρ := by dsimp [δ]; linarith [min_le_right ε ρ]
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε ρ]
  have hG'pos (z : ℂ) (hz : z ∈ ball (0 : ℂ) δ) : 0 < (deriv G z).re :=
    hε' (ball_subset_ball hδε.le hz)
  have hsub : halfDisk δ ⊆ halfDisk ρ := fun z hz => ⟨hz.1,ball_subset_ball hδρ.le hz.2⟩
  have hderiv : EqOn (deriv f) (deriv G) (halfDisk δ) := by
    intro z hz
    exact (Filter.eventuallyEq_of_mem ((N26_2.isOpen_halfDisk ρ).mem_nhds (hsub hz))
      fun w hw => (hGF ⟨(show 0 < w.im from hw.1).le,hw.2⟩).symm).deriv_eq
  let a := fun z : ℂ => Complex.arg (deriv f z)
  have hG'ac (z : ℂ) (hz : z ∈ ball (0 : ℂ) δ) : ContinuousAt (fun z => Complex.arg (deriv G z)) z :=
    (Complex.continuousAt_arg (Or.inl (hG'pos z hz))).comp (hG'c z (ball_subset_ball hδρ.le hz))
  refine ⟨δ,hδ,hδρ,a,⟨?_,?_⟩,?_⟩
  · refine (show ContinuousOn (fun z => Complex.arg (deriv G z)) (halfDisk δ) from
      fun z hz => (hG'ac z hz.2).continuousWithinAt).congr ?_
    intro z hz
    simp only [a,hderiv hz]
  · intro z hz
    have he : deriv f z ≠ 0 := by rw [hderiv hz]; exact fun he => by have := hG'pos z hz.2; rw [he] at this; simpa using this
    exact ⟨he,by unfold a cis; exact (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  · intro t ht
    have htB : (t : ℂ) ∈ ball (0 : ℂ) δ := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      exact ht
    have hreal : deriv G t = (((deriv G t).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hG'im t (ball_subset_ball hδρ.le htB)]
    have harg : Complex.arg (deriv G t) = 0 := by
      rw [hreal]; exact Complex.arg_ofReal_of_nonneg (hG'pos _ htB).le
    have hlim := (hG'ac _ htB).tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk δ))
    rw [harg] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [a,hderiv hz]

end IGBlueprint.Lib.N14_1
