import IGBlueprint.Lib.N72_0FinTwp

/-!
# Node 72.0: existence of the logarithm of a chart

`exists_twist`: a chart has a logarithm of `f z / z` on the sheet of the argument. `exists_src`: a common collar with a level about the source.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Ch SC Setup Ctx log_on_convex exists_setup)

variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ}

theorem exists_twist (c : Ch U V f g a) : ∃ ℓ, Twist U f a ℓ := by
  obtain ⟨φ, hφ, hb⟩ := c.scU
  set k : ℂ → ℂ := dslope f 0 with hk
  have hU := c.oU.mem_nhds c.zU
  have hkd : DifferentiableOn ℂ k U := (Complex.differentiableOn_dslope hU).2 c.fd
  have hke : ∀ z, z * k z = f z := fun z => by
    have := sub_smul_dslope f 0 z
    rwa [c.f0, sub_zero, sub_zero, smul_eq_mul] at this
  have hk0 : ∀ z ∈ U, k z ≠ 0 := fun z hz h0 => by
    by_cases h : z = 0
    · rw [h, hk, dslope_same] at h0
      exact c.deriv_f_ne c.zU h0
    · have h1 := hke z
      rw [h0, mul_zero] at h1
      exact h (c.bij.injOn hz c.zU (by rw [← h1, c.f0]))
  have hDo : IsOpen (D : Set ℂ) := isOpen_ball
  obtain ⟨L, hL, hLe⟩ := log_on_convex hDo (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩ (hkd.comp hφ hb.mapsTo)
    fun w hw => hk0 _ (hb.mapsTo hw)
  set ψ := Function.invFunOn φ D
  have hψ : ∀ w ∈ (D : Set ℂ), ψ (φ w) = w := fun w hw => hb.injOn.leftInvOn_invFunOn hw
  have hψd : DifferentiableOn ℂ ψ U := by
    rw [← hb.image_eq]
    exact SmallGammaGeodesics.CC.differentiableOn_leftInv hDo hφ hb.injOn hψ
  have hψm : MapsTo ψ U D := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    rwa [hψ w hw]
  have hψe : ∀ z ∈ U, φ (ψ z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    rw [hψ w hw]
  have e0 : ∀ z ∈ U, Complex.exp (L (ψ z)) = k z := fun z hz => by
    rw [hLe _ (hψm hz)]; exact congrArg k (hψe z hz)
  -- the sheet
  have h1 : Complex.exp ((L (ψ 0)).im * Complex.I) = Complex.exp ((-a 0 : ℝ) * Complex.I) := by
    have h2 := e0 0 c.zU
    rw [hk, dslope_same] at h2
    have h3 := c.deriv_mul c.zU
    rw [c.f0] at h3
    obtain ⟨h4, h5⟩ := c.arg 0 c.zV
    have h6 : deriv f 0 = (deriv g 0)⁻¹ := eq_inv_of_mul_eq_one_right h3
    have h7 : Complex.exp ((L (ψ 0)).im * Complex.I) = deriv f 0 / ‖deriv f 0‖ := by
      rw [← h2, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1
      apply Complex.ext <;> simp
    have h8 : cis (-a 0) = (cis (a 0))⁻¹ := by simp [cis, Complex.exp_neg]
    have h9 : cis (a 0) = deriv g 0 / ‖deriv g 0‖ := by
      have : (‖deriv g 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h4)
      rw [eq_div_iff this, mul_comm]; exact h5.symm
    rw [h7]
    show _ = cis (-a 0)
    rw [h8, h9, h6, norm_inv]
    push_cast
    rw [inv_div, div_inv_eq_mul, inv_mul_eq_div]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hn' : (L (ψ 0)).im = -a 0 + n * (2*π) := by
    have h2 := congrArg Complex.im hn
    simpa using h2
  refine ⟨fun z => L (ψ z) - n * (2*π*Complex.I), (hL.comp hψd hψm).sub_const _, fun z hz => ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, e0 z hz, hke]
  · have : ((n : ℂ) * (2*π*Complex.I)).im = n * (2*π) := by simp
    rw [Complex.sub_im, this, hn']; ring

theorem exists_src (c : Ch U V f g a) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C O h C' O' h', Setup U V f g a C O h C' O' h' ∧ K ⊆ C ∧ f '' K ⊆ C' ∧ (0 : ℂ) ∈ interior C := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 c.oU 0 c.zU
  have hB : closedBall (0 : ℂ) (r/2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hb
  obtain ⟨C, O, h, C', O', h', S, h1, h2⟩ := exists_setup c (hK.union (isCompact_closedBall (0 : ℂ) (r/2))) (union_subset hKU hB)
  exact ⟨C, O, h, C', O', h', S, subset_union_left.trans h1, (image_mono subset_union_left).trans h2,
    mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds _ (half_pos hr)) (subset_union_right.trans h1))⟩

end IGBlueprint.Lib.N72_0Fin.Cov
