import IGBlueprint.Lib.N27_1_PrincipalAngle
import IGBlueprint.Lib.N27_1_StarAngle

/-! 27.1: the angle of all secants of the tube map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem TubePairs {x' : ℝ} {q : ℂ → ℂ} {O : Set ℂ}
    (ho : IsOpen O) (hsub : (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ⊆ O)
    (hd : DifferentiableOn ℂ q O) (hi : InjOn q (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)))
    (hne : ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), deriv q z ≠ 0)
    (h0 : q 0 = 0) (hl : ArgOf (-(π / 2)) (deriv q 0))
    (hmap : ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), z ≠ 0 → 0 < (q z).re) :
    ∃ B : ℂ × ℂ → ℝ, (ContinuousOn B ((insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) ×ˢ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H))) ∧
      ∀ z ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ∀ w ∈ (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)), ArgOf (B (z,w)) (dd q z w)) ∧
      B (0,0) = -(π / 2) ∧ ∀ z ∈ IGBlueprint.H, (q z).arg = z.arg + B (0,z) := by
  have hIH : Complex.I ∈ IGBlueprint.H := by
    show 0 < Complex.I.im
    simp
  have hIJ : Complex.I ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) := Or.inr (Or.inr hIH)
  have h0J : (0 : ℂ) ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) := Or.inl rfl
  have hHJ : IGBlueprint.H ⊆ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) :=
    fun z hz => Or.inr (Or.inr hz)
  have hstar : StarConvex ℝ Complex.I (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) := by
    intro y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1, zero_smul, one_smul, zero_add]
      exact hy
    · refine Or.inr (Or.inr ?_)
      show 0 < (a • Complex.I + b • y).im
      have hy0 : 0 ≤ y.im := by
        rcases hy with rfl | rfl | hy
        · simp
        · simp
        · exact le_of_lt hy
      have e : (a • Complex.I + b • y).im = a + b * y.im := by simp
      rw [e]
      exact add_pos_of_pos_of_nonneg h (mul_nonneg hb hy0)
  have hcont : ContinuousOn (fun p : ℂ × ℂ => dd q p.1 p.2)
      (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ
        insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) :=
    (continuousOn_dd ho hd).mono (prod_mono hsub hsub)
  have hnz : ∀ p ∈ insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H) ×ˢ
      insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H), dd q p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    by_cases h : z = w
    · rw [show dd q z w = deriv q w from if_pos h]
      exact hne w hw
    · rw [show dd q z w = (q z - q w) / (z - w) from if_neg h]
      exact div_ne_zero (sub_ne_zero.2 fun e => h (hi hz hw e)) (sub_ne_zero.2 h)
  obtain ⟨B, hBc, hBa, hB0⟩ := StarAngle (hstar.prod hstar) (a := (Complex.I, Complex.I))
    ⟨hIJ, hIJ⟩ (b := ((0 : ℂ), (0 : ℂ))) ⟨h0J, h0J⟩ (f := fun p : ℂ × ℂ => dd q p.1 p.2)
    hcont hnz (β := -(π / 2)) (by
      rw [show dd q 0 0 = deriv q 0 from if_pos rfl]
      exact hl)
  refine ⟨B, ⟨hBc, fun z hz w hw => hBa (z, w) ⟨hz, hw⟩⟩, hB0, ?_⟩
  have hBJ : ContinuousOn (fun z : ℂ => B (0, z))
      (insert (0 : ℂ) (insert (x' : ℂ) IGBlueprint.H)) :=
    hBc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨h0J, hz⟩
  have hH0 : ∀ z ∈ IGBlueprint.H, z ≠ 0 := by
    intro z hz e
    have : 0 < z.im := hz
    rw [e] at this
    simp at this
  have hqre : ∀ z ∈ IGBlueprint.H, 0 < (q z).re := fun z hz => hmap z (hHJ hz) (hH0 z hz)
  have hq0 : ∀ z ∈ IGBlueprint.H, q z ≠ 0 := by
    intro z hz e
    have := hqre z hz
    rw [e] at this
    simp at this
  have hl1 : ContinuousOn (fun z => (q z).arg) IGBlueprint.H := by
    intro z hz
    have h1 : ContinuousWithinAt q IGBlueprint.H z :=
      (hd.continuousOn.mono (hHJ.trans hsub)) z hz
    exact (Complex.continuousAt_arg (Or.inl (hqre z hz))).tendsto.comp h1
  have hl2 : ContinuousOn (fun z => z.arg + B (0, z)) IGBlueprint.H := by
    refine ContinuousOn.add (fun z hz => ?_) (hBJ.mono hHJ)
    have : 0 < z.im := hz
    exact (Complex.continuousAt_arg (Or.inr this.ne')).continuousWithinAt
  have ha2 : ∀ z ∈ IGBlueprint.H, ArgOf (z.arg + B (0, z)) (q z) := by
    intro z hz
    have h := N4_5X.argOf_mul (argOf_arg (hH0 z hz)) (hBa (0, z) ⟨h0J, hHJ hz⟩)
    have e : z * dd q 0 z = q z := by
      rw [show dd q 0 z = (q 0 - q z) / (0 - z) from if_neg (hH0 z hz).symm, h0, zero_sub,
        zero_sub, neg_div_neg_eq]
      exact mul_div_cancel₀ _ (hH0 z hz)
    rwa [e] at h
  haveI : (𝓝[IGBlueprint.H] (0 : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    show (0 : ℂ) ∈ closure {z : ℂ | 0 < z.im}
    rw [Complex.closure_setOf_lt_im]
    simp
  have hev : ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |B (0, z) - (-(π / 2))| < π / 4 := by
    have h2 := ((hBJ 0 h0J).mono hHJ).tendsto
    rw [hB0] at h2
    have h3 := Metric.tendsto_nhds.1 h2 (π / 4) (by positivity)
    simpa only [Real.dist_eq] using h3
  obtain ⟨z₀, hz₀, hzH⟩ := (hev.and self_mem_nhdsWithin).exists
  have heq0 : (q z₀).arg = z₀.arg + B (0, z₀) := by
    refine N5_3LiftEdge.eq_of_argOf_of_abs_sub_lt (argOf_arg (hq0 z₀ hzH)) (ha2 z₀ hzH) ?_
    have h1 : |(q z₀).arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hqre z₀ hzH))
    have h2 : 0 ≤ z₀.arg := Complex.arg_nonneg_iff.2 (le_of_lt hzH)
    have h3 := Complex.arg_le_pi z₀
    rw [abs_lt] at h1 hz₀ ⊢
    constructor <;> linarith [h1.1, h1.2, hz₀.1, hz₀.2, Real.pi_pos]
  have hHc : IsPreconnected IGBlueprint.H := (convex_halfSpace_im_gt 0).isPreconnected
  intro z hz
  exact N5_3LiftBase.arg_lifts_eqOn (f := q) hHc hl1 hl2
    (fun w hw => argOf_arg (hq0 w hw)) ha2 hzH heq0 hz

end IGBlueprint.Lib.N27_1
