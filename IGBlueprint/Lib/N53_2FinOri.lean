import IGBlueprint.Lib.N48_2FinMen
import IGBlueprint.Lib.N29_1W

/-!
# Node 53.2: the origin is not a boundary value of the exterior of a cut

`mid_ne`: a cut which leaves the origin, does not return to it, and visits both half-lines has no boundary value at the origin. Otherwise a crosscut of the
exterior from the origin to infinity would separate the two half-lines from each other, but the cut after the time zero is connected. The logarithm turns
this into the two sides of a proper line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- A proper line in a strip has one half-plane on each side. -/
theorem strip_sides {f : ℝ → ℂ} (hf : ProperLine f) {a b : ℝ} (h : ∀ t, a < (f t).im ∧ (f t).im < b) :
    {z : ℂ | z.im ≤ a} ⊆ downSet f ∧ {z : ℂ | b ≤ z.im} ⊆ upSet f := by
  obtain ⟨ho1, ho2, hd, hc, -, -, ⟨Y, hY⟩, ⟨Y', hY'⟩, -⟩ := hf.sides'
  have key : ∀ C : Set ℂ, IsPreconnected C → C ⊆ (range f)ᶜ → ∀ S T : Set ℂ, IsOpen S → IsOpen T → Disjoint S T → S ∪ T = (range f)ᶜ →
      (C ∩ S).Nonempty → C ⊆ S := fun C h1 h2 S T h3 h4 h5 h6 h7 => h1.subset_left_of_subset_union h3 h4 h5 (h6 ▸ h2) h7
  constructor
  · refine key _ (convex_halfSpace_im_le a).isPreconnected (fun z hz ⟨t, e⟩ => ?_) _ _ ho2 ho1 hd.symm (by rw [union_comm]; exact hc)
      ⟨((min a Y' : ℝ) : ℂ) * Complex.I, ?_, hY' _ (min_le_right _ _)⟩
    · have h1 : z.im ≤ a := hz
      rw [← e] at h1
      exact absurd (h t).1 (not_lt.2 h1)
    · show (((min a Y' : ℝ) : ℂ) * Complex.I).im ≤ a
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact min_le_left _ _
  · refine key _ (convex_halfSpace_im_ge b).isPreconnected (fun z hz ⟨t, e⟩ => ?_) _ _ ho1 ho2 hd hc
      ⟨((max b Y : ℝ) : ℂ) * Complex.I, ?_, hY _ (le_max_right _ _)⟩
    · have h1 : b ≤ z.im := hz
      rw [← e] at h1
      exact absurd (h t).2 (not_lt.2 h1)
    · show b ≤ (((max b Y : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact le_max_left _ _

variable {A : Curve}

theorem ext_sub (h : Cut A) {z : ℂ} (hz : z ∈ Ex A) : z ∈ H ∧ pt z ∉ A.trace := by
  obtain ⟨x, hx⟩ := Ex_comp h
  rw [hx] at hz
  have h1 := connectedComponentIn_subset _ _ hz
  exact ⟨h1.1, fun h2 => h1.2 (h.mem_track.2 h2)⟩

/-- **The origin is not a boundary value.** -/
theorem mid_ne (h : Cut A) (hP : ∀ s, 0 < (vp A).extent s 1) (h0 : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ≠ pt 0) (y : ℝ) : Fc A y ≠ 0 := by
  intro he
  have hup : ∀ u : ℝ, (y : ℂ) + (Real.exp u : ℂ) * Complex.I ∈ H := fun u => by
    show 0 < ((y : ℂ) + (Real.exp u : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    exact Real.exp_pos u
  set γ : ℝ → ℂ := fun u => Fc A ((y : ℂ) + (Real.exp u : ℂ) * Complex.I) with hγ
  have hmem : ∀ u, γ u ∈ H ∧ pt (γ u) ∉ A.trace := fun u => ext_sub h (h.conf.2.mapsTo (hup u))
  have hne : ∀ u, γ u ≠ 0 := fun u e => by
    have h1 : 0 < (γ u).im := (hmem u).1
    rw [e] at h1; exact lt_irrefl _ h1
  have hcont : Continuous γ := by
    have h1 : ContinuousOn (Fc A) H := h.conf.1.continuousOn
    exact h1.comp_continuous (by fun_prop) hup
  -- the line in the logarithmic plane
  set L : ℝ → ℂ := fun u => Complex.log (γ u) with hL
  have hsl : ∀ u, γ u ∈ Complex.slitPlane := fun u => Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (hmem u).1))
  have hexp : ∀ u, Complex.exp (L u) = γ u := fun u => Complex.exp_log (hne u)
  have hre : ∀ u, (L u).re = Real.log ‖γ u‖ := fun u => Complex.log_re _
  have hline : ProperLine L := by
    refine ⟨hcont.clog hsl, fun u v e => ?_, ?_, ?_⟩
    · have h1 : γ u = γ v := by rw [← hexp, ← hexp]; exact congrArg _ e
      have h2 := h.conf.2.injOn (hup u) (hup v) h1
      have h3 := congrArg Complex.im h2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add] at h3
      exact Real.exp_injective h3
    · have h1 : Tendsto (fun u : ℝ => (y : ℂ) + (Real.exp u : ℂ) * Complex.I) atBot (𝓝[H] (y : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hup⟩
        have h2 : Tendsto (fun u : ℝ => (y : ℂ) + (Real.exp u : ℂ) * Complex.I) atBot (𝓝 ((y : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
          tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_exp_atBot).mul_const _)
        rwa [Complex.ofReal_zero, zero_mul, add_zero] at h2
      have h2 := (h.lim y).comp h1
      rw [he] at h2
      have h3 : Tendsto (fun u => ‖γ u‖) atBot (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun u => norm_pos_iff.2 (hne u)⟩
        have := h2.norm
        rwa [norm_zero] at this
      exact (Real.tendsto_log_nhdsGT_zero.comp h3).congr fun u => (hre u).symm
    · obtain ⟨C, -, hC⟩ := h.near
      have h3 : Tendsto (fun u => ‖γ u‖) atTop atTop := by
        refine tendsto_atTop_mono (f := fun u => Real.exp u + (-|y| - C)) (fun u => ?_) (tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop)
        have h4 := hC _ (hup u)
        have h5 : ‖(Real.exp u : ℂ) * Complex.I‖ = Real.exp u := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos u).le]
        have h6 : (Real.exp u : ℂ) * Complex.I = γ u - (γ u - ((y : ℂ) + (Real.exp u : ℂ) * Complex.I)) - (y : ℂ) := by ring
        have h7 := (norm_sub_le (γ u - (γ u - ((y : ℂ) + (Real.exp u : ℂ) * Complex.I))) (y : ℂ)).trans
          (add_le_add_left (norm_sub_le (γ u) (γ u - ((y : ℂ) + (Real.exp u : ℂ) * Complex.I))) _)
        rw [← h6, h5, Complex.norm_real, Real.norm_eq_abs] at h7
        have h8 : ‖γ u - ((y : ℂ) + (Real.exp u : ℂ) * Complex.I)‖ ≤ C := h4
        linarith
      exact (Real.tendsto_log_atTop.comp h3).congr fun u => (hre u).symm
  have him : ∀ u, 0 < (L u).im ∧ (L u).im < π := fun u => by
    have h1 : (L u).im = (γ u).arg := Complex.log_im _
    rw [h1]
    have h2 : 0 < (γ u).im := (hmem u).1
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h2.le) fun e => ?_, lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ?_⟩
    · exact h2.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    · exact h2.ne' (Complex.arg_eq_pi_iff.1 e).2
  obtain ⟨hdn, hupp⟩ := strip_sides hline him
  -- the cut after the time zero
  set S : Set ℂ := (fun v => Complex.log (value (A.run v))) '' Ioc (0 : ℝ) 1 with hS
  have hval : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v = pt (value (A.run v)) ∧ value (A.run v) ≠ 0 ∧ 0 ≤ (value (A.run v)).im := fun v hv => by
    have h1 : A.run v ∈ A.trace := ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
    have h2 := h.sub h1
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (show A.run v ≠ OnePoint.infty from h2.2)
    have h3 : value (A.run v) = w := by rw [← hw]; rfl
    refine ⟨by rw [h3]; exact hw.symm, fun e => h0 v hv ?_, ?_⟩
    · rw [← hw, ← h3, e]; rfl
    · rw [h3]
      have h4 : pt w ∈ closure half := by rw [show pt w = A.run v from hw]; exact h2.1
      exact N59_2Fin.closure_half_im h4
  have hSc : IsPreconnected S := by
    refine isPreconnected_Ioc.image _ fun v hv => ?_
    obtain ⟨h1, h2, h3⟩ := hval v hv
    have h4 : ContinuousWithinAt Complex.log {z | 0 ≤ z.im} (value (A.run v)) := by
      by_cases h5 : value (A.run v) ∈ Complex.slitPlane
      · exact (continuousAt_clog h5).continuousWithinAt
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h5
        refine Complex.continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne h5.1 fun e => h2 (Complex.ext e h5.2)) h5.2
    have h5 : ContinuousWithinAt (fun v => value (A.run v)) (Ioc 0 1) v :=
      ((WindSwap.continuousAt_value (by rw [h1]; exact OnePoint.coe_ne_infty _)).comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
    exact ContinuousWithinAt.comp (f := fun v => value (A.run v)) (g := Complex.log) h4 h5 fun w hw => (hval w hw).2.2
  have hSr : S ⊆ (range L)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨u, e⟩
    obtain ⟨h1, h2, -⟩ := hval v hv
    have h3 : γ u = value (A.run v) := by rw [← hexp, e]; exact Complex.exp_log h2
    refine (hmem u).2 ?_
    rw [h3, ← h1]
    exact ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
  have hreal : ∀ s : Side, ∃ v ∈ Ioc (0 : ℝ) 1, value (A.run v) = ((s.sign * (vp A).extent s 1 : ℝ) : ℂ) := fun s => by
    obtain ⟨v, hv, e⟩ := h.mem_track.1 (h.ext_mem s)
    refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun e0 => ?_, hv.2⟩, by rw [e]; rfl⟩
    rw [← e0] at e
    have h1 : pt 0 = pt ((s.sign * (vp A).extent s 1 : ℝ) : ℂ) := h.start.symm.trans e
    have h2 : (0 : ℝ) = s.sign * (vp A).extent s 1 := by exact_mod_cast OnePoint.coe_injective h1
    have h3 := hP s
    cases s <;> simp only [Side.sign] at h2 <;> linarith
  obtain ⟨ho1, ho2, hd, hc, -⟩ := hline.sides'
  obtain ⟨v, hv, e⟩ := hreal .right
  obtain ⟨v', hv', e'⟩ := hreal .left
  have m1 : Complex.log (value (A.run v)) ∈ downSet L := hdn (by
    show (Complex.log (value (A.run v))).im ≤ 0
    rw [e, Complex.log_im, Complex.arg_ofReal_of_nonneg]
    have := hP .right
    simp only [Side.sign]; linarith)
  have m2 : Complex.log (value (A.run v')) ∈ upSet L := hupp (by
    show π ≤ (Complex.log (value (A.run v'))).im
    rw [e', Complex.log_im, Complex.arg_ofReal_of_neg]
    have := hP .left
    simp only [Side.sign]; linarith)
  have h1 := hSc.subset_left_of_subset_union ho1 ho2 hd (hc ▸ hSr) (⟨_, ⟨v', hv', rfl⟩, m2⟩ : (S ∩ upSet L).Nonempty)
  exact disjoint_left.1 hd (h1 ⟨v, hv, rfl⟩) m1

end IGBlueprint.Lib.N53_2Fin
