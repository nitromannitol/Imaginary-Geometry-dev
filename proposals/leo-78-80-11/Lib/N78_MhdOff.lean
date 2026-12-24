import IGBlueprint.Lib.N78_MhdWal
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N78_MuaExt

/-!
# Node 78.1: `held_off_self`

Near a point off the held line and off the filled stub the held value is integrable. In the strip it is locally the formula of one record
(`local_form`), which is bounded also at the outer edge (`form_edge`), and the closed strip is compact modulo a turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint
open IGBlueprint.E3 (HeldPath HeldValueAt heldValue inRegion)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec inv_diff chart_pt E)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

theorem mean_bdd (q : ℝ) (v : Word) : ∃ C, ∀ z ∈ H, |v.mean q z| ≤ C := (N37_3.mean_spec q v).2.1

theorem strip_open' (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

variable {v : Word} {c : ℝ} {τ : ℂ → ℝ}

/-- The formula is harmonic in the region of the record. -/
theorem form_harm (hI : I.marked) (h : Reads p I A second D v c τ) : Harmonic (pt ⁻¹' D.U) (form p I D v c τ) := by
  have hch := h.chart
  have hm : MapsTo (inv D.chart) (pt ⁻¹' D.U) H := fun w hw => (inv_spec hch hw).1
  have hd : DifferentiableOn ℂ (localCoord D.chart) H := N79_1PosSta.chart_diff hch
  have hO : IsOpen (pt ⁻¹' D.U) := by
    have h0 := hch.1.1.2.1.1.preimage OnePoint.continuous_coe
    have e : (OnePoint.some : ℂ → Sph) ⁻¹' (pt '' (pt ⁻¹' D.U)) = pt ⁻¹' D.U := preimage_image_eq _ OnePoint.coe_injective
    rwa [e] at h0
  intro w hw
  have hi : AnalyticAt ℂ (inv D.chart) w := (inv_diff hch).analyticAt (hO.mem_nhds hw)
  have h1 := N4_1.harmonicAt_comp ((N37_3.mean_spec p.q v).1 _ (hm hw)) hi
  have h2 := N4_1.harmonicAt_comp (N43_3Fin.Rst.lift_harm hd h.lift _ (hm hw)) hi
  have h3 : InnerProductSpace.HarmonicAt I.edgeExt w := N78_Mua.ext_harm hI w (h.strip hw).2
  exact ((h1.add (h2.const_smul (c := chi p.q))).sub (InnerProductSpace.harmonicAt_const c)).add (h3.const_smul (c := AnnularCut.γ p))

/-- The formula is continuous in the region of the record. -/
theorem form_cont (hI : I.marked) (h : Reads p I A second D v c τ) : ContinuousOn (form p I D v c τ) (pt ⁻¹' D.U) := fun w hw =>
  (form_harm hI h w hw).1.continuousAt.continuousWithinAt

/-- The half disc of scale `s` at the height `y` of the outer edge. -/
def rim (I : AnnularCut) (s y : ℝ) (z : ℂ) : ℂ := (Complex.I * s) * z + ((I.modulus : ℂ) + y * Complex.I)

theorem rim_re (s y : ℝ) (z : ℂ) : (rim I s y z).re = I.modulus - s * z.im := by simp [rim, Complex.mul_re]; ring

theorem rim_strip {s : ℝ} (hs : 0 < s) (h : 4 * s < I.modulus) (y : ℝ) {z : ℂ} (hz : z ∈ halfDisk 4) : rim I s y z ∈ I.openStrip := by
  have h1 : 0 < z.im := hz.1
  have h2 := (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.2)
  rw [abs_of_pos h1] at h2
  show _ ∈ Ioo _ _
  rw [rim_re]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The turning of the disk angle is bounded near the outer edge. -/
theorem turn_rim (hI : I.marked) (y : ℝ) {s : ℝ} (hs : 0 < s) (h : 4 * s < min I.modulus 1) :
    ∃ ε > 0, ∃ C, ∀ z ∈ halfDisk ε, |I.diskTurn (rim I s y z)| ≤ C := by
  obtain ⟨-, -, ⟨g, g1, g2, g3, g4, -⟩⟩ := AnnularCut.edge_local I hI y
  obtain ⟨-, -, t3, -⟩ := N79_1PosSta.turn_facts hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  set δ := min I.modulus 1 with hδ
  set M : ℂ → ℂ := fun z => (s : ℂ) * z + y with hM
  have hMd : Differentiable ℂ M := by fun_prop
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hMb : ∀ z ∈ ball (0 : ℂ) 4, M z ∈ ball (y : ℂ) δ := fun z hz => by
    rw [mem_ball, dist_eq_norm, show M z - y = s * z by simp [hM], norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  have hMi : ∀ z, 0 < z.im → 0 < (M z).im := fun z hz => by simp [hM]; positivity
  have hMr : ∀ z, rim I s y z = (I.modulus : ℂ) + Complex.I * M z := fun z => by simp only [rim, hM]; ring
  have hst : ∀ z ∈ halfDisk 4, rim I s y z ∈ I.openStrip := fun z hz => rim_strip hs (h.trans_le (min_le_left _ _)) y hz
  have hrc : Continuous (rim I s y) := by unfold rim; fun_prop
  have gc : ContinuousOn g (ball (y : ℂ) δ) := g1.continuousOn
  have hgd : DifferentiableOn ℂ (fun z => g (M z)) (halfDisk 4) := g1.comp hMd.differentiableOn fun z hz => hMb z hz.2
  obtain ⟨d1, d2, -⟩ := N78_Member.diskLift_spec I hI
  have htl : Lift I.openStrip I.diskLift I.diskTurn := (IGBlueprint.Lib.N79_1Lwc.diskTurn_spec hI).1
  have tc : ContinuousOn I.diskTurn I.openStrip := fun z hz => (t3 z hz).1.continuousAt.continuousWithinAt
  refine turn_bound hgd (fun u hu v hv h => ?_) (fun z hz => (g3 _ (hMb z hz.2) (hMi z hz.1)).2) (fun t ht => ?_)
    (c := (s : ℂ)⁻¹) (tc.comp hrc.continuousOn hst)
    fun z hz => ?_
  · exact mul_left_cancel₀ hs0 (add_right_cancel (g2 (hMb u hu.2) (hMb v hv.2) h))
  · have e : M t = ((s * t + y : ℝ) : ℂ) := by simp [hM]
    have hb := hMb t ht
    have h1 : Tendsto (fun z => (g (M z)).im) (𝓝 (t : ℂ)) (𝓝 (g (M t)).im) :=
      (Complex.continuous_im.tendsto _).comp ((gc.continuousAt (isOpen_ball.mem_nhds hb)).tendsto.comp (hMd.continuous.tendsto _))
    have h2 : (g (M t)).im = 0 := by
      rw [e, g4 _ (by
        rw [e, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hb
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩), Complex.ofReal_im]
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have h1 := htl.2 _ (hst z hz)
    have k1 : HasDerivAt (fun z => I.diskLift (rim I s y z)) (deriv I.diskLift (rim I s y z) * (Complex.I * s)) z := by
      have a1 := (d1.differentiableAt ((strip_open' I).mem_nhds (hst z hz))).hasDerivAt
      have a2 : HasDerivAt (rim I s y) (Complex.I * s) z := by
        have h := ((hasDerivAt_id z).const_mul (Complex.I * (s : ℂ))).add_const ((I.modulus : ℂ) + y * Complex.I)
        rwa [mul_one] at h
      exact a1.comp z a2
    have k2 : HasDerivAt (fun z => I.diskLift (rim I s y z)) (Complex.I * deriv (fun z => g (M z)) z) z := by
      have a1 := ((hgd.differentiableAt (N79_1PosSta.isOpen_half4.mem_nhds hz)).hasDerivAt).const_mul Complex.I
      refine a1.congr_of_eventuallyEq ?_
      filter_upwards [N79_1PosSta.isOpen_half4.mem_nhds hz] with u hu
      rw [hMr]; exact (g3 _ (hMb u hu.2) (hMi u hu.1)).1
    have k3 := k1.unique k2
    have k4 : (s : ℂ)⁻¹ * deriv (fun z => g (M z)) z = deriv I.diskLift (rim I s y z) := by
      have : Complex.I * (deriv I.diskLift (rim I s y z) * s) = Complex.I * deriv (fun z => g (M z)) z := by rw [← k3]; ring
      rw [← mul_left_cancel₀ Complex.I_ne_zero this]; field_simp
    rw [k4]; exact h1

theorem deck_rim (s y : ℝ) (n : ℤ) (z : ℂ) : deck n (rim I s y z) = rim I s (y + fullTurn * n) z := by
  simp only [deck, rim]; push_cast; ring

/-- One of two points is away from the edge near a given place. -/
theorem away {a b : Sph} (hab : a ≠ b) (c : ℂ) : ∃ r > 0, (∀ w ∈ ball c r, a ≠ pt w) ∨ ∀ w ∈ ball c r, b ≠ pt w := by
  have key : ∀ a : Sph, a ≠ pt c → ∃ r > 0, ∀ w ∈ ball c r, a ≠ pt w := fun a h => by
    have h1 : ∀ᶠ w in 𝓝 c, pt w ∈ ({a}ᶜ : Set Sph) :=
      (OnePoint.continuous_coe.tendsto c).eventually (isOpen_compl_singleton.mem_nhds (Ne.symm h))
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨r, hr, fun w hw e => h2 w hw e.symm⟩
  by_cases h : a = pt c
  · obtain ⟨r, hr, h1⟩ := key b fun h' => hab (h.trans h'.symm)
    exact ⟨r, hr, Or.inr h1⟩
  · obtain ⟨r, hr, h1⟩ := key a h
    exact ⟨r, hr, Or.inl h1⟩

theorem half_mono {a b : ℝ} (h : a ≤ b) : halfDisk a ⊆ halfDisk b := fun _ hz => ⟨hz.1, ball_subset_ball h hz.2⟩

/-- The half disc of scale `s` contains the strip near the point of the edge. -/
theorem rim_onto {s ε y : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ I.openStrip)
    (hb : w ∈ ball ((I.modulus : ℂ) + y * Complex.I) (s * ε)) : ∃ z ∈ halfDisk ε, rim I s y z = w := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  set c : ℂ := (I.modulus : ℂ) + y * Complex.I with hc
  have hcr : c.re = I.modulus := by simp [hc]
  refine ⟨-Complex.I * (w - c) / s, ⟨?_, ?_⟩, ?_⟩
  · show 0 < (-Complex.I * (w - c) / s).im
    rw [Complex.div_ofReal_im]
    have : (-Complex.I * (w - c)).im = I.modulus - w.re := by simp [Complex.mul_im, hcr]
    rw [this]; exact div_pos (by linarith [hw.2]) hs
  · rw [mem_ball, dist_eq_norm] at hb
    rw [mem_ball_zero_iff, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, div_lt_iff₀ hs]
    linarith
  · show Complex.I * s * (-Complex.I * (w - c) / s) + c = w
    field_simp
    rw [Complex.I_sq]; ring

/-- **The formula of a record is bounded near a point of the outer edge** which has a half disc in its region. -/
theorem form_edge (hI : I.marked) (h : Reads p I A second D v c τ) {s₀ y : ℝ}
    (hs₀ : 0 < s₀) (hin : ∀ z ∈ halfDisk 4, pt (rim I s₀ y z) ∈ D.U) :
    ∃ r > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball ((I.modulus : ℂ) + y * Complex.I) r, |form p I D v c τ w| ≤ C := by
  set b : ℂ := (I.modulus : ℂ) + y * Complex.I with hc
  have hch := h.chart
  have hτ := h.lift
  have hne : D.leave ≠ D.enter := fun h' => by
    have h0 := (N79_1Rul.chart_strip h.marked)
    have h1 : D.chart pole = D.chart (pt 0) := h0.1.2.2.trans (h'.trans h0.1.2.1.symm)
    exact OnePoint.coe_ne_infty _ (h0.2 N4_5.pole_mem_closure_half (N4_5.pt_mem_closure_half (by simp)) h1).symm
  obtain ⟨r, hr, haw⟩ := away hne b
  have hm : 0 < I.modulus := hI.2.2.2.1
  set s : ℝ := min s₀ (min (r / 4) (min I.modulus 1 / 8)) with hsd
  have hmu : 0 < min I.modulus 1 := lt_min hm one_pos
  have hs : 0 < s := lt_min hs₀ (lt_min (by positivity) (by positivity))
  have a1 : s ≤ s₀ := min_le_left _ _
  have a2 : s ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : s ≤ min I.modulus 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hin' : ∀ z ∈ halfDisk 4, rim I s y z ∈ pt ⁻¹' D.U := fun z hz => by
    have e : rim I s y z = rim I s₀ y ((s / s₀ : ℝ) * z) := by
      have : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs₀.ne'
      simp only [rim]; push_cast; field_simp
    rw [e]
    have b1 : 0 < s / s₀ := div_pos hs hs₀
    have b2 : s / s₀ ≤ 1 := (div_le_one hs₀).2 a1
    refine hin _ ⟨?_, ?_⟩
    · show 0 < (((s / s₀ : ℝ) : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos b1 hz.1
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg b1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) b2).trans_lt (mem_ball_zero_iff.1 hz.2)
  have hreal : ∀ t : ℝ, |t| < 4 → rim I s y t ∈ ball b r := fun t ht => by
    rw [mem_ball, dist_eq_norm, show rim I s y t - b = Complex.I * s * t by simp [rim, hc], norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
    have := abs_nonneg t
    nlinarith
  obtain ⟨ε₁, he₁, C₁, hC₁⟩ := chart_bound hch hτ (a := Complex.I * s) (b := b)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')) hin'
    (fun t _ h' => by
      have h1 : rim I s y t ∈ I.openStrip := h.strip h'
      have h2 := h1.2
      rw [rim_re, Complex.ofReal_im, mul_zero, sub_zero] at h2
      exact lt_irrefl _ h2)
    (haw.imp (fun h t ht => h _ (hreal t ht)) fun h t ht => h _ (hreal t ht))
  obtain ⟨C₀, hC₀⟩ := mean_bdd p.q v
  obtain ⟨M, hM⟩ := N78_Mua.ext_near hI
  set ε := min ε₁ 4 with hε
  have hεp : 0 < ε := lt_min he₁ (by norm_num)
  refine ⟨min (s * ε) 1, lt_min (mul_pos hs hεp) one_pos, C₀ + |chi p.q| * C₁ + |c| + |AnnularCut.γ p| * (M + (|y| + 1)), ?_⟩
  rintro w ⟨hw, hwb⟩
  have h4 : |I.edgeExt w| ≤ M + (|y| + 1) := by
    have k1 := hM w hw.2
    have k2 := (Complex.abs_im_le_norm (w - b)).trans (mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hwb)).le
    have k3 : (w - b).im = w.im - y := by simp [hc]
    rw [k3] at k2
    have k4 := abs_add_le (I.edgeExt w - w.im) w.im
    have k5 := abs_add_le (w.im - y) y
    rw [sub_add_cancel] at k4 k5
    linarith
  obtain ⟨z, hz, rfl⟩ := rim_onto hs hw (ball_subset_ball (min_le_left _ _) hwb)
  have h1 := hC₁ z (half_mono (min_le_left _ _) hz)
  have h0 := hC₀ _ (inv_spec hch (hin' z (half_mono (min_le_right _ _) hz))).1
  have h1 : |τ (inv D.chart (rim I s y z))| ≤ C₁ := h1
  unfold form
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 ?_)) le_rfl)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

end IGBlueprint.Lib.N78_Mhd
