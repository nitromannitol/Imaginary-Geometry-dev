import IGBlueprint.Lib.N9_3_OmittedZero
import IGBlueprint.Lib.N6_6Region
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_5Meas

/-! Node 10.6: the side derivative of a simple half chord is bounded below at every point it
misses, and bounded above when a cap at the point is clear. The chord may touch the ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N10_6

open IGBlueprint IGBlueprint.Lib

variable {c : Curve} {x : ℝ} {q : Pocket}

theorem ne_zero_of_ispec (hq : N9_8.ispec c x q) : x ≠ 0 := by
  rintro rfl
  have h := N6_6.ispec_sign hq
  simp at h

theorem abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]

theorem sign_mem_ray (s : Side) : s.sign ∈ s.ray := by
  show 0 < s.sign * s.sign
  rw [N6_6.sign_mul_self]; exact one_pos

/-- The side derivative through the derivative of the forward chart. -/
theorem sideD_eq_div (hq : N9_8.ispec c x q) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt q.atReal d q.side.sign ∧ sideD c x = |x| / d := by
  obtain ⟨d, hd, h1, h2⟩ := N6_6.realDerivatives hq.1 (sign_mem_ray _) hq.2.2.1
  refine ⟨d, hd, h1, ?_⟩
  rw [N6_6.sideD_eq hq, N6_6.realInv_at hq, h2.deriv, abs_div, abs_mul, abs_sign, div_one, abs_inv,
    abs_of_pos hd, div_eq_mul_inv]

/-- The chart sends the marked ray to nonzero real points. -/
theorem chart_real_ray (hq : q.ofChord c) {u : ℝ} (hu : u ∈ q.side.ray) :
    ∃ y : ℝ, y ≠ 0 ∧ q.chart (realPt u) = realPt y := by
  obtain ⟨y, hy, he⟩ := hq.2.2.2.2.2.1 ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨y, ?_, he.symm⟩
  rintro rfl
  have h : 0 < q.side.sign * (0 : ℝ) := hy
  simp at h

theorem mem_ray_of_ball {s : Side} {u : ℝ} (hu : |u - s.sign| < 1) : u ∈ s.ray := by
  show 0 < s.sign * u
  have h := abs_lt.1 hu
  cases s <;> simp only [Side.sign] at h ⊢ <;> linarith [h.1, h.2]

/-- **Lower bound.** -/
theorem sideD_lower (hq : N9_8.ispec c x q) :
    QuantumZipper.CA.Koebe.koebeCovConst ≤ sideD c x := by
  obtain ⟨d, hd, hder, he⟩ := sideD_eq_div hq
  set σ := q.side.sign with hσ
  have hσ1 : |σ| = 1 := abs_sign _
  have hconf := N6_6.base_conformal hq.1 (sign_mem_ray q.side)
  rw [← hσ, hσ1] at hconf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hconf
  have hreal : ∀ z ∈ Metric.ball (σ : ℂ) 1, z.im = 0 → ∃ u y : ℝ, u ∈ q.side.ray ∧ z = (u : ℂ) ∧
      y ≠ 0 ∧ q.chart (realPt u) = realPt y ∧ localCoord q.chart z = (y : ℂ) := by
    intro z hz h0
    have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
    have hu : z.re ∈ q.side.ray := by
      refine mem_ray_of_ball ?_
      rw [Metric.mem_ball, hzre, Complex.dist_of_im_eq (by simp), Real.dist_eq] at hz
      simpa using hz
    obtain ⟨y, hy, hc⟩ := chart_real_ray hq.1 hu
    refine ⟨z.re, y, hu, hzre, hy, hc, ?_⟩
    rw [hzre]
    show value (q.chart (realPt z.re)) = _
    rw [hc]; rfl
  have hinjR : InjOn (localCoord q.chart) {z | z ∈ Metric.ball (σ : ℂ) 1 ∧ z.im = 0} := by
    rintro z ⟨hz, hz0⟩ w ⟨hw, hw0⟩ hzw
    obtain ⟨u, y, -, rfl, -, hc, hv⟩ := hreal z hz hz0
    obtain ⟨u', y', -, rfl, -, hc', hv'⟩ := hreal w hw hw0
    have hyy : (y : ℂ) = (y' : ℂ) := by rw [← hv, ← hv', hzw]
    have hinj : InjOn q.chart (closure half) := hq.1.2.2.2.2.1.2
    have := hinj (N9_8.realPt_mem_closure_half u) (N9_8.realPt_mem_closure_half u')
      (by rw [hc, hc']; exact congrArg pt hyy)
    exact OnePoint.coe_injective this
  have hK : ∀ z ∈ QuantumZipper.Hbar ∩ Metric.ball (σ : ℂ) 1,
      localCoord q.chart z ∉ ({0} : Set ℂ) := by
    rintro z ⟨hz, hzb⟩ h0
    rw [mem_singleton_iff] at h0
    rcases (show 0 ≤ z.im from hz).lt_or_eq with hpos | hzero
    · have h : 0 < (localCoord q.chart z).im := h4 ⟨hpos, hzb⟩
      rw [h0] at h
      simp at h
    · obtain ⟨u, y, -, -, hy, -, hv⟩ := hreal z hzb hzero.symm
      exact hy (Complex.ofReal_eq_zero.1 (hv.symm.trans h0))
  obtain ⟨G, hGd, hEq, hbound⟩ := N9_2Koebe.koebe_boundary one_pos h1 h2 h3 h4 h5 hinjR
    (K := {0}) (singleton_nonempty 0) (by simp) hK
  have hσD : (σ : ℂ) ∈ Metric.ball (σ : ℂ) 1 := Metric.mem_ball_self one_pos
  have hval : localCoord q.chart (σ : ℂ) = (x : ℂ) := by
    show value (q.chart (realPt σ)) = _
    rw [hq.2.2.1]; rfl
  rw [Metric.infDist_singleton, dist_zero_right, hval, Complex.norm_real, Real.norm_eq_abs,
    mul_one] at hbound
  have hGx : DifferentiableAt ℂ G σ := hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hσD)
  have hderG : HasDerivAt (fun t : ℝ => (G t).re) (deriv G σ).re σ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt σ hGx.hasDerivAt.comp_ofReal
  have hev : q.atReal =ᶠ[𝓝 σ] fun t : ℝ => (G t).re := by
    have h : ∀ᶠ t : ℝ in 𝓝 σ, (t : ℂ) ∈ Metric.ball (σ : ℂ) 1 :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hσD)
    filter_upwards [h] with t ht
    exact congrArg Complex.re (hEq ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, ht⟩).symm
  have hd' : d = (deriv G σ).re := hder.unique (hderG.congr_of_eventuallyEq hev)
  have hle : d ≤ ‖deriv G σ‖ := by
    rw [hd']; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [he, le_div_iff₀ hd]
  have hκ : 0 ≤ QuantumZipper.CA.Koebe.koebeCovConst := by
    unfold QuantumZipper.CA.Koebe.koebeCovConst; norm_num
  exact (mul_le_mul_of_nonneg_left hle hκ).trans hbound

theorem lowerConst_pos : 0 < QuantumZipper.CA.Koebe.koebeCovConst := by
  unfold QuantumZipper.CA.Koebe.koebeCovConst; norm_num

/-! ### The clear cap -/

variable {h : ℝ}

theorem cap_open (hq : N9_8.ispec c x q) (hh : 0 < h) (hclear : c ∉ N9_2.approaches x h) :
    QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) ⊆ points q.dom := by
  have hofc : q.ofChord c := hq.1
  have hx0 : x ≠ 0 := ne_zero_of_ispec hq
  have hr : 0 < h * |x| := mul_pos hh (abs_pos.2 hx0)
  have hcl : realPt x ∈ closure (onSphere q.dom) := N6_6Region.base_closure hofc hq.2.1
  obtain ⟨z₀, -, hcomp⟩ := hofc.2.2.2.1
  have hsub : points q.dom ⊆ QuantumZipper.H \ c.finiteTrace := by
    rw [hcomp]; exact connectedComponentIn_subset _ _
  have hopen : IsOpen (pt '' Metric.ball (x : ℂ) (h * |x|)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hmem : realPt x ∈ pt '' Metric.ball (x : ℂ) (h * |x|) :=
    ⟨(x : ℂ), Metric.mem_ball_self hr, rfl⟩
  obtain ⟨y, ⟨w, hwb, hwy⟩, ⟨w', hw', hwy'⟩⟩ := mem_closure_iff.1 hcl _ hopen hmem
  have hww : w' = w := OnePoint.coe_injective (hwy'.trans hwy.symm)
  rw [hww] at hw'
  have hcap : QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) ⊆ QuantumZipper.H \ c.finiteTrace :=
    fun v hv => ⟨hv.1, fun hvc => hclear ⟨v, hvc, hv.2⟩⟩
  have hconv : IsPreconnected (QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|)) := by
    have hH : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
    exact (hH.inter (convex_ball _ _)).isPreconnected
  have hwcap : w ∈ QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|) := ⟨(hsub hw').1, hwb⟩
  have h1 := hconv.subset_connectedComponentIn hwcap hcap
  have h2 : connectedComponentIn (H \ c.finiteTrace) z₀ = connectedComponentIn (H \ c.finiteTrace) w :=
    connectedComponentIn_eq (by rw [← hcomp]; exact hw')
  rw [hcomp, h2]
  exact h1

/-- A real point of a clear cap lies on the base of the pocket. -/
theorem cap_real (hq : N9_8.ispec c x q) (hh : 0 < h) (hclear : c ∉ N9_2.approaches x h) {t : ℝ}
    (ht : (t : ℂ) ∈ Metric.ball (x : ℂ) (h * |x|)) : realPt t ∈ q.base := by
  have hofc : q.ofChord c := hq.1
  have hopen := cap_open hq hh hclear
  have hcl : realPt t ∈ closure (onSphere q.dom) := by
    have h1 : (t : ℂ) ∈ closure (QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_ball.mem_nhds ht |> Metric.mem_nhds_iff.1
      set m := min ε δ / 2 with hm
      have hm0 : 0 < m := by rw [hm]; have := lt_min hε hδ; linarith
      have hdist : dist ((t : ℂ) + (m : ℂ) * Complex.I) (t : ℂ) = m := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
      have hlt : m < min ε δ := by rw [hm]; have := lt_min hε hδ; linarith
      refine ⟨(t : ℂ) + (m : ℂ) * Complex.I, ⟨?_, hδb ?_⟩, ?_⟩
      · show 0 < ((t : ℂ) + (m : ℂ) * Complex.I).im
        simpa using hm0
      · rw [Metric.mem_ball, hdist]; exact hlt.trans_le (min_le_right _ _)
      · rw [dist_comm, hdist]; exact hlt.trans_le (min_le_left _ _)
    have h2 : pt (t : ℂ) ∈ pt '' closure (QuantumZipper.H ∩ Metric.ball (x : ℂ) (h * |x|)) :=
      mem_image_of_mem _ h1
    exact closure_mono (image_mono hopen) (image_closure_subset_closure_image
      OnePoint.continuous_coe h2)
  rcases N6_6Region.closed_cases hofc hcl with h1 | h1 | ⟨s, hs, hst⟩
  · obtain ⟨w, hw, hwt⟩ := h1
    have hwt' : w = (t : ℂ) := OnePoint.coe_injective hwt
    have h3 := N9_8.dom_subset hofc hw
    rw [hwt'] at h3
    exact absurd (show 0 < ((t : ℝ) : ℂ).im from h3.1) (by simp)
  · exact h1
  · refine absurd ⟨(t : ℂ), ?_, ht⟩ hclear
    show pt (t : ℂ) ∈ c.trace
    exact ⟨s, ⟨hofc.1.trans hs.1, hs.2.trans hofc.2.2.1⟩, hst⟩

theorem cap_closed (hq : N9_8.ispec c x q) (hh : 0 < h) (hclear : c ∉ N9_2.approaches x h) :
    ∀ z ∈ QuantumZipper.Hbar ∩ Metric.ball (x : ℂ) (h * |x|), ∃ u ∈ closure half,
      q.chart u = pt z ∧ u ≠ pole ∧ u ≠ pt 0 ∧
      (0 < z.im → u ∈ half) ∧ (z.im = 0 → u ∈ q.side.physicalRay) := by
  intro z hz
  have hofc : q.ofChord c := hq.1
  have h0half : (pt 0 : Sph) ∉ half := fun h0 => by
    have := N17_2Chart.mem_half.1 h0
    simp at this
  rcases (show 0 ≤ z.im from hz.1).lt_or_eq with hzpos | hzero
  · have hzdom : z ∈ points q.dom := cap_open hq hh hclear ⟨hzpos, hz.2⟩
    have hbij := hofc.2.2.2.2.1.1.1.1.2.2.1
    obtain ⟨u, hu, hqu⟩ := hbij.surjOn (show pt z ∈ onSphere q.dom from ⟨z, hzdom, rfl⟩)
    refine ⟨u, subset_closure hu, hqu, ?_, ?_, fun _ => hu, fun h0 => absurd h0 hzpos.ne'⟩
    · obtain ⟨v, -, rfl⟩ := hu
      exact OnePoint.coe_ne_infty v
    · rintro rfl
      exact h0half hu
  · have hzre : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using hzero
    have hbase : realPt z.re ∈ q.base := cap_real hq hh hclear (by rw [hzre]; exact hz.2)
    obtain ⟨u, hu, hqu⟩ := hbase
    obtain ⟨t, ht, rfl⟩ := hu
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp [Side.ray] at ht
    refine ⟨realPt t, N9_8.realPt_mem_closure_half t, ?_, OnePoint.coe_ne_infty _, ?_,
      fun h0 => absurd hzero.symm h0.ne', fun _ => ⟨t, ht, rfl⟩⟩
    · rw [hqu]; unfold realPt; rw [hzre]
    · intro h0
      exact ht0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h0))

theorem cap_inverse (hq : N9_8.ispec c x q) (hh : 0 < h) (hclear : c ∉ N9_2.approaches x h) :
    let f := localCoord (InverseOn q.chart (closure half))
    let D := Metric.ball (x : ℂ) (h * |x|)
    DifferentiableOn ℂ f (QuantumZipper.H ∩ D) ∧ ContinuousOn f (QuantumZipper.Hbar ∩ D) ∧
    (∀ z ∈ D, z.im = 0 → (f z).im = 0) ∧
    MapsTo f (QuantumZipper.H ∩ D) QuantumZipper.H ∧ InjOn f (QuantumZipper.H ∩ D) ∧
    InjOn f {z | z ∈ D ∧ z.im = 0} ∧
    ∀ z ∈ QuantumZipper.Hbar ∩ D, f z ≠ 0 := by
  intro f D
  have hofc : q.ofChord c := hq.1
  have hstrip := hofc.2.2.2.2.1
  have hinj : InjOn q.chart (closure half) := hstrip.2
  have hcont : ContinuousOn q.chart (closure half) := hstrip.1.1.2
  set g := InverseOn q.chart (closure half) with hg
  have hginv : ∀ u ∈ closure half, g (q.chart u) = u := by
    intro u hu
    have hex : ∃ v, v ∈ closure half ∧ q.chart v = q.chart u := ⟨u, hu, rfl⟩
    have h1 := Classical.epsilon_spec hex
    exact hinj h1.1 hu h1.2
  have key : ∀ z ∈ QuantumZipper.Hbar ∩ D, ∃ u ∈ closure half,
      q.chart u = pt z ∧ u ≠ pole ∧ u ≠ pt 0 ∧ (0 < z.im → u ∈ half) ∧
      (z.im = 0 → u ∈ q.side.physicalRay) ∧ g (pt z) = u ∧ pt (f z) = u := by
    intro z hz
    obtain ⟨u, hu, h1, h2, h3, h4, h5⟩ := cap_closed hq hh hclear z hz
    have hgu : g (pt z) = u := by rw [← h1]; exact hginv u hu
    refine ⟨u, hu, h1, h2, h3, h4, h5, hgu, ?_⟩
    show pt (value (g (pt z))) = u
    rw [hgu]; exact N17_2Chart.pt_value h2
  have hHbar : QuantumZipper.H ∩ D ⊆ QuantumZipper.Hbar ∩ D := fun z hz =>
    ⟨(show 0 < z.im from hz.1).le, hz.2⟩
  have hreal : ∀ z ∈ D, z.im = 0 → z ∈ QuantumZipper.Hbar ∩ D := fun z hz h0 =>
    ⟨le_of_eq h0.symm, hz⟩
  have hrec : ∀ z₁ ∈ QuantumZipper.Hbar ∩ D, ∀ z₂ ∈ QuantumZipper.Hbar ∩ D, f z₁ = f z₂ → z₁ = z₂ := by
    intro z₁ h1 z₂ h2 he
    obtain ⟨u₁, -, hq1, -, -, -, -, -, hf1⟩ := key z₁ h1
    obtain ⟨u₂, -, hq2, -, -, -, -, -, hf2⟩ := key z₂ h2
    have hu : u₁ = u₂ := by rw [← hf1, ← hf2, he]
    exact OnePoint.coe_injective (show pt z₁ = pt z₂ by rw [← hq1, ← hq2, hu])
  have hmaps : MapsTo f (QuantumZipper.H ∩ D) QuantumZipper.H := by
    intro z hz
    obtain ⟨u, -, -, -, -, h4, -, -, hf1⟩ := key z (hHbar hz)
    have h1 : pt (f z) ∈ half := by rw [hf1]; exact h4 hz.1
    exact N17_2Chart.mem_half.1 h1
  have hUopen : IsOpen (QuantumZipper.H ∩ D) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  refine ⟨?_, ?_, ?_, hmaps, fun z₁ h1 z₂ h2 => hrec z₁ (hHbar h1) z₂ (hHbar h2),
    fun z₁ h1 z₂ h2 => hrec z₁ (hreal z₁ h1.1 h1.2) z₂ (hreal z₂ h2.1 h2.2), ?_⟩
  · have hpole : pole ∉ onSphere q.dom := by
      rintro ⟨v, -, hv⟩
      exact OnePoint.coe_ne_infty v hv
    have hconf := N17_2Chart.conformal hpole hstrip
    have hφf : ∀ w ∈ QuantumZipper.H ∩ D, localCoord q.chart (f w) = w := by
      intro w hw
      obtain ⟨u, -, hq1, -, -, -, -, -, hf1⟩ := key w (hHbar hw)
      show value (q.chart (pt (f w))) = w
      rw [hf1, hq1]; rfl
    have hleft : ∀ z ∈ QuantumZipper.H, f (localCoord q.chart z) = z := by
      intro z hz
      have h1 : q.chart (pt z) = pt (localCoord q.chart z) := N17_2Chart.chart_pt hpole hstrip hz
      show value (g (pt (localCoord q.chart z))) = z
      rw [← h1, hginv _ (subset_closure (N17_2Chart.mem_half.2 hz))]; rfl
    have hHopen : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hdiff := SmallGammaGeodesics.CC.differentiableOn_leftInv hHopen hconf.1 hconf.2.injOn hleft
    refine hdiff.mono fun w hw => ?_
    exact ⟨f w, hmaps hw, hφf w hw⟩
  · have hgcont : ContinuousOn g (q.chart '' closure half) := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨q.chart '' (closure half ∩ t),
        ((isClosed_closure.inter ht).isCompact.image_of_continuousOn
          (hcont.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, u, hu, rfl⟩
        rw [mem_preimage, hginv u hu] at hy
        exact ⟨⟨u, ⟨hu, hy⟩, rfl⟩, u, hu, rfl⟩
      · rintro ⟨⟨u, ⟨hu, hut⟩, rfl⟩, hy⟩
        refine ⟨?_, hy⟩
        rw [mem_preimage, hginv u hu]; exact hut
    have hmapsg : MapsTo pt (QuantumZipper.Hbar ∩ D) (q.chart '' closure half) := by
      intro z hz
      obtain ⟨u, hu, hq1, -⟩ := key z hz
      exact ⟨u, hu, hq1⟩
    have h1 : ContinuousOn (fun z => g (pt z)) (QuantumZipper.Hbar ∩ D) :=
      hgcont.comp OnePoint.continuous_coe.continuousOn hmapsg
    intro z hz
    obtain ⟨u, -, -, hupole, -, -, -, hgu, -⟩ := key z hz
    have hval : ContinuousAt value (g (pt z)) := by
      rw [hgu, ← N17_2Chart.pt_value hupole]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact hval.comp_continuousWithinAt (f := fun z => g (pt z)) (h1 z hz)
  · intro z hz h0
    obtain ⟨u, -, -, -, -, -, h5, -, hf1⟩ := key z (hreal z hz h0)
    obtain ⟨t, -, ht⟩ := h5 h0
    have h1 : f z = (t : ℂ) := OnePoint.coe_injective (hf1.trans ht.symm)
    rw [h1]; exact Complex.ofReal_im t
  · intro z hz h0
    obtain ⟨u, -, -, -, h3, -, -, -, hf1⟩ := key z hz
    exact h3 (by rw [← hf1, h0])

/-- **Upper bound.** When the cap of relative radius `h` at `x` is clear, the side derivative is at
most `48 / h`. -/
theorem sideD_upper (hq : N9_8.ispec c x q) (hh : 0 < h) (hclear : c ∉ N9_2.approaches x h) :
    sideD c x ≤ 48 / h := by
  rw [N6_6.sideD_eq hq]
  exact N9_3.OmittedZero (ne_zero_of_ispec hq) hh (cap_inverse hq hh hclear)

end IGBlueprint.Lib.N10_6
