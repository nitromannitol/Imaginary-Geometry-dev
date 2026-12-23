import IGBlueprint.Lib.N46_1SideCore
import IGBlueprint.Lib.N46_1SideWindow
import IGBlueprint.Lib.N46_1SideLocal
import IGBlueprint.Lib.N46_1SlitReal
import IGBlueprint.Lib.N46_1ArcChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! 46.1, piece D: the value of the flow-line field beside a sub-arc of a wall. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N46_1

open MeasureTheory Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open QuantumZipper (H)
open Complex (I)

/-- A map reflecting the upper half disk into the disk has nonzero derivative on the axis. -/
theorem bdry_deriv_ne {h : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ h (ball 0 ρ))
    (hre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → ‖h w‖ = 1)
    (hup : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → ‖h w‖ < 1) : deriv h 0 ≠ 0 := by
  intro hder
  have h0B : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have h01 : ‖h 0‖ = 1 := hre 0 h0B rfl
  have h00 : h 0 ≠ 0 := norm_pos_iff.1 (by rw [h01]; exact one_pos)
  have han : AnalyticAt ℂ h 0 := hd.analyticAt (isOpen_ball.mem_nhds h0B)
  set k : ℂ → ℂ := fun z => -I * Complex.log (h z / h 0) with hk
  have hslit : h 0 / h 0 ∈ Complex.slitPlane := by
    rw [div_self h00]; exact Complex.one_mem_slitPlane
  have hka : AnalyticAt ℂ k 0 :=
    analyticAt_const.mul ((han.div analyticAt_const h00).clog hslit)
  have hk0 : k 0 = 0 := by simp [hk, div_self h00]
  have hkd : HasDerivAt k 0 0 := by
    have h1 : HasDerivAt h 0 0 := by
      have h3 := han.differentiableAt.hasDerivAt
      rwa [hder] at h3
    have h2 := ((h1.div_const (h 0)).clog hslit).const_mul (-I)
    exact h2.congr_deriv (by simp)
  have him : ∀ z, (k z).im = -Real.log ‖h z‖ := fun z => by
    simp [hk, Complex.log_re, norm_div, h01, Complex.mul_im]
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 ∧ z ∈ ball (0 : ℂ) ρ :=
    (han.continuousAt.eventually_ne h00).and (isOpen_ball.mem_nhds h0B)
  have hpos : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 < (k z).im := by
    filter_upwards [hne] with z hz hzi
    rw [him, neg_pos]
    exact Real.log_neg (norm_pos_iff.2 hz.1) (hup z hz.2 hzi)
  have hreal : ∀ᶠ z in 𝓝 (0 : ℂ), z.im = 0 → (k z).im = 0 := by
    filter_upwards [hne] with z hz hzi
    rw [him, hre z hz.2 hzi, Real.log_one, neg_zero]
  have hray : ∀ θ : ℝ, Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (θ * I)) (𝓝[>] 0) (𝓝 0) :=
    fun θ => by
      have hc : Continuous fun t : ℝ => (t : ℂ) * Complex.exp (θ * I) := by fun_prop
      exact (hc.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hrayim : ∀ θ : ℝ, 0 < θ → θ < π → ∀ t : ℝ, 0 < t →
      0 < ((t : ℂ) * Complex.exp (θ * I)).im := fun θ h1 h2 t ht => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have hnz : ¬∀ᶠ z in 𝓝 (0 : ℂ), k z = 0 := by
    intro hz
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
      filter_upwards [(hray (π / 2)).eventually hz, (hray (π / 2)).eventually hpos,
        self_mem_nhdsWithin] with t h1 h2 ht
      have h3 := h2 (hrayim (π / 2) (by positivity) (by linarith [Real.pi_pos]) t ht)
      rw [h1] at h3
      exact lt_irrefl _ h3
    exact h1.exists.elim fun _ h => h
  obtain ⟨m, g, hg, hg0, hfac⟩ := hka.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  simp only [sub_zero, smul_eq_mul] at hfac
  have hm0 : m ≠ 0 := by
    intro e
    have h1 := hfac.self_of_nhds
    rw [e, hk0, pow_zero, one_mul] at h1
    exact hg0 h1.symm
  have hm1 : m ≠ 1 := by
    intro e
    have h1 : HasDerivAt (fun z => z * g z) (1 * g 0 + 0 * deriv g 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
    have h2 : HasDerivAt k (1 * g 0 + 0 * deriv g 0) 0 := by
      refine h1.congr_of_eventuallyEq (hfac.mono fun z hz => ?_)
      rw [hz, e, pow_one]
    have h3 := h2.unique hkd
    simp only [one_mul, zero_mul, add_zero] at h3
    exact hg0 h3
  have hm : 2 ≤ m := by omega
  -- the leading coefficient is real
  have hgim : (g 0).im = 0 := by
    have h1 : Tendsto (fun t : ℝ => (g ((t : ℂ) * Complex.exp ((0 : ℝ) * I))).im) (𝓝[>] 0)
        (𝓝 (g 0).im) :=
      (Complex.continuous_im.tendsto _).comp (hg.continuousAt.tendsto.comp (hray 0))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (g ((t : ℂ) * Complex.exp ((0 : ℝ) * I))).im = 0 := by
      filter_upwards [(hray 0).eventually hfac, (hray 0).eventually hreal,
        self_mem_nhdsWithin] with t h1 h2 ht
      have htp : (0 : ℝ) < t := ht
      have e : (t : ℂ) * Complex.exp ((0 : ℝ) * I) = (t : ℂ) := by simp
      rw [e] at h1 h2 ⊢
      have h3 := h2 (Complex.ofReal_im t)
      rw [h1, ← Complex.ofReal_pow, Complex.im_ofReal_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ htp.ne')
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h => h.symm))
  have hgre : (g 0).re ≠ 0 := fun e => hg0 (Complex.ext e hgim)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨θ, hθ0, hθπ, hsin⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < π ∧ (g 0).re * Real.sin (m * θ) < 0 := by
    have hm' : (0 : ℝ) < m := by linarith
    have hpi := Real.pi_pos
    rcases lt_or_gt_of_ne hgre with h1 | h1
    · refine ⟨π / 2 / m, by positivity, ?_, ?_⟩
      · rw [div_lt_iff₀ hm']; nlinarith
      · rw [mul_div_cancel₀ _ hm'.ne', Real.sin_pi_div_two, mul_one]
        exact h1
    · refine ⟨3 * π / 2 / m, by positivity, ?_, ?_⟩
      · rw [div_lt_iff₀ hm']; nlinarith
      · rw [mul_div_cancel₀ _ hm'.ne', show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi,
          Real.sin_pi_div_two]
        linarith
  have h1 : Tendsto (fun t : ℝ => (Complex.exp ((m * θ : ℝ) * I)
        * g ((t : ℂ) * Complex.exp (θ * I))).im) (𝓝[>] 0)
      (𝓝 (Complex.exp ((m * θ : ℝ) * I) * g 0).im) :=
    (Complex.continuous_im.tendsto _).comp
      ((hg.continuousAt.tendsto.comp (hray θ)).const_mul _)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (Complex.exp ((m * θ : ℝ) * I)
      * g ((t : ℂ) * Complex.exp (θ * I))).im := by
    filter_upwards [(hray θ).eventually hfac, (hray θ).eventually hpos,
      self_mem_nhdsWithin] with t h1 h2 ht
    have htp : (0 : ℝ) < t := ht
    have h3 := h2 (hrayim θ hθ0 hθπ t htp)
    have e : ((t : ℂ) * Complex.exp (θ * I)) ^ m
        = ((t ^ m : ℝ) : ℂ) * Complex.exp ((m * θ : ℝ) * I) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [h1, e, mul_assoc, Complex.im_ofReal_mul] at h3
    exact (pos_of_mul_pos_right h3 (pow_nonneg htp.le _)).le
  have h3 := ge_of_tendsto h1 h2
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hgim,
    mul_zero, zero_add] at h3
  linarith [mul_comm (g 0).re (Real.sin (m * θ))]

theorem diskPiece_mono {φ : ℂ → ℂ} {r δ : ℝ} (h : DiskPiece φ δ) (hr : 0 < r) (hrδ : r ≤ δ) :
    DiskPiece φ r :=
  ⟨hr, h.diff.mono (ball_subset_ball hrδ), h.inj.mono (ball_subset_ball hrδ),
    fun w hw => h.real w (ball_subset_ball hrδ hw),
    fun w hw => h.upper w (ball_subset_ball hrδ hw)⟩

theorem diskPiece_of_reflect {φ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ φ (ball 0 ρ))
    (hre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1)
    (hup : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1) : ∃ δ ≤ ρ, DiskPiece φ δ := by
  have hn := bdry_deriv_ne hρ hd hre hup
  have han : AnalyticAt ℂ φ 0 := hd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hs := han.hasStrictDerivAt
  obtain ⟨ε, hε, hli⟩ := Metric.eventually_nhds_iff_ball.1 (hs.eventually_left_inverse hn)
  refine ⟨min ε ρ, min_le_right _ _, lt_min hε hρ,
    hd.mono (ball_subset_ball (min_le_right _ _)), ?_,
    fun w hw => hre w (ball_subset_ball (min_le_right _ _) hw),
    fun w hw => hup w (ball_subset_ball (min_le_right _ _) hw)⟩
  intro a ha b hb hab
  rw [← hli a (ball_subset_ball (min_le_left _ _) ha),
    ← hli b (ball_subset_ball (min_le_left _ _) hb), hab]

/-- The facts on a slit chart used beside the wall. It has one interior pole. -/
theorem slit_data {v : ℝ → ℂ} (hv : Continuous v) {σ₁ σ₂ : ℝ} (h12 : σ₁ < σ₂) {c : Curve}
    (hcdef : c = Curve.ofFun fun t => pt (v (σ₁ + t * (σ₂ - σ₁))))
    (hs : c.Simple) (hp : pole ∉ c.trace) :
    ∃ z₀ : ℂ, 0 < z₀.im ∧ InjOn (fun z => localCoord c.slitChart z) (H \ {z₀}) ∧
      (∀ z : ℂ, 0 ≤ z.im → z ≠ z₀ → c.slitChart (pt z) ≠ pole) ∧
      (∀ z : ℂ, 0 ≤ z.im → c.slitChart (pt z) ≠ pole →
        ContinuousWithinAt (fun z => localCoord c.slitChart z) {z | 0 ≤ z.im} z) ∧
      ∀ z ∈ H, z ≠ z₀ → ∀ t ∈ Icc σ₁ σ₂, localCoord c.slitChart z ≠ v t := by
  set r0 : RawCurve := ⟨fun u : unitInterval => pt (v (σ₁ + (u : ℝ) * (σ₂ - σ₁))),
    OnePoint.continuous_coe.comp (hv.comp (by fun_prop))⟩ with hr0
  have hcr : c = Curve.ofRaw r0 := by
    rw [hcdef]
    exact N17_2Chart.ofFun_eq fun u => rfl
  have htr : c.trace = range r0 := by rw [hcr]; exact N4_1.trace_ofRaw r0
  have S := N46_2Fin.slit_spec hs hp
  set F := c.slitChart with hF
  have hE : Extended F half c.traceᶜ := S.1
  have hbij : BijOn F half c.traceᶜ := hE.1.2.2.1
  obtain ⟨w, ⟨z₀, hz₀, rfl⟩, hw⟩ := hbij.surjOn (show pole ∈ c.traceᶜ from hp)
  have hhalf : ∀ z ∈ H, pt z ∈ (half : Set Sph) := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ H, z ≠ z₀ → F (pt z) ≠ pole := fun z hz hne h => by
    exact hne (OnePoint.coe_injective (hbij.injOn (hhalf z hz) (hhalf z₀ hz₀) (h.trans hw.symm)))
  have hreal : ∀ z : ℂ, z.im = 0 → F (pt z) ≠ pole := fun z hz => by
    have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    rw [e]
    exact slit_ne_pole hE hp z.re
  refine ⟨z₀, hz₀, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have h1 := N46_2Fin.pt_val (hnp a ha.1 ha.2)
    have h2 := N46_2Fin.pt_val (hnp b hb.1 hb.2)
    have h3 : F (pt a) = F (pt b) := by
      rw [← h1, ← h2]
      exact congrArg pt hab
    exact OnePoint.coe_injective (hbij.injOn (hhalf a ha.1) (hhalf b hb.1) h3)
  · intro z hz hne
    rcases hz.lt_or_eq with h | h
    · exact hnp z h hne
    · exact hreal z h.symm
  · intro z hz hnz
    have h1 : ContinuousOn (fun y : ℂ => F (pt y)) {y | 0 ≤ y.im} :=
      hE.2.comp OnePoint.continuous_coe.continuousOn fun y hy => N46_2Fin.pt_mem_closure hy
    exact (N46_2Fin.contAt_value hnz).comp_continuousWithinAt (f := fun y : ℂ => F (pt y))
      (h1 z hz)
  · intro z hz hne t ht e
    have h1 : F (pt z) ∈ c.traceᶜ := hbij.mapsTo (hhalf z hz)
    have h2 : F (pt z) = pt (v t) := by
      rw [← N46_2Fin.pt_val (hnp z hz hne)]
      exact congrArg pt e
    refine h1 ?_
    rw [h2, htr]
    have hd : 0 < σ₂ - σ₁ := sub_pos.2 h12
    refine ⟨⟨(t - σ₁) / (σ₂ - σ₁), div_nonneg (sub_nonneg.2 ht.1) hd.le,
      (div_le_one hd).2 (by linarith [ht.2])⟩, ?_⟩
    change pt (v (σ₁ + (t - σ₁) / (σ₂ - σ₁) * (σ₂ - σ₁))) = pt (v t)
    rw [div_mul_cancel₀ _ hd.ne']
    ring_nf

/-- A point of a transient simple ray is only approached by nearby times. -/
theorem ray_near {η : ℝ → ℂ} (hc : Continuous η) (hi : Function.Injective η) (hne : ∀ t, η t ≠ 0)
    (htop : Tendsto η atTop (Bornology.cobounded ℂ)) (hbot : Tendsto η atBot (𝓝 0)) (t₀ : ℝ)
    {J : Set ℝ} (hJ : J ∈ 𝓝 t₀) : ∃ ε > 0, ∀ t, ‖η t - η t₀‖ < ε → t ∈ J := by
  have h0 : 0 < ‖η t₀‖ := norm_pos_iff.2 (hne t₀)
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_norm_atTop_iff_cobounded.2 htop).eventually_ge_atTop (‖η t₀‖ + 1))
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (hbot.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ‖η t₀‖ / 2 by
      rw [norm_zero]; exact half_pos h0)))
  have hK : IsCompact (Icc a b \ interior J) := isCompact_Icc.diff isOpen_interior
  have hnot : η t₀ ∉ η '' (Icc a b \ interior J) := by
    rintro ⟨t, ht, e⟩
    rw [hi e] at ht
    exact ht.2 (mem_interior_iff_mem_nhds.2 hJ)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hK.image hc).isClosed.isOpen_compl _ hnot
  refine ⟨min ε (min 1 (‖η t₀‖ / 2)), lt_min hε (lt_min one_pos (half_pos h0)), fun t ht => ?_⟩
  have h1 : ‖η t - η t₀‖ < 1 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : ‖η t - η t₀‖ < ‖η t₀‖ / 2 := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htb : t ≤ b := by
    by_contra h
    have h3 := hb t (not_le.1 h).le
    have h4 := norm_le_norm_add_norm_sub' (η t) (η t₀)
    linarith
  have hta : a ≤ t := by
    by_contra h
    have h3 := ha t (not_le.1 h).le
    have h4 := norm_le_norm_add_norm_sub' (η t₀) (η t)
    rw [norm_sub_rev] at h4
    linarith
  by_contra h
  refine hsub (show η t ∈ ball (η t₀) ε by
    rw [mem_ball_iff_norm]; exact ht.trans_le (min_le_left _ _)) ?_
  exact ⟨t, ⟨⟨hta, htb⟩, fun h' => h (interior_subset h')⟩, rfl⟩

/-- A chart of the disk beside the real point `a` of the slit. -/
def WallChart (e : PlaneRay) (s : ℝ) (q φ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ r, DiskPiece φ r ∧ ∀ w ∈ halfDisk r, φ w ≠ 0 ∧
    localCoord (e.inv s) (φ w) = Complex.exp (q (w + a))

theorem real_mem_closure_halfDisk {r x : ℝ} (hx : x ∈ Ioo (-r) r) :
    (x : ℂ) ∈ closure (halfDisk r) := by
  have hc : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
  have h0 : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) :=
    (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [h0.eventually (isOpen_ball.mem_nhds (sc_ofReal_ball.2 hx)),
    self_mem_nhdsWithin] with t ht htp
  refine ⟨?_, ht⟩
  change 0 < ((x : ℂ) + t * I).im
  simpa using htp

theorem wallChart_agree {e : PlaneRay} (hg : e.generated) {s a : ℝ} {q φ ψ : ℂ → ℂ}
    (h1 : WallChart e s q φ a) (h2 : WallChart e s q ψ a) : φ 0 = ψ 0 := by
  obtain ⟨r, hr, h1⟩ := h1
  obtain ⟨r', hr', h2⟩ := h2
  set δ := min r r' with hδ
  have hδ0 : 0 < δ := lt_min hr.pos hr'.pos
  have hmem : ∀ (χ : ℂ → ℂ) (ρ : ℝ), DiskPiece χ ρ → ∀ w ∈ halfDisk ρ,
      pt (χ w) ∈ IGBlueprint.disc := fun χ ρ hχ w hw =>
    ⟨χ w, by simpa [D] using hχ.upper w hw.2 hw.1, rfl⟩
  have hbij := (gen_disk hg s).1.1.2.2.1
  have h0 : e.inv s (pt 0) = pole := (gen_disk hg s).2.1
  have heq : EqOn φ ψ (halfDisk δ) := by
    intro w hw
    have hw1 : w ∈ halfDisk r := ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩
    have hw2 : w ∈ halfDisk r' := ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
    have m1 := hmem φ r hr w hw1
    have m2 := hmem ψ r' hr' w hw2
    have hnp : ∀ z : ℂ, z ≠ 0 → pt z ∈ IGBlueprint.disc → e.inv s (pt z) ≠ pole := by
      intro z hz hzm h
      have h00 : pt (0 : ℂ) ∈ IGBlueprint.disc := ⟨0, by simp [D], rfl⟩
      exact hz (OnePoint.coe_injective (hbij.injOn hzm h00 (h.trans h0.symm)))
    have v1 := N46_2Fin.pt_val (hnp _ (h1 w hw1).1 m1)
    have v2 := N46_2Fin.pt_val (hnp _ (h2 w hw2).1 m2)
    have h3 : e.inv s (pt (φ w)) = e.inv s (pt (ψ w)) := by
      rw [← v1, ← v2]
      exact congrArg pt ((h1 w hw1).2.trans (h2 w hw2).2.symm)
    exact OnePoint.coe_injective (hbij.injOn m1 m2 h3)
  have hcl : (0 : ℂ) ∈ closure (halfDisk δ) := by
    simpa using real_mem_closure_halfDisk (r := δ) (x := 0) ⟨by linarith, hδ0⟩
  have : (𝓝[halfDisk δ] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hc : ∀ (χ : ℂ → ℂ) (ρ : ℝ), DiskPiece χ ρ →
      Tendsto χ (𝓝[halfDisk δ] 0) (𝓝 (χ 0)) := fun χ ρ hχ =>
    ((hχ.diff.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hχ.pos))).tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hc φ r hr).congr' ?_) (hc ψ r' hr')
  filter_upwards [self_mem_nhdsWithin] with w hw using heq hw

theorem wallChart_shift {e : PlaneRay} {s a x r : ℝ} {q φ : ℂ → ℂ} (hP : DiskPiece φ r)
    (h : ∀ w ∈ halfDisk r, φ w ≠ 0 ∧ localCoord (e.inv s) (φ w) = Complex.exp (q (w + a)))
    (hx : |x - a| < r) : WallChart e s q (fun w => φ (w + ((x - a : ℝ) : ℂ))) x := by
  set d : ℂ := ((x - a : ℝ) : ℂ) with hd
  have hdn : ‖d‖ = |x - a| := by rw [hd, Complex.norm_real, Real.norm_eq_abs]
  have hmap : ∀ w ∈ ball (0 : ℂ) (r - |x - a|), w + d ∈ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    have := norm_add_le w d
    linarith
  have hdim : d.im = 0 := Complex.ofReal_im _
  refine ⟨r - |x - a|, ⟨sub_pos.2 hx, ?_, ?_, ?_, ?_⟩, fun w hw => ?_⟩
  · exact hP.diff.comp ((differentiable_id.add_const d).differentiableOn) hmap
  · intro u hu w hw huw
    exact add_right_cancel (hP.inj (hmap u hu) (hmap w hw) huw)
  · intro w hw hwi
    exact hP.real _ (hmap w hw) (by rw [Complex.add_im, hwi, hdim, add_zero])
  · intro w hw hwi
    exact hP.upper _ (hmap w hw) (by rw [Complex.add_im, hdim, add_zero]; exact hwi)
  · have h1 := h (w + d) ⟨show 0 < (w + d).im by
      rw [Complex.add_im, hdim, add_zero]; exact hw.1, hmap w hw.2⟩
    have e1 : w + d + (a : ℂ) = w + x := by
      rw [hd]; push_cast; ring
    rwa [e1] at h1

/-- On the real axis the chart reads the point of the wall. -/
theorem wallChart_bdry {e : PlaneRay} (hg : e.generated) {s a r t : ℝ} {q φ : ℂ → ℂ}
    (hP : DiskPiece φ r)
    (h : ∀ w ∈ halfDisk r, φ w ≠ 0 ∧ localCoord (e.inv s) (φ w) = Complex.exp (q (w + a)))
    (ht : t ∈ Ioo (-r) r)
    (hq : ContinuousWithinAt q {z | 0 ≤ z.im} ((t + a : ℝ) : ℂ)) :
    e.inv s (pt (φ t)) = pt (Complex.exp (q ((t + a : ℝ) : ℂ))) := by
  have : (𝓝[halfDisk r] (t : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (real_mem_closure_halfDisk ht)
  have hφt : Tendsto (fun w => pt (φ w)) (𝓝[halfDisk r] (t : ℂ)) (𝓝 (pt (φ t))) :=
    (OnePoint.continuous_coe.tendsto _).comp
      ((hP.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (sc_ofReal_ball.2 ht))).mono_left nhdsWithin_le_nhds)
  have hdisc : ∀ᶠ w in 𝓝[halfDisk r] (t : ℂ), pt (φ w) ∈ IGBlueprint.disc := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ⟨φ w, by simpa [D] using hP.upper w hw.2 hw.1, rfl⟩
  have hmem : pt (φ t) ∈ closure (IGBlueprint.disc) := mem_closure_of_tendsto hφt hdisc
  have h3 : Tendsto (fun w => e.inv s (pt (φ w))) (𝓝[halfDisk r] (t : ℂ))
      (𝓝 (e.inv s (pt (φ t)))) :=
    ((gen_disk hg s).1.2 _ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hφt, hdisc.mono fun w hw => subset_closure hw⟩)
  have h4 : Tendsto (fun w => q (w + a)) (𝓝[halfDisk r] (t : ℂ))
      (𝓝 (q ((t + a : ℝ) : ℂ))) := by
    have e1 : ((t + a : ℝ) : ℂ) = (t : ℂ) + a := Complex.ofReal_add _ _
    refine hq.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [e1]
      exact ((continuous_id.add continuous_const).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change 0 ≤ (w + (a : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact le_of_lt hw.1
  refine tendsto_nhds_unique h3 ?_
  have h5 : Tendsto (fun w => pt (Complex.exp (q (w + a)))) (𝓝[halfDisk r] (t : ℂ))
      (𝓝 (pt (Complex.exp (q ((t + a : ℝ) : ℂ))))) :=
    (OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.tendsto _).comp h4)
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h6 : e.inv s (pt (φ w)) ≠ pole := by
    intro hh
    have h00 : pt (0 : ℂ) ∈ IGBlueprint.disc := ⟨0, by simp [D], rfl⟩
    have hm : pt (φ w) ∈ IGBlueprint.disc := ⟨φ w, by simpa [D] using hP.upper w hw.2 hw.1, rfl⟩
    exact (h w hw).1 (OnePoint.coe_injective
      ((gen_disk hg s).1.1.2.2.1.injOn hm h00 (hh.trans (gen_disk hg s).2.1.symm)))
  rw [← N46_2Fin.pt_val h6]
  exact congrArg pt (h w hw).2.symm

/-- **D.** The value of the wall's field beside a sub-arc, on the side the half disk lies. -/
theorem side_value (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    ∃ κ : Bool → ℝ, ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (σ₁ σ₂ : ℝ) (y r : ℚ) (s : ℕ) (φ : ℂ → ℂ),
      let S := wallSheet p x.rep n
      let c := subArc S σ₁ σ₂
      let f := markChart c y
      σ₁ < σ₂ → Icc σ₁ σ₂ ⊆ S.I → σ₂ < (s : ℝ) → Admissible c y r → Clear S c y r σ₁ σ₂ →
      ArcChart r φ →
      (∀ w ∈ halfDisk r, φ w ≠ 0 ∧ localCoord ((wallRay p x.rep).inv s) (φ w) = Complex.exp (f w)) →
      ∀ α : ℂ → ℝ, Lift (halfDisk r) f α → α (r/2*Complex.I) = (deriv f (r/2*Complex.I)).arg →
      ∀ L : ℂ → ℂ → ℝ, SidedLift f r L →
      ∀ x₁ x₂ : ℝ, x₁ ∈ Ioo (-(r:ℝ)) r → x₂ ∈ Ioo (-(r:ℝ)) r → x₁ < x₂ →
      ∀ t₁ t₂ : ℝ, t₁ ∈ S.I → t₂ ∈ S.I → f x₁ = S.pos t₁ → f x₂ = S.pos t₂ →
      ∀ x' ∈ Ioo (-(r:ℝ)) r,
        Tendsto (fun w => wallMean p x.rep s (φ w)
              + (wallRay p x.rep).chartTerm p s (Complex.exp (f w)) - π/2*p.σ
              - (p.A+p.σ)*(f w).im - p.b*(f w).re - p.σ*α w)
          (𝓝[halfDisk r] (x' : ℂ))
          (𝓝 (κ (decide (0 < y)) + p.σ*(S.arg (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + S.offset)) := by
  have hpg : p.good := hp.2.2.1
  refine ⟨fun b => if b then -lam p.q else lam p.q - π * p.σ, ?_⟩
  filter_upwards [ae_wall_fine hK hp (π / 2)] with x hx
  intro n σ₁ σ₂ y r s φ S c f h12 _ h2s hadm _ harc hchart α hα hα0 L hL x₁ x₂ hx₁ hx₂ h12x
    t₁ t₂ _ _ hf1 hf2 x' hx'
  obtain ⟨hfine, hi, htop⟩ := hx
  change N29_7Fin.Fine (wallRay p x.rep) at hfine
  change Function.Injective (wallRay p x.rep).η at hi
  change Tendsto (wallRay p x.rep).η atTop (Bornology.cobounded ℂ) at htop
  set e := wallRay p x.rep with he
  have hline := N29_7Fin.sheet_line hfine p (π/2) n
  have hSp : S.pos = deck n ∘ e.tipLog := hline.2.1
  have hSa : S.arg = arc e := hline.2.2
  have hg := hfine.gen
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hηc : Continuous e.η := (N20_0.continuous_of_generated hg).2
  have hv : Continuous S.pos := by
    rw [hSp]
    have h : deck n ∘ e.tipLog = fun t => e.tipLog t + fullTurn * n * Complex.I := rfl
    rw [h]
    exact hfine.cont.add continuous_const
  have hve : ∀ t, Complex.exp (S.pos t) = e.η t := fun t => by
    rw [hSp, Function.comp_apply, N29_1.exp_deck]
    exact hfine.exp t
  have hvi : Function.Injective S.pos := fun a b hab =>
    hi (by rw [← hve a, ← hve b, hab])
  obtain ⟨hs, hp', hr0, hry, hpole, hinj⟩ := hadm
  have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hry' : (r : ℝ) < |(y : ℝ)| := by exact_mod_cast hry
  have hcdef : c = Curve.ofFun fun t => pt (S.pos (σ₁ + t * (σ₂ - σ₁))) := rfl
  obtain ⟨-, τ, hτc, hτr, hτ0, hτtop, hτbot, hτ⟩ := slit_time hv hvi h12 hcdef hs hp'
  obtain ⟨z₀, hz₀, hqi, hnp, hqc, havoid⟩ := slit_data hv h12 hcdef hs hp'
  set q : ℂ → ℂ := fun z => localCoord c.slitChart z with hq
  have hqx : ∀ u : ℝ, ContinuousWithinAt q {z | 0 ≤ z.im} (u : ℂ) := fun u =>
    hqc _ (by simp) (slit_ne_pole (N46_2Fin.slit_spec hs hp').1 hp' u)
  have hqv : ∀ u : ℝ, q u = S.pos (τ u) := hτ
  have hfq : ∀ w : ℂ, f w = q (w + ((y : ℝ) : ℂ)) := fun _ => rfl
  have hfr : ∀ u : ℝ, f u = S.pos (τ (u + y)) := fun u => by
    rw [hfq, ← Complex.ofReal_add, hqv]
  have hsR : σ₂ < ((s : ℕ) : ℝ) := h2s
  -- the chart at a point of the slit
  have hlocal : ∀ x₀ : ℝ, x₀ ≠ 0 → τ x₀ ∈ Ioo σ₁ σ₂ → ∃ r' φ', DiskPiece φ' r' ∧
      ∀ w ∈ halfDisk r', φ' w ≠ 0 ∧
        localCoord (e.inv s) (φ' w) = Complex.exp (q (w + x₀)) := by
    intro x₀ hx0 hτx
    have hJ : Ioo σ₁ σ₂ ∩ {t | ‖S.pos t - S.pos (τ x₀)‖ < 1} ∈ 𝓝 (τ x₀) := by
      refine inter_mem (isOpen_Ioo.mem_nhds hτx) ?_
      have h1 : ContinuousAt (fun t => ‖S.pos t - S.pos (τ x₀)‖) (τ x₀) :=
        (hv.sub continuous_const).norm.continuousAt
      exact h1.eventually (gt_mem_nhds (by simp))
    obtain ⟨ε₁, hε₁, hnear⟩ := ray_near hηc hi hfine.ne htop h0 (τ x₀) hJ
    have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x₀ : ℂ),
        ‖q z - q x₀‖ < 1 ∧ ‖Complex.exp (q z) - e.η (τ x₀)‖ < ε₁ := by
      have a1 : Tendsto (fun z => ‖q z - q x₀‖) (𝓝[{z : ℂ | 0 ≤ z.im}] (x₀ : ℂ)) (𝓝 0) := by
        have := (Tendsto.sub_const (hqx x₀).tendsto (q x₀)).norm
        simpa using this
      have a2 : Tendsto (fun z => ‖Complex.exp (q z) - e.η (τ x₀)‖)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (x₀ : ℂ)) (𝓝 0) := by
        have h2 : Complex.exp (q x₀) = e.η (τ x₀) := by rw [hqv, hve]
        have := (Tendsto.sub_const ((Complex.continuous_exp.tendsto _).comp (hqx x₀).tendsto)
          (e.η (τ x₀))).norm
        simpa [h2] using this
      exact (a1.eventually (gt_mem_nhds one_pos)).and (a2.eventually (gt_mem_nhds hε₁))
    obtain ⟨δ₁, hδ₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set r' := min (δ₁ / 2) (min (|x₀| / 2) (z₀.im / 2)) with hr'
    have hx0a : 0 < |x₀| := abs_pos.2 hx0
    have hr'0 : 0 < r' := lt_min (half_pos hδ₁) (lt_min (half_pos hx0a) (half_pos hz₀))
    have hr'1 : r' < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hr'2 : r' < |x₀| :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hx0a)
    have hr'3 : r' < z₀.im :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hz₀)
    have hcl : ∀ z ∈ closure (halfDisk r'), 0 ≤ z.im ∧ ‖z‖ ≤ r' := by
      intro z hz
      have h3 : closure (halfDisk r') ⊆ {z : ℂ | 0 ≤ z.im} ∩ closedBall 0 r' :=
        closure_minimal (fun w hw => ⟨(show 0 < w.im from hw.1).le, ball_subset_closedBall hw.2⟩)
          ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
      exact ⟨(h3 hz).1, mem_closedBall_zero_iff.1 (h3 hz).2⟩
    have hne0 : ∀ z ∈ closure (halfDisk r'), z + (x₀ : ℂ) ≠ z₀ := by
      intro z hz h
      have h3 := congrArg Complex.im h
      rw [Complex.add_im, Complex.ofReal_im, add_zero] at h3
      have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      linarith [(hcl z hz).2]
    have hpole' : ∀ z ∈ closure (halfDisk r'), c.slitChart (pt (z + (x₀ : ℂ))) ≠ pole :=
      fun z hz => hnp _ (by simpa using (hcl z hz).1) (hne0 z hz)
    have hclear' : ∀ z ∈ closure (halfDisk r'), ∀ t : ℝ,
        Complex.exp (q (z + x₀)) = Complex.exp (S.pos t) → z.im = 0 ∧ t ∈ Icc σ₁ σ₂ := by
      intro z hz t ht
      rcases (hcl z hz).1.lt_or_eq with hzi | hzi
      · exfalso
        have h3 := h2 (show z + (x₀ : ℂ) ∈ ball (x₀ : ℂ) δ₁ ∩ {z : ℂ | 0 ≤ z.im} from
          ⟨by rw [mem_ball_iff_norm, add_sub_cancel_right]; exact (hcl z hz).2.trans_lt hr'1,
            by simpa using (hcl z hz).1⟩)
        have h4 : t ∈ Ioo σ₁ σ₂ ∩ {t | ‖S.pos t - S.pos (τ x₀)‖ < 1} :=
          hnear t (by rw [← hve t, ← ht]; exact h3.2)
        have h5 : q (z + x₀) = S.pos t :=
          exp_eq_near (c := q x₀) h3.1 (by rw [hqv]; exact h4.2) ht
        exact havoid _ (by
          change 0 < (z + (x₀ : ℂ)).im
          simpa using hzi) (hne0 z hz) t (Ioo_subset_Icc_self h4.1) h5
      · have e1 : z + (x₀ : ℂ) = ((z.re + x₀ : ℝ) : ℂ) :=
          Complex.ext (by simp) (by simp [← hzi])
        rw [e1, hqv] at ht
        have h3 := hi (show e.η (τ (z.re + x₀)) = e.η t by rw [← hve, ← hve, ht])
        exact ⟨hzi.symm, h3 ▸ hτr _⟩
    obtain ⟨φ', ⟨ρ', hρ', hd, hre, hup, -⟩, hid⟩ := ac_core (e := e) hg htop h0 hηc hfine.ne hi
      hv hve h12 hsR hr'0 hr'2 (c := c) hcdef hs hp' (f := fun z => q (z + (x₀ : ℂ))) rfl
      hpole' hclear'
    obtain ⟨δ, -, hP⟩ := diskPiece_of_reflect (hr'0.trans hρ') hd hre hup
    refine ⟨min δ r', φ', diskPiece_mono hP (lt_min hP.pos hr'0) (min_le_left _ _), fun w hw => ?_⟩
    exact hid w ⟨hw.1, ball_subset_ball (min_le_right _ _) hw.2⟩
  -- the boundary point of the disk under a point of the slit
  set B : ℝ → ℂ := fun u => Classical.epsilon fun ζ => ∃ χ, WallChart e s q χ u ∧ χ 0 = ζ with hB
  have hBeq : ∀ (u : ℝ) (χ : ℂ → ℂ), WallChart e s q χ u → B u = χ 0 := by
    intro u χ hχ
    obtain ⟨ψ, hψ, h1⟩ := Classical.epsilon_spec
      (p := fun ζ => ∃ χ, WallChart e s q χ u ∧ χ 0 = ζ) ⟨_, χ, hχ, rfl⟩
    exact h1.symm.trans (wallChart_agree hg hψ hχ)
  have hsep : ∀ u u' : ℝ, u ≠ 0 → u' ≠ 0 → τ u ∈ Ioo σ₁ σ₂ → τ u = τ u' → B u = B u' →
      u = u' := by
    intro u u' hu hu' hτu huu hBu
    by_contra hne
    obtain ⟨r₁, φ₁, hP1, h1⟩ := hlocal u hu hτu
    obtain ⟨r₂, φ₂, hP2, h2⟩ := hlocal u' hu' (huu ▸ hτu)
    refine sep_of_charts (q := q) (G := localCoord (e.inv s)) hz₀ hqi (hqx u) (hqx u') hne
      (by rw [hqv, hqv, huu]) hP1 hP2 (fun w hw => (h1 w hw).2) (fun w hw => (h2 w hw).2) ?_
    rw [← hBeq u φ₁ ⟨r₁, hP1, h1⟩, ← hBeq u' φ₂ ⟨r₂, hP2, h2⟩, hBu]
  have hloc : ∀ x₀ : ℝ, x₀ ≠ 0 → τ x₀ ∈ Ioo σ₁ σ₂ → ∃ δ > 0, ∃ g : ℝ → ℝ,
      ContinuousOn g (ball x₀ δ) ∧ StrictMonoOn g (ball x₀ δ) ∧ ∀ u ∈ ball x₀ δ,
        Vis e s (g u : ℂ) ∧ Psi e s (g u : ℂ) = e.tipLog (τ u)
          ∧ Complex.exp (I * (g u : ℂ)) = B u := by
    intro x₀ hx0 hτx
    obtain ⟨r', φ', hP, hid⟩ := hlocal x₀ hx0 hτx
    obtain ⟨g₀, hg₀c, hg₀m, hg₀e⟩ := circle_lift hP
    have h1 : ∀ᶠ u in 𝓝 x₀, u - x₀ ∈ Ioo (-r') r' ∧ u ≠ 0 ∧ τ u ∈ Ioo σ₁ σ₂ := by
      refine Filter.Eventually.and ?_ ((eventually_ne_nhds hx0).and
        (hτc.continuousAt.eventually (isOpen_Ioo.mem_nhds hτx)))
      have h2 : Tendsto (fun u : ℝ => u - x₀) (𝓝 x₀) (𝓝 0) :=
        (continuous_id.sub continuous_const).tendsto' _ _ (sub_self _)
      exact h2.eventually (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hP.pos, hP.pos⟩)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hgc : ContinuousOn (fun u => g₀ (u - x₀)) (ball x₀ δ) :=
      hg₀c.comp (continuous_id.sub continuous_const).continuousOn fun u hu => (hδs u hu).1
    have hpt : ∀ u ∈ ball x₀ δ, Vis e s (g₀ (u - x₀) : ℂ) ∧
        Complex.exp (Psi e s (g₀ (u - x₀) : ℂ)) = e.η (τ u) := by
      intro u hu
      have ht := (hδs u hu).1
      have e1 : ((u - x₀ + x₀ : ℝ) : ℂ) = u := by rw [sub_add_cancel]
      have h3 := wallChart_bdry hg (s := s) (a := x₀) (q := q) hP hid ht
        (by rw [e1]; exact hqx u)
      rw [e1, hqv, hve, ← hg₀e _ ht] at h3
      have hv' : Vis e s (g₀ (u - x₀) : ℂ) := by
        refine ⟨by simp, ?_⟩
        rw [h3]
        intro h
        exact hfine.ne _ (OnePoint.coe_injective h)
      refine ⟨hv', OnePoint.coe_injective ?_⟩
      exact (inv_exp hg hv').symm.trans h3
    have hPc : ContinuousOn (fun u => Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u)) (ball x₀ δ) := by
      refine ContinuousOn.sub ?_ (hfine.cont.comp hτc).continuousOn
      intro u hu
      refine (Psi_cont hg (hpt u hu).1).comp (f := fun u => (g₀ (u - x₀) : ℂ))
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hgc u hu)) ?_
      intro w _
      change 0 ≤ (g₀ (w - x₀) : ℂ).im
      simp
    have hone : ∀ u ∈ ball x₀ δ,
        Complex.exp (Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u)) = 1 := fun u hu => by
      rw [Complex.exp_sub, (hpt u hu).2, hfine.exp, div_self (hfine.ne _)]
    obtain ⟨k, hk⟩ := arg_const (convex_ball x₀ δ).isPreconnected
      (Complex.continuous_im.comp_continuousOn hPc) (continuousOn_const (c := (0 : ℝ)))
      (z := fun u => Complex.exp (Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u)))
      (fun u _ => sc_argOf_exp _)
      (fun u hu => sc_argOf_pos (by simp [hone u hu]) (by simp [hone u hu]))
    have hdiff : ∀ u ∈ ball x₀ δ,
        Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u) = 2 * π * k * I := by
      intro u hu
      have h3 : (Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u)).re = 0 := by
        have h4 := congrArg norm (hone u hu)
        rwa [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h4
      have h5 : (Psi e s (g₀ (u - x₀) : ℂ) - e.tipLog (τ u)).im = k * (2 * π) := by
        simpa using hk u hu
      refine Complex.ext ?_ ?_
      · rw [h3]; simp
      · rw [h5]; simp; ring
    refine ⟨δ, hδ, fun u => g₀ (u - x₀) + 2 * π * k, hgc.add continuousOn_const, ?_, ?_⟩
    · intro a ha b hb hab
      exact add_lt_add_of_lt_of_le
        (hg₀m (hδs a ha).1 (hδs b hb).1 (sub_lt_sub_right hab _)) le_rfl
    · intro u hu
      have e1 : (((g₀ (u - x₀) + 2 * π * k : ℝ)) : ℂ) = (g₀ (u - x₀) : ℂ) + 2 * π * k := by
        push_cast; ring
      have e2 : Complex.exp (I * ((g₀ (u - x₀) : ℂ) + 2 * π * k))
          = Complex.exp (I * (g₀ (u - x₀) : ℂ)) := by
        rw [mul_add, Complex.exp_add, show I * (2 * (π : ℂ) * k) = k * (2 * π * I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
      · rw [e1, e2]
        exact (hpt u hu).1.2
      · rw [e1, Psi_period]
        linear_combination hdiff u hu
      · have ht := (hδs u hu).1
        have h3 := wallChart_shift (e := e) (s := s) (q := q) (x := u) hP hid
          (by rw [abs_lt]; exact ht)
        rw [e1, e2, hg₀e _ ht, hBeq u _ h3, zero_add]
  -- the sub-arc is crossed once on the mark
  have hτoo : ∀ u ∈ Ioo (-(r : ℝ)) r, τ (u + y) ∈ Ioo σ₁ σ₂ := by
    intro u hu
    have hinj' : InjOn (fun u => τ (u + y)) (Ioo (-(r : ℝ)) r) := by
      intro a ha b hb hab
      have h1 : Complex.exp (f a) = Complex.exp (f b) := by
        rw [hfr, hfr]
        exact congrArg (fun t => Complex.exp (S.pos t)) hab
      exact Complex.ofReal_injective
        (hinj (real_mem_closure_halfDisk ha) (real_mem_closure_halfDisk hb) h1)
    obtain ⟨a, ha1, ha2⟩ := exists_between hu.1
    obtain ⟨b, hb1, hb2⟩ := exists_between hu.2
    have ha : a ∈ Ioo (-(r : ℝ)) r := ⟨ha1, ha2.trans hu.2⟩
    have hb : b ∈ Ioo (-(r : ℝ)) r := ⟨hu.1.trans hb1, hb2⟩
    have hc : ContinuousOn (fun u => τ (u + y)) (Ioo (-(r : ℝ)) r) :=
      (hτc.comp (continuous_id.add continuous_const)).continuousOn
    rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hinj' with h | h
    · have h1 : τ (a + y) < τ (u + y) := h ha hu ha2
      have h2 : τ (u + y) < τ (b + y) := h hu hb hb1
      exact ⟨(hτr _).1.trans_lt h1, h2.trans_le (hτr _).2⟩
    · have h1 : τ (u + y) < τ (a + y) := h ha hu ha2
      have h2 : τ (b + y) < τ (u + y) := h hu hb hb1
      exact ⟨(hτr _).1.trans_lt h2, h1.trans_le (hτr _).2⟩
  -- assemble
  obtain ⟨ρ, hρ, hd, hφi, hre, hup⟩ := harc
  have hfc : ContinuousOn f (closure (halfDisk r)) := by
    have hcl : ∀ z ∈ closure (halfDisk (r : ℝ)), 0 ≤ z.im := fun z hz =>
      closure_minimal (s := halfDisk (r : ℝ)) (t := {z : ℂ | 0 ≤ z.im}) (fun w hw => (show 0 < w.im from hw.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hz
    intro z hz
    have h1 : ContinuousWithinAt q {z | 0 ≤ z.im} (z + ((y : ℝ) : ℂ)) :=
      hqc _ (by simpa using hcl z hz) (hpole z hz)
    refine h1.comp (f := fun w : ℂ => w + ((y : ℝ) : ℂ))
      (continuous_id.add continuous_const).continuousWithinAt fun w hw => ?_
    change 0 ≤ (w + ((y : ℝ) : ℂ)).im
    simpa using hcl w hw
  have hφP : DiskPiece φ r := diskPiece_mono ⟨hr.trans hρ, hd, hφi, hre, hup⟩ hr hρ.le
  have htime : ∀ u ∈ Ioo (-(r : ℝ)) r, ∃ t < ((s : ℕ) : ℝ), f u = deck n (e.tipLog t) := by
    intro u _
    refine ⟨τ (u + y), (hτr _).2.trans_lt hsR, ?_⟩
    rw [hfr, hSp]
    rfl
  have hwin : ∀ u ∈ Ioo (-(r : ℝ)) r, ∀ θ t : ℝ, Complex.exp (I * θ) = φ u → Vis e s θ →
      Psi e s θ = e.tipLog t → f u = deck n (e.tipLog t) →
      if decide (0 < y) then θ + e.U s ∈ Ioo (-(e.X s)) 0
      else θ + e.U s ∈ Ioo 0 (2 * π - e.X s) := by
    intro u hu θ t hθ hvis hP ht
    have ht' : t = τ (u + y) := by
      refine hvi ?_
      rw [← hfr, ht, hSp]
      rfl
    rw [ht'] at hP
    have hua : |u| < (r : ℝ) := abs_lt.2 hu
    have hBu : Complex.exp (I * θ) = B (u + y) := by
      have h1 := wallChart_shift (e := e) (s := s) (q := q) (a := (y : ℝ)) (x := u + y) hφP
        hchart (by rw [add_sub_cancel_right]; exact hua)
      rw [hθ, hBeq _ _ h1, zero_add, add_sub_cancel_right]
    have hy0 : (y : ℝ) ≠ 0 := fun h => by
      rw [h, abs_zero] at hry'
      exact (hr.trans hry').false
    have habs := abs_lt.1 (hua.trans hry')
    have hx0 : u + (y : ℝ) ≠ 0 := fun h => by
      have h1 : |u| = |(y : ℝ)| := by rw [eq_neg_of_add_eq_zero_left h, abs_neg]
      exact (hua.trans hry').ne h1
    have hside := side_of_slit hfine hi h12 hsR hτc hτr hτ0 hτtop hτbot hloc hsep hx0
      (hτoo u hu) hvis hP hBu
    by_cases hy : 0 < y
    · have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
      rw [abs_of_pos hyR] at habs
      simp only [hy, decide_true, if_true]
      exact hside.1 (by linarith [habs.1])
    · have hyR : (y : ℝ) < 0 := lt_of_le_of_ne (by exact_mod_cast (not_lt.1 hy)) hy0
      rw [abs_of_neg hyR] at habs
      simp only [hy, decide_false, Bool.false_eq_true, if_false]
      exact hside.2 (by linarith [habs.2])
  obtain ⟨hLp, hL0⟩ := hL
  rw [← Complex.ofReal_ratCast] at hα0 hL0
  have hcore := side_core hfine hi hpg (s := ((s : ℕ) : ℝ)) (r := (r : ℝ)) (ρ := ρ) hr hρ hd hφi
    hre hup hfc (fun w hw => (hchart w hw).2) hα hα0 hLp hL0 (n := n) htime
    (decide (0 < y)) hwin hx₁ hx₂ h12x (t₁ := t₁) (t₂ := t₂) (by rw [hf1, hSp]; rfl)
    (by rw [hf2, hSp]; rfl) hx'
  rw [hSa]
  exact hcore

end IGBlueprint.Lib.N46_1
