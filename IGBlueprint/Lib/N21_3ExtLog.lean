import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Seeds
import QuantumZipper.Proofs.Complex.BasicsUnivalent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

open SupercriticalConformalCovariance (IsConformalBijection)

/-! # Node 21.3: the normalized exterior logarithms exist

`PlaneRay.extLog e s f` is a choice of a holomorphic logarithm of `f` on the exterior domain that
tends to `0` at infinity. For the two functions of `chartTerm`,
`x · j(x)/eˢ` and `−x² j'(x)/eˢ` with `j = jCoord s`, such logarithms exist
(`exists_extLog_Q`, `exists_extLog_L`), so `extLog` has its specification
(`extLog_Q_spec`, `extLog_L_spec`) and `chartTerm e p s z → b s − π σ` as `z → ∞`
(`tendsto_chartTerm`).

Route: with `g` the reciprocal chart (`g = 1/F` on the punctured disc, `F` the plane chart,
`g(0) = 0`, `g'(0) = e^{-s}`) and `w = j(x)`, the two functions are `1/(eˢ · g(w)/w)` and
`1/(eˢ g'(w))`. Both denominators are holomorphic and nonvanishing on `𝔻` with value `1` at `0`,
so they have holomorphic logarithms on the disc (`exists_log_ball`, from primitives on a disc);
`j(x) → 0` as `x → ∞` by the open mapping theorem for `g` at `0` (`tendsto_jCoord`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- **Holomorphic logarithm on the disc.** -/
theorem exists_log_ball {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hne : ∀ w ∈ ball (0 : ℂ) 1, h w ≠ 0) (h0 : h 0 = 1) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (L w) = h w := by
  have hφ : DifferentiableOn ℂ (fun w => deriv h w / h w) (ball 0 1) :=
    (hd.deriv isOpen_ball).div hd hne
  obtain ⟨G, hG0, hG⟩ := hφ.isExactOn_ball.with_val_at 0 0
  refine ⟨G, fun w hw => (hG w hw).differentiableAt.differentiableWithinAt, hG0, ?_⟩
  set k : ℂ → ℂ := fun w => h w * Complex.exp (-G w) with hkdef
  have hk : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt k 0 w := by
    intro w hw
    have h1 : HasDerivAt h (deriv h w) w :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 := ((hG w hw).neg).cexp
    have h3 := h1.mul h2
    have hm : h w * (deriv h w / h w) = deriv h w := mul_div_cancel₀ _ (hne w hw)
    have h4 : deriv h w * Complex.exp (-G w) + h w * (Complex.exp (-G w) * -(deriv h w / h w))
        = 0 := by linear_combination (-Complex.exp (-G w)) * hm
    exact h3.congr_deriv h4
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    fun w hw => (hk w hw).differentiableAt.differentiableWithinAt
  intro w hw
  have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hkd
    (fun z hz => (hk z hz).deriv) hw (mem_ball_self one_pos)
  simp only [hkdef, h0, hG0, neg_zero, Complex.exp_zero, mul_one] at hc
  have e : Complex.exp (-G w) * Complex.exp (G w) = 1 := by rw [← Complex.exp_add]; simp
  calc Complex.exp (G w) = h w * Complex.exp (-G w) * Complex.exp (G w) := by rw [hc, one_mul]
    _ = h w := by rw [mul_assoc, e, mul_one]

section Chart

variable {e : PlaneRay} {s : ℝ}

theorem exterior_eq (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    chart (e.inv s) '' (puncDisc : Set ℂ) = e.exterior s :=
  (isConformalBijection_chart hf).2.image_eq

theorem jCoord_chart (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : e.jCoord s (chart (e.inv s) w) = w := by
  have hbij := hf.1.1.2.2.1
  show value (InverseOn (e.inv s) disc (pt (chart (e.inv s) w))) = w
  rw [← chart_spec hf hw]
  have hP : ∃ y, y ∈ disc ∧ e.inv s y = e.inv s (pt w) := ⟨pt w, ⟨w, hw.1, rfl⟩, rfl⟩
  obtain ⟨hy, hyeq⟩ := Classical.epsilon_spec hP
  have := hbij.injOn hy ⟨w, hw.1, rfl⟩ hyeq
  unfold InverseOn
  rw [this]; rfl

theorem jCoord_mem (hf : reciprocalDisk (e.trace s) s (e.inv s)) {x : ℂ}
    (hx : x ∈ e.exterior s) : e.jCoord s x ∈ (puncDisc : Set ℂ) := by
  rw [← exterior_eq hf] at hx
  exact SmallGammaGeodesics.CC.leftInv_mem (fun w hw => jCoord_chart hf hw) hx

theorem chart_jCoord (hf : reciprocalDisk (e.trace s) s (e.inv s)) {x : ℂ}
    (hx : x ∈ e.exterior s) : chart (e.inv s) (e.jCoord s x) = x := by
  rw [← exterior_eq hf] at hx
  exact SmallGammaGeodesics.CC.apply_leftInv (fun w hw => jCoord_chart hf hw) hx

theorem hasDerivAt_jCoord (hf : reciprocalDisk (e.trace s) s (e.inv s)) {x : ℂ}
    (hx : x ∈ e.exterior s) :
    HasDerivAt (e.jCoord s) (deriv (chart (e.inv s)) (e.jCoord s x))⁻¹ x := by
  have hF := isConformalBijection_chart hf
  rw [← exterior_eq hf] at hx
  exact SmallGammaGeodesics.CC.hasDerivAt_leftInv puncDisc.isOpen hF.1 hF.2.injOn
    (fun w hw => jCoord_chart hf hw) hx

theorem differentiableOn_jCoord (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    DifferentiableOn ℂ (e.jCoord s) (e.exterior s) :=
  fun _ hx => (hasDerivAt_jCoord hf hx).differentiableAt.differentiableWithinAt

/-- **`j(x) → 0` as `x → ∞`.** -/
theorem tendsto_jCoord (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    Tendsto (e.jCoord s) (cocompact ℂ) (𝓝 0) := by
  have h0 := zero_mem_trace e s
  have hg := differentiableOn_recipChart hf h0
  have hi := injOn_recipChart hf h0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hsub : ball (0 : ℂ) δ' ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hV : IsOpen (recipChart (e.inv s) '' ball 0 δ') :=
    SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (hg.mono hsub) (hi.mono hsub)
  have h0V : (0 : ℂ) ∈ recipChart (e.inv s) '' ball 0 δ' :=
    ⟨0, mem_ball_self hδ'0, recipChart_zero hf⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0V
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (1 / ε)] with x hx
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith [one_div_pos.2 hε]
  have hxi : x⁻¹ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_inv, inv_lt_comm₀ (norm_pos_iff.2 hx0) hε, ← one_div]
    exact hx
  obtain ⟨w, hw, hgw⟩ := hball hxi
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [recipChart_zero hf] at hgw
    exact inv_ne_zero hx0 hgw.symm
  have hwP : w ∈ (puncDisc : Set ℂ) := ⟨hsub hw, hw0⟩
  have hcx : chart (e.inv s) w = x := by
    have := recipChart_eq hf hwP
    rw [hgw] at this
    exact inv_injective this.symm
  rw [← hcx, jCoord_chart hf hwP, dist_zero_right]
  exact lt_of_lt_of_le (mem_ball_zero_iff.1 hw) (min_le_left _ _)

/-- The exterior function of `Q` in the disc coordinate. -/
def denQ (e : PlaneRay) (s : ℝ) (w : ℂ) : ℂ := (Real.exp s : ℂ) * dslope (recipChart (e.inv s)) 0 w

/-- The exterior function of `L` in the disc coordinate. -/
def denL (e : PlaneRay) (s : ℝ) (w : ℂ) : ℂ := (Real.exp s : ℂ) * deriv (recipChart (e.inv s)) w

theorem exp_mul_exp_neg (s : ℝ) : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

theorem denQ_props (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    DifferentiableOn ℂ (denQ e s) (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, denQ e s w ≠ 0) ∧
      denQ e s 0 = 1 := by
  have h0 := zero_mem_trace e s
  have hg := differentiableOn_recipChart hf h0
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hd0 : dslope (recipChart (e.inv s)) 0 0 = (Real.exp (-s) : ℂ) := by
    rw [dslope_same]; exact deriv_chartRecip hf
  refine ⟨((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hg).const_mul _,
    fun w hw => ?_, ?_⟩
  · refine mul_ne_zero hexp ?_
    by_cases hw0 : w = 0
    · rw [hw0, hd0]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    · rw [dslope_of_ne _ hw0, slope_def_field, recipChart_zero hf, sub_zero, sub_zero]
      exact div_ne_zero (recipChart_ne_zero hf h0 ⟨hw, hw0⟩) hw0
  · rw [denQ, hd0, exp_mul_exp_neg]

theorem denL_props (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    DifferentiableOn ℂ (denL e s) (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, denL e s w ≠ 0) ∧
      denL e s 0 = 1 := by
  have h0 := zero_mem_trace e s
  have hg := differentiableOn_recipChart hf h0
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  refine ⟨(hg.deriv isOpen_ball).const_mul _, fun w hw => mul_ne_zero hexp
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hg (injOn_recipChart hf h0) hw), ?_⟩
  show (Real.exp s : ℂ) * deriv (recipChart (e.inv s)) 0 = 1
  rw [show deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ) from deriv_chartRecip hf,
    exp_mul_exp_neg]

/-- From a logarithm on the disc to an exterior logarithm. -/
theorem exists_extLog_of (hf : reciprocalDisk (e.trace s) s (e.inv s)) {den : ℂ → ℂ}
    (hden : DifferentiableOn ℂ den (ball 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, den w ≠ 0) ∧ den 0 = 1)
    {φ : ℂ → ℂ} (hφ : ∀ x ∈ e.exterior s, φ x = (den (e.jCoord s x))⁻¹) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (e.exterior s) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior s, Complex.exp (G z) = φ z := by
  obtain ⟨L, hLd, hL0, hLe⟩ := exists_log_ball hden.1 hden.2.1 hden.2.2
  have hmaps : MapsTo (e.jCoord s) (e.exterior s) (ball 0 1) :=
    fun x hx => (jCoord_mem hf hx).1
  refine ⟨fun x => -L (e.jCoord s x), (hLd.comp (differentiableOn_jCoord hf) hmaps).neg, ?_,
    fun z hz => ?_⟩
  · have hLc : ContinuousAt L 0 :=
      (hLd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
    have h := (hLc.tendsto.comp (tendsto_jCoord hf)).neg
    rw [hL0, neg_zero] at h
    exact h
  · rw [hφ z hz, Complex.exp_neg, hLe _ (hmaps hz)]

/-- **The exterior logarithm of `Q` exists.** -/
theorem exists_extLog_Q (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (e.exterior s) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior s, Complex.exp (G z) = z * e.jCoord s z / Real.exp s := by
  refine exists_extLog_of hf (denQ_props hf) fun x hx => ?_
  have h0 := zero_mem_trace e s
  have hw := jCoord_mem hf hx
  set w := e.jCoord s x with hwdef
  have hcx := chart_jCoord hf hx
  have hg := recipChart_eq hf hw
  have hgw : recipChart (e.inv s) w ≠ 0 := recipChart_ne_zero hf h0 hw
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  rw [hcx] at hg
  have hx' : x = (recipChart (e.inv s) w)⁻¹ := by rw [hg, inv_inv]
  rw [denQ, dslope_of_ne _ hw.2, slope_def_field, recipChart_zero hf, sub_zero, sub_zero, hx']
  field_simp [hw.2, hgw, hexp]

/-- **The exterior logarithm of `L` exists.** -/
theorem exists_extLog_L (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (e.exterior s) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior s, Complex.exp (G z) = -z ^ 2 * deriv (e.jCoord s) z / Real.exp s := by
  refine exists_extLog_of hf (denL_props hf) fun x hx => ?_
  have h0 := zero_mem_trace e s
  have hw := jCoord_mem hf hx
  set w := e.jCoord s x with hwdef
  have hcx := chart_jCoord hf hx
  have hg := recipChart_eq hf hw
  have hgw : recipChart (e.inv s) w ≠ 0 := recipChart_ne_zero hf h0 hw
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hgd : DifferentiableAt ℂ (recipChart (e.inv s)) w :=
    (differentiableOn_recipChart hf h0).differentiableAt (isOpen_ball.mem_nhds hw.1)
  have hg' : deriv (recipChart (e.inv s)) w ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (differentiableOn_recipChart hf h0)
      (injOn_recipChart hf h0) hw.1
  have hFeq : chart (e.inv s) =ᶠ[𝓝 w] fun v => (recipChart (e.inv s) v)⁻¹ :=
    eventuallyEq_of_mem (isOpen_puncDisc.mem_nhds hw) fun v hv => by
      rw [recipChart_eq hf hv, inv_inv]
  have hFd : deriv (chart (e.inv s)) w =
      -deriv (recipChart (e.inv s)) w / recipChart (e.inv s) w ^ 2 :=
    ((hgd.hasDerivAt.inv hgw).congr_of_eventuallyEq hFeq).deriv
  rw [(hasDerivAt_jCoord hf hx).deriv, ← hwdef, hFd]
  rw [hcx] at hg
  have hx' : x = (recipChart (e.inv s) w)⁻¹ := by rw [hg, inv_inv]
  rw [denL, hx']
  field_simp [hgw, hexp, hg']

theorem extLog_Q_spec (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    let G := e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
    DifferentiableOn ℂ G (e.exterior s) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior s, Complex.exp (G z) = z * e.jCoord s z / Real.exp s :=
  Classical.epsilon_spec (exists_extLog_Q hf)

theorem extLog_L_spec (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    let G := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
    DifferentiableOn ℂ G (e.exterior s) ∧ Tendsto G (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ e.exterior s, Complex.exp (G z) = -z ^ 2 * deriv (e.jCoord s) z / Real.exp s :=
  Classical.epsilon_spec (exists_extLog_L hf)

/-- **The chart term at infinity.** -/
theorem tendsto_chartTerm (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    Tendsto (e.chartTerm p s) (cocompact ℂ) (𝓝 (p.b * s - π * p.σ)) := by
  have hQ := (extLog_Q_spec hf).2.1
  have hL := (extLog_L_spec hf).2.1
  have h := ((((Complex.continuous_im.tendsto 0).comp hQ).const_mul p.a).sub
    (((Complex.continuous_im.tendsto 0).comp hL).const_mul p.σ)).add
    (((Complex.continuous_re.tendsto 0).comp hQ).const_mul p.b)
  have h2 := (h.add_const (p.b * s)).sub_const (π * p.σ)
  simp only [Complex.zero_im, Complex.zero_re, mul_zero, sub_zero, add_zero, zero_add] at h2
  exact h2

end Chart

end IGBlueprint.Lib.N21_3
