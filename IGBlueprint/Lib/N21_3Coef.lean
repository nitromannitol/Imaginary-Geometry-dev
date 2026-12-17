import IGBlueprint.Lib.N21_3FirstMode

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Real

/-! # Node 21.3: the first coefficient of the mean (IG.tex (first))

Write `g = recipChart (e.inv s)` for the reciprocal disc map, `g(w) = e^{−s} w (1 + κ w + …)`
with `κ = (e^s · dslope g 0)'(0)` (`denQ`). Its inverse is `cInv`, `cInv(z) = eˢ z (1 + k z + …)`
with `k = −eˢ κ` (`kCoef`).

* `deriv_extQ_zero`, `deriv_extL_zero`: the exterior logarithms of the chart terms have first
  coefficients `−κ` and `−2κ`;
* `deriv_cInv_zero`: `cInv'(0) = eˢ`;
* `first_eq`: hence the linear coefficient `J` of the regular mean in the reciprocal coordinate,
  `mean = N + Im (J z) + O(|z|²)` with `J = i (firstH ∘ cInv)'(0)`, is
  `J = 2 eˢ (c W + u V) + (A + i b) k`, `c = 1/√q`, `u = ρ/(2√q)`, `W = cis U`, `V = cis V`
  (IG.tex (first)). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- A logarithm of `1/D` with `F(0) = 0`, `D(0) = 1` has first coefficient `−D'(0)`. -/
theorem deriv_eq_neg_of_exp_mul {F D : ℂ → ℂ} (hF : DifferentiableAt ℂ F 0)
    (hD : DifferentiableAt ℂ D 0) (hF0 : F 0 = 0) (hD0 : D 0 = 1)
    (h : ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp (F w) * D w = 1) : deriv F 0 = -deriv D 0 := by
  have h1 : HasDerivAt (fun w => Complex.exp (F w) * D w)
      (Complex.exp (F 0) * deriv F 0 * D 0 + Complex.exp (F 0) * deriv D 0) 0 :=
    hF.hasDerivAt.cexp.mul hD.hasDerivAt
  have h2 : HasDerivAt (fun w => Complex.exp (F w) * D w) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq h
  have := h1.unique h2
  rw [hF0, hD0, Complex.exp_zero] at this
  linear_combination this

theorem eventually_exp_mul_eq_one {F D : ℂ → ℂ} (hF0 : F 0 = 0) (hD0 : D 0 = 1)
    (h : ∀ w ∈ (puncDisc : Set ℂ), Complex.exp (F w) * D w = 1) :
    ∀ᶠ w in 𝓝 (0 : ℂ), Complex.exp (F w) * D w = 1 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
  by_cases hw0 : w = 0
  · rw [hw0, hF0, hD0, Complex.exp_zero, one_mul]
  · exact h w ⟨hw, hw0⟩

section Coef

variable {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
include hf

theorem chart_mem_exterior {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    chart (e.inv s) w ∈ e.exterior s := by
  have h := mem_image_of_mem (chart (e.inv s)) hw
  rwa [exterior_eq hf] at h

theorem exp_extQ_mul_denQ {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    Complex.exp (extQ e s w) * denQ e s w = 1 := by
  have h0 := zero_mem_trace e s
  have hx := chart_mem_exterior hf hw
  have hgw : recipChart (e.inv s) w ≠ 0 := recipChart_ne_zero hf h0 hw
  have hexp : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  rw [extQ, extDisc_of_ne _ hw.2, (extLog_Q_spec hf).2.2 _ hx, jCoord_chart hf hw, denQ,
    dslope_of_ne _ hw.2, slope_def_field, recipChart_zero hf, sub_zero, sub_zero]
  have hx' : chart (e.inv s) w = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq hf hw, inv_inv]
  rw [hx']
  field_simp [hw.2, hgw, hexp]
  exact div_self hw.2

theorem exp_extL_mul_denL {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    Complex.exp (extL e s w) * denL e s w = 1 := by
  have h0 := zero_mem_trace e s
  have hx := chart_mem_exterior hf hw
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
  rw [extL, extDisc_of_ne _ hw.2, (extLog_L_spec hf).2.2 _ hx, (hasDerivAt_jCoord hf hx).deriv,
    jCoord_chart hf hw, hFd, denL]
  have hx' : chart (e.inv s) w = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq hf hw, inv_inv]
  rw [hx']
  field_simp [hgw, hexp, hg']

/-- **The first coefficient of the exterior logarithm of `Q`.** -/
theorem deriv_extQ_zero : deriv (extQ e s) 0 = -deriv (denQ e s) 0 := by
  have hd := denQ_props hf
  refine deriv_eq_neg_of_exp_mul
    ((differentiableOn_extDisc hf (extLog_Q_spec hf).1 (extLog_Q_spec hf).2.1).differentiableAt
      (ball_mem_nhds 0 one_pos)) (hd.1.differentiableAt (ball_mem_nhds 0 one_pos))
    (extDisc_zero _) hd.2.2 (eventually_exp_mul_eq_one (extDisc_zero _) hd.2.2
      fun w hw => exp_extQ_mul_denQ hf hw)

/-- **The first coefficient of the exterior logarithm of `L`.** -/
theorem deriv_extL_zero : deriv (extL e s) 0 = -deriv (denL e s) 0 := by
  have hd := denL_props hf
  refine deriv_eq_neg_of_exp_mul
    ((differentiableOn_extDisc hf (extLog_L_spec hf).1 (extLog_L_spec hf).2.1).differentiableAt
      (ball_mem_nhds 0 one_pos)) (hd.1.differentiableAt (ball_mem_nhds 0 one_pos))
    (extDisc_zero _) hd.2.2 (eventually_exp_mul_eq_one (extDisc_zero _) hd.2.2
      fun w hw => exp_extL_mul_denL hf hw)

/-- `(eˢ g')'(0) = 2 (eˢ g/w)'(0)`. -/
theorem deriv_denL_zero : deriv (denL e s) 0 = 2 * deriv (denQ e s) 0 := by
  have h0 := zero_mem_trace e s
  have hg := differentiableOn_recipChart hf h0
  set g := recipChart (e.inv s) with hgdef
  set h := dslope g 0 with hhdef
  have hh : DifferentiableOn ℂ h (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hg
  have hh' : DifferentiableOn ℂ (deriv h) (ball 0 1) := hh.deriv isOpen_ball
  have hgh : ∀ w ∈ ball (0 : ℂ) 1, deriv g w = h w + w * deriv h w := by
    intro w hw
    have heq : g =ᶠ[𝓝 w] fun v => v * h v :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun v _ => by
        have := sub_smul_dslope g 0 v
        have hg0 : g 0 = 0 := recipChart_zero hf
        rw [sub_zero, smul_eq_mul, hg0, sub_zero] at this
        exact this.symm
    have hd : HasDerivAt (fun v => v * h v) (1 * h w + w * deriv h w) w :=
      (hasDerivAt_id w).mul (hh.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    rw [(hd.congr_of_eventuallyEq heq).deriv, one_mul]
  have hD : deriv g =ᶠ[𝓝 0] fun w => h w + w * deriv h w :=
    eventuallyEq_of_mem (ball_mem_nhds 0 one_pos) hgh
  have hh0 := (hh.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hh'0 := (hh'.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hsum : HasDerivAt (fun w => h w + w * deriv h w)
      (deriv h 0 + (1 * deriv h 0 + 0 * deriv (deriv h) 0)) 0 :=
    hh0.add ((hasDerivAt_id 0).mul hh'0)
  have hgd2 : deriv (deriv g) 0 = 2 * deriv h 0 := by
    rw [(hsum.congr_of_eventuallyEq hD).deriv]; ring
  have hL : deriv (denL e s) 0 = (Real.exp s : ℂ) * deriv (deriv g) 0 :=
    ((hsum.congr_of_eventuallyEq hD).const_mul (Real.exp s : ℂ)).deriv.trans (by
      rw [(hsum.congr_of_eventuallyEq hD).deriv])
  have hQ : deriv (denQ e s) 0 = (Real.exp s : ℂ) * deriv h 0 := (hh0.const_mul _).deriv
  rw [hL, hQ, hgd2]; ring

/-- **The inverse chart is normalized at the centre.** -/
theorem deriv_cInv_zero : deriv (cInv e s) 0 = (Real.exp s : ℂ) := by
  have h0 := zero_mem_trace e s
  have hmem : (0 : ℂ) ∈ recipChart (e.inv s) '' ball 0 1 :=
    ⟨0, mem_ball_self one_pos, recipChart_zero hf⟩
  have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv isOpen_ball
    (differentiableOn_recipChart hf h0) (injOn_recipChart hf h0) (cInv_spec hf) hmem
  rw [h.deriv, cInv_zero hf, show deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ) from
    deriv_chartRecip hf, Real.exp_neg, Complex.ofReal_inv, inv_inv]

end Coef

/-- The coefficient `k_s` of `cInv(z) = eˢ z (1 + k_s z + O(z²))`. -/
def kCoef (e : PlaneRay) (s : ℝ) : ℂ := -(Real.exp s : ℂ) * deriv (denQ e s) 0

theorem seed_a_sub (p : Seed) : p.a - 2 * p.σ = p.A := by unfold Seed.a; ring

/-- **The linear coefficient of the regular mean** (IG.tex (first)): with `c = 1/√q`,
`u = ρ/(2√q)`, `J = 2eˢ(c cis U + u cis V) + (A + i b) k`. -/
theorem first_eq {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (p : Seed) :
    I * (deriv (firstH e p s) 0 * deriv (cInv e s) 0) =
      2 * (Real.exp s : ℂ) * (((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (e.U s) +
        ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) * cis (e.V s)) +
      ((p.A : ℂ) + I * p.b) * kCoef e s := by
  rw [deriv_firstH_zero hf p, deriv_extQ_zero hf, deriv_extL_zero hf, deriv_denL_zero hf,
    deriv_cInv_zero hf, kCoef, ← seed_a_sub p]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end IGBlueprint.Lib.N21_3
