import IGBlueprint.Lib.N78_MuaRch
import IGBlueprint.Lib.N78_MuaMob
import IGBlueprint.Lib.N78_MuaSidD
import IGBlueprint.Lib.N78_MubCel

/-!
# Node 78.1, `heldValue_unique`: the turn of the last chamber under the change of the chart

`sideSameStep`: `side_same` of the other group in the form of the step. `lift_mob`: the argument of the derivative of the second chart. `turn_mob`: the turns of
two records of the last chamber differ by the turn of the change of the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.E3 (HeldPath HeldTurn ChartTurn SideReached SideChart)
open IGBlueprint.Lib.N79_1Rul (IsLast)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D D' : Chamber} {α β : ℝ}

/-- `side_same` (N78_MuaSidD, proof of the other group). -/
theorem sideSameStep : SideSameStep := fun I hI A second hA D hD Φ Φ' α α' h h' => E3.side_same I hI A second hA D hD Φ Φ' α α' h h'

/-- The chart of a chamber in coordinates. -/
theorem coord_pt (hD : D ∈ I.disks A second) {z : ℂ} (hz : z ∈ H) : D.chart (pt z) = pt (localCoord D.chart z) ∧ pt (localCoord D.chart z) ∈ D.U := by
  have hu : D.chart (pt z) ∈ D.U := (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  obtain ⟨v, -, e⟩ := N79_1RulMov.disk_sub hD hu
  have : localCoord D.chart z = v := by show value (D.chart (pt z)) = v; rw [← e]; rfl
  rw [this]
  exact ⟨e.symm, e ▸ hu⟩

/-- **The argument of the derivative of the second chart.** -/
theorem lift_mob (hα : 0 < α) (hD : D ∈ I.disks A second) (he : ∀ z ∈ H, localCoord D'.chart z = localCoord D.chart (mob α β z)) {τ : ℂ → ℝ}
    (h : Lift H (localCoord D.chart) τ) : Lift H (localCoord D'.chart) fun z => τ (mob α β z) - 2 * dag β z := by
  have hm : MapsTo (mob α β) H H := fun z hz => mob_mem hα hz
  refine ⟨(h.1.comp (fun z hz => (mob_diff (den_ne hz)).continuousAt.continuousWithinAt) hm).sub (continuousOn_const.mul dag_cont), fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := h.2 _ (hm hz)
  have hd : DifferentiableAt ℂ (localCoord D.chart) (mob α β z) := differentiableAt_of_deriv_ne_zero h0
  have e : deriv (localCoord D'.chart) z = deriv (localCoord D.chart) (mob α β z) * ((α : ℂ) / ((β : ℂ) * z + 1) ^ 2) := by
    have h2 := hd.hasDerivAt.comp z (mob_diff (α := α) (den_ne hz))
    refine (h2.congr_of_eventuallyEq ?_).deriv
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw using he w hw
  have hn := den_ne (β := β) hz
  have h3 : ArgOf (-(2 * dag β z)) ((α : ℂ) / ((β : ℂ) * z + 1) ^ 2) := by
    refine ⟨div_ne_zero (Complex.ofReal_ne_zero.2 hα.ne') (pow_ne_zero 2 hn), ?_⟩
    have e1 : (β : ℂ) * z + 1 = (‖(β : ℂ) * z + 1‖ : ℂ) * Complex.exp (dag β z * Complex.I) := (Complex.norm_mul_exp_arg_mul_I _).symm
    have hN : (‖(β : ℂ) * z + 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hn)
    have e2 : cis (-(2 * dag β z)) = (Complex.exp (dag β z * Complex.I) ^ 2)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; unfold cis; congr 1; push_cast; ring
    rw [e2, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le]
    conv_lhs => rw [e1]
    push_cast
    rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [e]
  refine ⟨mul_ne_zero h0 h3.1, ?_⟩
  conv_lhs => rw [h1, h3.2]
  show _ = _ * cis (τ (mob α β z) - 2 * dag β z)
  rw [norm_mul, show τ (mob α β z) - 2 * dag β z = τ (mob α β z) + -(2 * dag β z) by ring]
  have : cis (τ (mob α β z) + -(2 * dag β z)) = cis (τ (mob α β z)) * cis (-(2 * dag β z)) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

/-- **The turns of two records of the last chamber.** -/
theorem turn_mob (hl : SideLowerStep) (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) (hD' : IsLast I A second D') (hU : D.U = D'.U)
    (hα : 0 < α) (hG : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 → D'.chart (pt ζ) = D.chart (pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))))
    (hb : ∀ x : ℝ, β * x + 1 ≤ 0 → D'.chart (realPt x) ∈ I.oneEdge) {τ τ' : ℂ → ℝ}
    (h : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) (h' : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D' τ') {z : ℂ} (hz : z ∈ H) :
    τ' z = τ (mob α β z) - 2 * dag β z := by
  have he : ∀ z ∈ H, localCoord D'.chart z = localCoord D.chart (mob α β z) := fun z hz =>
    congrArg value (hG z (le_of_lt (show 0 < z.im from hz)) (den_ne hz))
  obtain ⟨hτ, E, hE, ⟨x, hx, harc⟩, Φ, a, hS, hall⟩ := last_turn hI hA hD h
  obtain ⟨hτ', E', hE', ⟨x', hx', harc'⟩, Φ', a', hS', hall'⟩ := last_turn hI hA hD' h'
  obtain rfl := hl I hI A second hA D hD.1 E hE x hx harc
  obtain rfl := hl I hI A second hA D' hD'.1 E' hE' x' hx' harc'
  obtain ⟨k, hk⟩ := lift_sub_const (lift_mob hα hD.1 he hτ) hτ'
  -- the base points of the two side charts are in one component
  have hiH : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have base : connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) (localCoord D.chart Complex.I) =
      connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) (localCoord D'.chart Complex.I) := by
    refine connectedComponentIn_eq ?_
    rw [he _ hiH]
    exact E3.Piece.chart_mem I A second D hD.1 _ (mob_mem hα hiH)
  have hS'' : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ' a' := by
    unfold SideChart at hS' ⊢; rw [base]; exact hS'
  -- the arc is before the outer edge
  have hden : 0 < β * x' + 1 := by
    by_contra hn
    have hn := not_lt.1 hn
    obtain ⟨Y, hY⟩ := edge_one hI hA (E := (I.pieces A second).1) (.inl rfl)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 harc'
    have hβ : β < 0 := by by_contra h2; nlinarith [mul_nonneg (not_lt.1 h2) hx'.le]
    have pts : ∀ t : ℝ, x' ≤ t → t < x' + ε → D'.chart (realPt t) = pt ((I.modulus : ℂ) + Y * Complex.I) := fun t h2 h3 => by
      have h4 : D'.chart (realPt t) ∈ I.oneEdge := hb t (by nlinarith)
      have h5 := h1 (y := t) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
      obtain ⟨w, hw, e⟩ := h4
      rw [← e] at h5 ⊢
      have hw : w.re = I.modulus := hw
      congr 1
      exact Complex.ext (by simpa using hw) (by simpa using hY w h5 hw)
    have h6 := N79_1Rul.chart_inj hD'.1.2.1 (N9_8.realPt_mem_closure_half x') (N9_8.realPt_mem_closure_half (x' + ε / 2))
      ((pts x' le_rfl (by linarith)).trans (pts (x' + ε / 2) (by linarith) (by linarith)).symm)
    have h7 : x' = x' + ε / 2 := Complex.ofReal_injective (pt_emb.injective h6)
    linarith
  have hy : 0 < α * x' / (β * x' + 1) := div_pos (mul_pos hα hx') hden
  have hden' := hden.ne'
  have arc2 : ∀ᶠ ξ in 𝓝 (α * x' / (β * x' + 1)), D.chart (realPt ξ) ∈ (I.pieces A second).1.trace := by
    -- the inverse change of the chart
    have hd : 0 < α - β * (α * x' / (β * x' + 1)) := by
      have : α - β * (α * x' / (β * x' + 1)) = α / (β * x' + 1) := by field_simp; ring
      rw [this]; exact div_pos hα hden
    have hc : ContinuousAt (fun y : ℝ => y / (α - β * y)) (α * x' / (β * x' + 1)) := ContinuousAt.div (by fun_prop) (by fun_prop) hd.ne'
    have hv : (fun y : ℝ => y / (α - β * y)) (α * x' / (β * x' + 1)) = x' := by
      show (α * x' / (β * x' + 1)) / (α - β * (α * x' / (β * x' + 1))) = x'
      have h1 : α - β * (α * x' / (β * x' + 1)) = α / (β * x' + 1) := by field_simp; ring
      rw [h1, div_div_div_cancel_right₀ hden', mul_comm, mul_div_assoc, div_self hα.ne', mul_one]
    have h1 : Tendsto (fun y : ℝ => y / (α - β * y)) (𝓝 (α * x' / (β * x' + 1))) (𝓝 x') := hc.tendsto.trans_eq (congrArg 𝓝 hv)
    have hpos : ∀ᶠ y : ℝ in 𝓝 (α * x' / (β * x' + 1)), 0 < α - β * y :=
      (Continuous.tendsto (by fun_prop : Continuous fun y : ℝ => α - β * y) _).eventually (lt_mem_nhds hd)
    filter_upwards [h1.eventually harc', hpos] with y h2 h3
    have h3' := h3.ne'
    have h4 : β * (y / (α - β * y)) + 1 = α / (α - β * y) := by
      rw [eq_div_iff h3', add_mul, mul_assoc, div_mul_cancel₀ _ h3']; ring
    have h5 : β * (y / (α - β * y)) + 1 ≠ 0 := by rw [h4]; exact (div_pos hα h3).ne'
    have h6 : α * (y / (α - β * y)) / (β * (y / (α - β * y)) + 1) = y := by
      rw [h4, ← mul_div_assoc, div_div_div_cancel_right₀ h3', mul_div_cancel_left₀ _ hα.ne']
    have h7 := hG ((y / (α - β * y) : ℝ) : ℂ) (Complex.ofReal_im _).ge (by exact_mod_cast h5)
    have h8 : (α : ℂ) * ((y / (α - β * y) : ℝ) : ℂ) / ((β : ℂ) * ((y / (α - β * y) : ℝ) : ℂ) + 1) = (y : ℂ) := by exact_mod_cast h6
    rw [h8] at h7
    exact h7 ▸ h2
  have := real_neBot x'
  have L1 := (hall _ hy arc2).comp (mob_tendsto (β := β) hα hden.ne')
  have L2 := hall' x' hx' harc'
  have L3 : Tendsto (dag β) (𝓝[H] (x' : ℂ)) (𝓝 0) := by
    have h1 := dag_lim (β := β) hα hx'.ne' hden.ne'
    have : (QAbs.τ (α * x' / (β * x' + 1)) - QAbs.τ x') / 2 = 0 := by
      unfold QAbs.τ; rw [ite_eq_left hy, ite_eq_left hx']; ring
    rwa [this] at h1
  have L4 := (L2.sub L1).add (L3.const_mul 2)
  have hev : ∀ᶠ ζ in 𝓝[H] (x' : ℂ), τ' ζ - a' (invFunOn Φ' H (localCoord D'.chart ζ)) -
      ((fun ζ => τ ζ - a (invFunOn Φ H (localCoord D.chart ζ))) ∘ mob α β) ζ + 2 * dag β ζ = k * (2 * π) := by
    refine eventually_nhdsWithin_of_forall fun ζ hζ => ?_
    have h1 : a (invFunOn Φ H (localCoord D.chart (mob α β ζ))) = a' (invFunOn Φ' H (localCoord D.chart (mob α β ζ))) :=
      sideSameStep I hI A second hA D hD.1 Φ Φ' a a' hS hS'' _ (mob_mem (β := β) hα hζ)
    show _ - _ - (τ (mob α β ζ) - a (invFunOn Φ H (localCoord D.chart (mob α β ζ)))) + _ = _
    rw [he ζ hζ, h1, hk ζ hζ]; ring
  have hk0 : (k : ℝ) * (2 * π) = 0 - 0 + 2 * 0 := tendsto_nhds_unique tendsto_const_nhds (L4.congr' hev)
  rw [hk z hz, hk0]; ring

end IGBlueprint.Lib.N78_Mua
