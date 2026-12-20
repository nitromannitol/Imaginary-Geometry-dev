import IGBlueprint.Lib.GapContraction

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint GapContraction

/-- Common-noise contraction needs the gap equation only up to the
observed horizon. In particular both solutions may be killed after t. -/
theorem finite_gap_contract (q ρ μ : ℝ) (hr : -2≤ρ) {B X Y : Angle} {s t : ℝ≥0}
    (hst : s≤t) (hXc : Continuous X) (hYc : Continuous Y)
    (hX : ∀ u≤t,noCollisionTime X u ∧
      X u=X 0+Real.sqrt q*B u-q*μ*u+(ρ+2)/2*cotInt X u)
    (hY : ∀ u≤t,noCollisionTime Y u ∧
      Y u=Y 0+Real.sqrt q*B u-q*μ*u+(ρ+2)/2*cotInt Y u) :
    |X t-Y t|≤Real.exp (-((ρ+2)/4)*((t:ℝ)-s))*|X s-Y s| := by
  set a := (ρ + 2) / 2 with ha_def
  have ha : 0 ≤ a := by rw [ha_def]; linarith
  set T : ℝ := (t : ℝ) with hT_def
  set S : ℝ := (s : ℝ) with hS_def
  have hST : S ≤ T := hst
  have hS0 : 0 ≤ S := s.2
  let fX : ℝ → ℝ := fun u => Real.cot (X u.toNNReal / 2)
  let fY : ℝ → ℝ := fun u => Real.cot (Y u.toNNReal / 2)
  have hIX : IntervalIntegrable fX volume 0 T := intervalIntegrable_cot hXc ((hX t le_rfl).1)
  have hIY : IntervalIntegrable fY volume 0 T := intervalIntegrable_cot hYc ((hY t le_rfl).1)
  let D : ℝ → ℝ := fun u => (X 0 - Y 0) + a * ((∫ v in (0 : ℝ)..u, fX v) - ∫ v in (0 : ℝ)..u, fY v)
  have hD : ∀ τ : ℝ≥0, τ≤t → D τ = X τ - Y τ := by
    intro τ hτ
    have e1 := (hX τ hτ).2
    have e2 := (hY τ hτ).2
    simp only [D, fX, fY]
    unfold cotInt at e1 e2
    rw [e1, e2]
    ring
  let E : ℝ → ℝ := fun u => Real.exp (a * u) * (D u * D u)
  -- absolute continuity
  have h0T : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hsub : uIcc S T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hST, uIcc_of_le (hS0.trans hST)]
    exact Icc_subset_Icc hS0 le_rfl
  have hAX := (hIX.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hAY := (hIY.absolutelyContinuousOnInterval_intervalIntegral h0T).mono hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => X 0 - Y 0) S T :=
    (LipschitzWith.const (X 0 - Y 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hAD : AbsolutelyContinuousOnInterval D S T :=
    hconst.add ((hAX.sub hAY).const_mul a)
  have hexp : AbsolutelyContinuousOnInterval (fun u => Real.exp (a * u)) S T :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
  have hAE : AbsolutelyContinuousOnInterval E S T := hexp.mul (hAD.mul hAD)
  have hFTC := hAE.integral_deriv_eq_sub
  -- the derivative is nonpositive almost everywhere
  have hcolX := (hX t le_rfl).1.1
  have hcolY := (hY t le_rfl).1.1
  rw [ae_restrict_iff' measurableSet_Icc] at hcolX hcolY
  have hderX := hIX.ae_hasDerivAt_integral
  have hderY := hIY.ae_hasDerivAt_integral
  have hneg : ∀ᵐ u ∂volume.restrict (Icc S T), deriv E u ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcolX, hcolY, hderX, hderY] with u hux huy hdx hdy hu
    have hu0 : u ∈ Icc 0 T := ⟨hS0.trans hu.1, hu.2⟩
    have hu0' : u ∈ uIcc 0 T := by rw [uIcc_of_le (hS0.trans hST)]; exact hu0
    have hDX := hdx hu0' 0 h0T
    have hDY := hdy hu0' 0 h0T
    have hDD : HasDerivAt D (a * (fX u - fY u)) u := by
      have := ((hDX.sub hDY).const_mul a).const_add (X 0 - Y 0)
      exact this
    have hexpd : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * u) * a) u := by
      have := ((hasDerivAt_id u).const_mul a).exp
      simpa [mul_comm] using this
    have hEd := hexpd.mul (hDD.mul hDD)
    rw [show deriv E u = _ from hEd.deriv]
    have hDu : D u = X u.toNNReal - Y u.toNNReal := by
      have := hD u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu0.2)
      rwa [Real.coe_toNNReal _ hu0.1] at this
    have key := cot_half_monotone (hux hu0) (huy hu0)
    simp only [Pi.mul_apply, fX, fY]
    rw [hDu]
    set d := X u.toNNReal - Y u.toNNReal
    set c := Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2)
    have hE0 : 0 < Real.exp (a * u) := Real.exp_pos _
    have hea : 0 ≤ Real.exp (a * u) * a := mul_nonneg hE0.le ha
    have hk : 0 ≤ -(d * d + 2 * (d * c)) := by nlinarith
    nlinarith [mul_nonneg hea hk]
  have hint : ∫ u in S..T, deriv E u ≤ 0 := by
    have := intervalIntegral.integral_nonneg_of_ae_restrict hST
      (f := fun u => -deriv E u) (by filter_upwards [hneg] with u hu; simp only [Pi.zero_apply]; linarith)
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hE : E T ≤ E S := by linarith
  -- conclude
  have hDT := hD t le_rfl
  have hDS := hD s hst
  simp only [E] at hE
  rw [hDT, hDS] at hE
  set dT := X t - Y t
  set dS := X s - Y s
  have hkey : dT ^ 2 ≤ (Real.exp (-((ρ + 2) / 4) * (T - S)) * |dS|) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have he : ((2 : ℕ) : ℝ) * (-((ρ + 2) / 4) * (T - S)) = a * S - a * T := by
      rw [ha_def]; push_cast; ring
    rw [he, Real.exp_sub]
    have hT0 : 0 < Real.exp (a * T) := Real.exp_pos _
    rw [div_mul_eq_mul_div, le_div_iff₀ hT0]
    nlinarith
  exact abs_le_of_sq_le_sq hkey (by positivity)

end IGBlueprint.Lib.N22_1
