import IGBlueprint.Lib.N20_1X
import Mathlib.Analysis.ODE.PicardLindelof
import IGBlueprint.Lib.GapContraction

/-!
# Node 20.1: the linear-move flow and the crossing of `π`

* `abs_cot_half_le`: on `[α, β'] ⊆ (0, 2π)`, `|cot(y/2)| ≤ 1/m`, `m = min (sin(α/2)) (sin(β'/2))`.
* **`lin_flow`**: the gap flow `y = y₀ + ∫ cot(y/2) − c t` of a linear driver move exists on
  `[0, T]` and stays in `[y₀ − a, y₀ + a]` when `(1/m + |c|) T ≤ a`, with the speed bound
  `|y t − y₀ + c t| ≤ t/m` (Picard–Lindelöf).
* **`circle_contract`**: two gap flows with the same driver inside a band of `(0, 2π)` satisfy
  `|X T − Y T| ≤ e^{−T/2} |X 0 − Y 0|` (angular distances contract at rate at least `1/2`).
* **`chain3`**: three chained tube segments have positive probability.
* **`control`**: the two linear moves of the driver (speed `10`, then `−20`, time `1/100` each)
  from a gap within `1/100` of `π`; the gap goes below `π − 1/20`, then above `π + 1/20`.
* **`cross_pos`**: after a hold of length `L`, with positive probability the gap is below `π`
  at time `L + 1/100` and above `π` at time `L + 2/100`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1Q

open IGBlueprint IGBlueprint.Lib.N20_1W

theorem abs_cot_half_le {α β' : ℝ} (hα : 0 < α) (hαβ : α ≤ β') (hβ : β' < 2 * Real.pi) {z : ℝ}
    (hz : z ∈ Icc α β') :
    |Real.cot (z / 2)| ≤ 1 / min (Real.sin (α / 2)) (Real.sin (β' / 2)) := by
  have hm := sin_half_min_pos hα hαβ hβ
  have hs := sin_half_ge hα hβ hz
  have hsp : 0 < Real.sin (z / 2) := lt_of_lt_of_le hm hs
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hsp, div_le_div_iff₀ hsp hm, one_mul]
  exact (mul_le_of_le_one_left hm.le (Real.abs_cos_le_one _)).trans hs

/-- **The linear-move flow.** -/
theorem lin_flow {y₀ a c : ℝ} {T : ℝ≥0} (ha : 0 ≤ a) (hα : 0 < y₀ - a) (hβ : y₀ + a < 2 * Real.pi)
    (hTa : (1 / min (Real.sin ((y₀ - a) / 2)) (Real.sin ((y₀ + a) / 2)) + |c|) * T ≤ a) :
    ∃ y : ℝ≥0 → ℝ, Continuous y ∧ (∀ t ≤ T, y t ∈ Icc (y₀ - a) (y₀ + a)) ∧
      (∀ t ≤ T, y t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) - c * t) ∧
      ∀ t ≤ T, |y t - y₀ + c * t| ≤
        1 / min (Real.sin ((y₀ - a) / 2)) (Real.sin ((y₀ + a) / 2)) * t := by
  set m := min (Real.sin ((y₀ - a) / 2)) (Real.sin ((y₀ + a) / 2))
  have hαβ : y₀ - a ≤ y₀ + a := by linarith
  have hm := sin_half_min_pos hα hαβ hβ
  have hball : Metric.closedBall y₀ a = Icc (y₀ - a) (y₀ + a) := Real.closedBall_eq_Icc
  set f : ℝ → ℝ → ℝ := fun _ y => Real.cot (y / 2) - c
  set t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, T.2⟩
  set A : ℝ≥0 := ⟨a, ha⟩
  set L : ℝ≥0 := ⟨1 / m + |c|, by positivity⟩
  set K : ℝ≥0 := ⟨1 / (2 * m ^ 2), by positivity⟩
  have hf : IsPicardLindelof f t₀ y₀ A 0 L K := by
    refine ⟨fun t _ => ?_, fun x _ => continuousOn_const, fun t _ x hx => ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
      have hu' : u ∈ Icc (y₀ - a) (y₀ + a) := hball ▸ hu
      have hv' : v ∈ Icc (y₀ - a) (y₀ + a) := hball ▸ hv
      rw [Real.dist_eq, Real.dist_eq]
      have := cot_half_lipschitz hα hαβ hβ u hu' v hv'
      simp only [f, sub_sub_sub_cancel_right]
      exact this
    · have hx' : x ∈ Icc (y₀ - a) (y₀ + a) := hball ▸ hx
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (abs_cot_half_le hα hαβ hβ hx') le_rfl)
    · show (L : ℝ) * max ((T : ℝ) - 0) (0 - 0) ≤ (A : ℝ) - (0 : ℝ≥0)
      simp only [sub_zero, sub_self, NNReal.coe_zero]
      rw [max_eq_left T.coe_nonneg]
      exact hTa
  obtain ⟨α, hfix⟩ := ODE.FunSpace.exists_isFixedPt_next hf (x := y₀)
    (Metric.mem_closedBall_self (by simp))
  have heq := (ODE.FunSpace.isFixedPt_next_iff hf _).1 hfix
  set y : ℝ≥0 → ℝ := fun t => α.compProj t
  have hcont : ContinuousOn (fun τ => f τ (α.compProj τ)) (Icc 0 T) :=
    ODE.FunSpace.continuousOn_comp_compProj hf α
  have hmem : ∀ τ : ℝ, α.compProj τ ∈ Icc (y₀ - a) (y₀ + a) := fun τ =>
    hball ▸ ODE.FunSpace.compProj_mem_closedBall α hf.mul_max_le
  have hcomp : ∀ τ : ℝ, 0 ≤ τ → y τ.toNNReal = α.compProj τ := fun τ hτ => by
    simp only [y, Real.coe_toNNReal _ hτ]
  have hint : ∀ t : ℝ≥0, t ≤ T → (∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2)) =
      ∫ u in (0 : ℝ)..t, Real.cot (α.compProj u / 2) := fun t _ =>
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le t.coe_nonneg] at hu
      simp only [hcomp u hu.1]
  refine ⟨y, (ODE.FunSpace.continuous_compProj α).comp NNReal.continuous_coe,
    fun t _ => hmem t, fun t ht => ?_, fun t ht => ?_⟩
  · have htT : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, ht⟩
    have h1 := heq ⟨t, htT⟩
    rw [← ODE.FunSpace.compProj_of_mem htT, ODE.picard_apply] at h1
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
      rw [uIcc_of_le t.coe_nonneg]; exact Icc_subset_Icc le_rfl ht
    have hfi : IntervalIntegrable (fun τ => f τ (α.compProj τ)) volume 0 t :=
      (hcont.mono hsub).intervalIntegrable
    have hgi : IntervalIntegrable (fun τ => Real.cot (α.compProj τ / 2)) volume 0 t := by
      have := hfi.add (intervalIntegrable_const (c := c))
      simpa [f] using this
    show α.compProj t = _
    rw [h1, hint t ht]
    simp only [f, t₀]
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  · have hsub : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖Real.cot (y u.toNNReal / 2)‖ ≤ 1 / m := fun u _ => by
      rw [Real.norm_eq_abs]
      exact abs_cot_half_le hα hαβ hβ (hmem _)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hsub
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hb
    have he : y t - y₀ + c * t = ∫ u in (0 : ℝ)..t, Real.cot (y u.toNNReal / 2) := by
      have htT : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, ht⟩
      have h1 := heq ⟨t, htT⟩
      rw [← ODE.FunSpace.compProj_of_mem htT, ODE.picard_apply] at h1
      have hsub' : uIcc (0 : ℝ) t ⊆ Icc 0 T := by
        rw [uIcc_of_le t.coe_nonneg]; exact Icc_subset_Icc le_rfl ht
      have hfi : IntervalIntegrable (fun τ => f τ (α.compProj τ)) volume 0 t :=
        (hcont.mono hsub').intervalIntegrable
      have hgi : IntervalIntegrable (fun τ => Real.cot (α.compProj τ / 2)) volume 0 t := by
        have := hfi.add (intervalIntegrable_const (c := c))
        simpa [f] using this
      show α.compProj t - y₀ + c * t = _
      rw [h1, hint t ht]
      simp only [f, t₀]
      rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [he]
    exact hb

/-! ### Angular contraction -/

theorem continuousOn_cot_comp {X : ℝ≥0 → ℝ} {T : ℝ≥0} (hX : Continuous X) {α β' : ℝ}
    (hα : 0 < α) (hβ : β' < 2 * Real.pi) (hXb : ∀ t ≤ T, X t ∈ Icc α β') :
    ContinuousOn (fun u : ℝ => Real.cot (X u.toNNReal / 2)) (Icc 0 T) := by
  have hc : ContinuousOn (fun u : ℝ => X u.toNNReal) (Icc 0 T) :=
    (hX.comp continuous_real_toNNReal).continuousOn
  refine (continuousOn_cot_half hα hβ).comp hc fun u hu => hXb _ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2

/-- **Angular distances contract at rate at least `1/2`**: two gap flows with the same driver,
inside a band of `(0, 2π)`, satisfy `|X T − Y T| ≤ e^{−T/2} |X 0 − Y 0|`. -/
theorem circle_contract {X Y : ℝ≥0 → ℝ} {T : ℝ≥0} (hX : Continuous X) (hY : Continuous Y)
    {α β' : ℝ} (hα : 0 < α) (hβ : β' < 2 * Real.pi) (hXb : ∀ t ≤ T, X t ∈ Icc α β')
    (hYb : ∀ t ≤ T, Y t ∈ Icc α β')
    (hD : ∀ t ≤ T, X t - Y t = X 0 - Y 0 +
      ∫ u in (0 : ℝ)..t, (Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2))) :
    |X T - Y T| ≤ Real.exp (-(T : ℝ) / 2) * |X 0 - Y 0| := by
  set S : ℝ := (T : ℝ) with hSdef
  have hS0 : 0 ≤ S := T.coe_nonneg
  let fX : ℝ → ℝ := fun u => Real.cot (X u.toNNReal / 2)
  let fY : ℝ → ℝ := fun u => Real.cot (Y u.toNNReal / 2)
  have hcX := continuousOn_cot_comp hX hα hβ hXb
  have hcY := continuousOn_cot_comp hY hα hβ hYb
  have hu0 : uIcc (0 : ℝ) S = Icc 0 S := uIcc_of_le hS0
  have hIX : IntervalIntegrable fX volume 0 S := (hu0 ▸ hcX).intervalIntegrable
  have hIY : IntervalIntegrable fY volume 0 S := (hu0 ▸ hcY).intervalIntegrable
  let D : ℝ → ℝ := fun u => (X 0 - Y 0) + ((∫ v in (0 : ℝ)..u, fX v) - ∫ v in (0 : ℝ)..u, fY v)
  have hDe : ∀ τ : ℝ≥0, τ ≤ T → D τ = X τ - Y τ := by
    intro τ hτ
    have hiX : IntervalIntegrable fX volume 0 τ :=
      hIX.mono_set (by rw [uIcc_of_le τ.coe_nonneg, hu0]; exact Icc_subset_Icc le_rfl hτ)
    have hiY : IntervalIntegrable fY volume 0 τ :=
      hIY.mono_set (by rw [uIcc_of_le τ.coe_nonneg, hu0]; exact Icc_subset_Icc le_rfl hτ)
    rw [hD τ hτ, intervalIntegral.integral_sub hiX hiY]
  let E : ℝ → ℝ := fun u => Real.exp u * (D u * D u)
  have hDu : ∀ u ∈ Icc 0 S, D u = X u.toNNReal - Y u.toNNReal := fun u hu => by
    have hτ : u.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    have := hDe u.toNNReal hτ
    rwa [Real.coe_toNNReal _ hu.1] at this
  have hEc : ContinuousOn E (Icc 0 S) := by
    have hxy : Continuous fun u : ℝ => X u.toNNReal - Y u.toNNReal :=
      (hX.comp continuous_real_toNNReal).sub (hY.comp continuous_real_toNNReal)
    refine (Real.continuous_exp.mul (hxy.mul hxy)).continuousOn.congr fun u hu => ?_
    simp only [E, hDu u hu, Pi.mul_apply]
  have hprim : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 S) → ∀ u ∈ Ioo 0 S,
      HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, f v) (f u) u := fun {f} hf u hu =>
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hf.continuousAt (Icc_mem_nhds hu.1 hu.2))
  have hEd : ∀ u ∈ Ioo 0 S, HasDerivAt E
      (Real.exp u * (D u * D u) + Real.exp u * ((fX u - fY u) * D u + D u * (fX u - fY u)))
      u := fun u hu => by
    have hDD : HasDerivAt D (fX u - fY u) u :=
      ((hprim hcX u hu).sub (hprim hcY u hu)).const_add (X 0 - Y 0)
    exact (Real.hasDerivAt_exp u).mul (hDD.mul hDD)
  have hanti : AntitoneOn E (Icc 0 S) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 S) hEc
      (fun u hu => (hEd u (by rwa [interior_Icc] at hu)).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' : u ∈ Icc 0 S := Ioo_subset_Icc_self hu
    have hτ : u.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu'.1]; exact hu'.2
    have hxb := hXb _ hτ
    have hyb := hYb _ hτ
    have key := IGBlueprint.Lib.GapContraction.cot_half_monotone
      ⟨lt_of_lt_of_le hα hxb.1, lt_of_le_of_lt hxb.2 hβ⟩
      ⟨lt_of_lt_of_le hα hyb.1, lt_of_le_of_lt hyb.2 hβ⟩
    simp only [fX, fY]
    rw [hDu u hu']
    set d := X u.toNNReal - Y u.toNNReal
    set c := Real.cot (X u.toNNReal / 2) - Real.cot (Y u.toNNReal / 2)
    have hE0 : 0 < Real.exp u := Real.exp_pos _
    have hk : 0 ≤ -(d * d + 2 * (d * c)) := by nlinarith
    nlinarith [mul_nonneg hE0.le hk]
  have hE : E S ≤ E 0 := hanti (left_mem_Icc.2 hS0) (right_mem_Icc.2 hS0) hS0
  have hDT := hDe T le_rfl
  have hD0 := hDe 0 (zero_le)
  simp only [E] at hE
  simp only [NNReal.coe_zero] at hD0
  rw [hDT, hD0, Real.exp_zero, one_mul] at hE
  set dT := X T - Y T
  set d0 := X 0 - Y 0
  have hkey : dT ^ 2 ≤ (Real.exp (-S / 2) * |d0|) ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have he : ((2 : ℕ) : ℝ) * (-S / 2) = -S := by push_cast; ring
    rw [he, Real.exp_neg]
    have hT0 : 0 < Real.exp S := Real.exp_pos _
    rw [inv_mul_eq_div, le_div_iff₀ hT0]
    nlinarith
  exact abs_le_of_sq_le_sq hkey (by positivity)

/-! ### Three segments -/

open IGBlueprint.Lib.N20_1X in
theorem measurableSet_restTube {T : ℝ≥0} {C : Set ℝ≥0} (hC : C.Countable) (c ε δ : ℝ)
    (y : ℝ≥0 → ℝ) : MeasurableSet {r : Radial | r.rest T ∈ TubeP C c ε δ y} := by
  have : {r : Radial | r.rest T ∈ TubeP C c ε δ y} = ⋂ t ∈ C, {r : Radial |
      |r.W (T + t) - r.W (T + 0) - c * t| ≤ ε ∧ |r.V 0 (T + t) - r.W (T + t) - y t| ≤ δ} := by
    ext r; simp [TubeP, Radial.oneGap, Radial.rest]
  rw [this]
  refine MeasurableSet.biInter hC fun t _ => ?_
  have hW := IGBlueprint.Lib.N20_1T.measurable_W
  have h1 : Measurable fun r : Radial => r.W (T + t) := (measurable_pi_apply _).comp hW
  have h0 : Measurable fun r : Radial => r.W (T + 0) := (measurable_pi_apply _).comp hW
  have h2 : Measurable fun r : Radial => r.V 0 (T + t) := by
    have e : (fun r : Radial => r.V 0 (T + t)) = fun r => (r.past (T + t)).2.1 0 (T + t) := by
      funext r; simp [Radial.past]
    rw [e]
    exact ((measurable_pi_apply _).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).comp (IGBlueprint.Lib.N20_1Z.measurable_past _)
  exact (measurableSet_le (((h1.sub h0).sub_const _).abs) measurable_const).inter
    (measurableSet_le (((h2.sub h1).sub_const _).abs) measurable_const)

open IGBlueprint.Lib.N20_1X in
/-- **Three tube segments in a row** have positive probability: the first from a start within
`ε₀` of `y₀`, each later one from the end of the previous one. -/
theorem chain3 {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * Real.pi))
    {α₁ β₁ δ₁ ε₁ ε₀ c₁ y₀ : ℝ} {T₁ : ℝ≥0} (hα₁ : 0 < α₁) (hαβ₁ : α₁ ≤ β₁)
    (hβ₁ : β₁ < 2 * Real.pi) (hε₁ : 0 < ε₁)
    {y₁ : ℝ≥0 → ℝ} (hy₁ : Continuous y₁) (hyS₁ : ∀ t ≤ T₁, y₁ t ∈ Icc (α₁ + δ₁) (β₁ - δ₁))
    (hyeq₁ : ∀ t ≤ T₁, y₁ t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y₁ u.toNNReal / 2)) - c₁ * t)
    (hx₀ : |x - y₀| ≤ ε₀)
    (hεδ₁ : (ε₁ + ε₀) * Real.exp (1 / (2 * min (Real.sin (α₁ / 2)) (Real.sin (β₁ / 2)) ^ 2) *
      T₁) < δ₁)
    {C₁ : Set ℝ≥0} (hC₁c : C₁.Countable) (hC₁ : C₁ ⊆ Iic T₁) (hT₁ : T₁ ∈ C₁)
    {α₂ β₂ δ₂ ε₂ c₂ : ℝ} {T₂ : ℝ≥0} (hα₂ : 0 < α₂) (hαβ₂ : α₂ ≤ β₂)
    (hβ₂ : β₂ < 2 * Real.pi) (hε₂ : 0 < ε₂)
    {y₂ : ℝ≥0 → ℝ} (hy₂ : Continuous y₂) (hyS₂ : ∀ t ≤ T₂, y₂ t ∈ Icc (α₂ + δ₂) (β₂ - δ₂))
    (hyeq₂ : ∀ t ≤ T₂, y₂ t = y₁ T₁ + (∫ u in (0 : ℝ)..t, Real.cot (y₂ u.toNNReal / 2)) - c₂ * t)
    (hεδ₂ : (ε₂ + δ₁) * Real.exp (1 / (2 * min (Real.sin (α₂ / 2)) (Real.sin (β₂ / 2)) ^ 2) *
      T₂) < δ₂)
    {C₂ : Set ℝ≥0} (hC₂c : C₂.Countable) (hC₂ : C₂ ⊆ Iic T₂) (hT₂ : T₂ ∈ C₂)
    {α₃ β₃ δ₃ ε₃ c₃ : ℝ} {T₃ : ℝ≥0} (hα₃ : 0 < α₃) (hαβ₃ : α₃ ≤ β₃)
    (hβ₃ : β₃ < 2 * Real.pi) (hε₃ : 0 < ε₃)
    {y₃ : ℝ≥0 → ℝ} (hy₃ : Continuous y₃) (hyS₃ : ∀ t ≤ T₃, y₃ t ∈ Icc (α₃ + δ₃) (β₃ - δ₃))
    (hyeq₃ : ∀ t ≤ T₃, y₃ t = y₂ T₂ + (∫ u in (0 : ℝ)..t, Real.cot (y₃ u.toNNReal / 2)) - c₃ * t)
    (hεδ₃ : (ε₃ + δ₂) * Real.exp (1 / (2 * min (Real.sin (α₃ / 2)) (Real.sin (β₃ / 2)) ^ 2) *
      T₃) < δ₃)
    {C₃ : Set ℝ≥0} (hC₃c : C₃.Countable) (hC₃ : C₃ ⊆ Iic T₃) :
    0 < OneRadial q ρ μ w x {r | r ∈ TubeP C₁ c₁ (2 * ε₁) δ₁ y₁ ∧
      r.rest T₁ ∈ {r' : Radial | r' ∈ TubeP C₂ c₂ (2 * ε₂) δ₂ y₂ ∧
        r'.rest T₂ ∈ TubeP C₃ c₃ (2 * ε₃) δ₃ y₃}} := by
  have hp := concat_pos (μ := μ) (w := w) hq hρ hx T₁ (measurableSet_TubeH hC₁c c₁ (2 * ε₁) δ₁ y₁)
    ((measurableSet_TubeP hC₂c c₂ (2 * ε₂) δ₂ y₂).inter
      (measurableSet_restTube (T := T₂) hC₃c c₃ (2 * ε₃) δ₃ y₃)) ?_ ?_
  · refine lt_of_lt_of_le hp (measure_mono fun r hr => ?_)
    exact ⟨(past_mem_TubeH hC₁ _ _ _ _ r).1 hr.1, hr.2⟩
  · exact lt_of_lt_of_le (tubeP_pos hq hρ hx hα₁ hαβ₁ hβ₁ hε₁ hy₁ hyS₁ hyeq₁ hx₀ hεδ₁ hC₁)
      (measure_mono fun r hr => (past_mem_TubeH hC₁ _ _ _ _ r).2 hr)
  · intro r hr
    have hend := (((past_mem_TubeH hC₁ _ _ _ _ r).1 hr) T₁ hT₁).2
    have hyT := hyS₁ T₁ le_rfl
    have hδ₁ : 0 ≤ δ₁ := (abs_nonneg _).trans hend
    rw [abs_le] at hend
    have hgap : r.oneGap T₁ ∈ Icc 0 (2 * Real.pi) :=
      ⟨by linarith [hyT.1], by linarith [hyT.2]⟩
    exact chain2 hq hρ hgap hα₂ hαβ₂ hβ₂ hε₂ hy₂ hyS₂ hyeq₂ (abs_le.2 hend) hεδ₂ hC₂c hC₂ hT₂
      hα₃ hαβ₃ hβ₃ hε₃ hy₃ hyS₃ hyeq₃ hεδ₃ hC₃c hC₃

/-! ### The linear moves of the driver -/

theorem sin_half_ge_half {z : ℝ} (h1 : Real.pi / 3 ≤ z) (h2 : z ≤ 5 * Real.pi / 3) :
    1 / 2 ≤ Real.sin (z / 2) := by
  have h := IGBlueprint.Lib.N20_1W.sin_half_ge (α := Real.pi / 3) (β' := 5 * Real.pi / 3)
    (by positivity) (by linarith [Real.pi_pos]) ⟨h1, h2⟩
  have e1 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have e2 : Real.sin (5 * Real.pi / 3 / 2) = 1 / 2 := by
    rw [show 5 * Real.pi / 3 / 2 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
  rw [e1, e2, min_self] at h
  exact h

theorem inv_min_le_two {y₀ a : ℝ} (h1 : Real.pi / 3 ≤ y₀ - a) (h2 : y₀ + a ≤ 5 * Real.pi / 3)
    (ha : 0 ≤ a) :
    1 / min (Real.sin ((y₀ - a) / 2)) (Real.sin ((y₀ + a) / 2)) ≤ 2 := by
  have hm : 1 / 2 ≤ min (Real.sin ((y₀ - a) / 2)) (Real.sin ((y₀ + a) / 2)) :=
    le_min (sin_half_ge_half h1 (by linarith)) (sin_half_ge_half (by linarith) h2)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The two linear moves** (IG.tex, completion of 20.1): from a gap within `1/100` of `π`,
the driver moves up at speed `10` for time `1/100`, then down at speed `20` for time `1/100`.
The flows stay within `1` of `π`, and the gap goes below `π − 1/20`, then above `π + 1/20`. -/
theorem control {y₀ : ℝ} (hy₀ : |y₀ - Real.pi| ≤ 1 / 100) {T : ℝ≥0} (hT : (T : ℝ) = 1 / 100) :
    ∃ y₂ y₃ : ℝ≥0 → ℝ, Continuous y₂ ∧ Continuous y₃ ∧
      (∀ t ≤ T, y₂ t ∈ Icc (Real.pi - 1) (Real.pi + 1)) ∧
      (∀ t ≤ T, y₂ t = y₀ + (∫ u in (0 : ℝ)..t, Real.cot (y₂ u.toNNReal / 2)) - 10 * t) ∧
      (∀ t ≤ T, y₃ t ∈ Icc (Real.pi - 1) (Real.pi + 1)) ∧
      (∀ t ≤ T, y₃ t = y₂ T + (∫ u in (0 : ℝ)..t, Real.cot (y₃ u.toNNReal / 2)) - (-20) * t) ∧
      y₂ T ≤ Real.pi - 1 / 20 ∧ Real.pi + 1 / 20 ≤ y₃ T := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  rw [abs_le] at hy₀
  have hm₂ := inv_min_le_two (y₀ := y₀) (a := 1 / 4) (by linarith) (by linarith) (by norm_num)
  obtain ⟨y₂, hc₂, hb₂, he₂, hd₂⟩ := lin_flow (y₀ := y₀) (a := 1 / 4) (c := 10) (T := T)
    (by norm_num) (by linarith) (by linarith) (by
      rw [hT, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; nlinarith)
  have hT₂ := hd₂ T le_rfl
  rw [hT] at hT₂
  have hT₂' := abs_le.1 (hT₂.trans (mul_le_mul_of_nonneg_right hm₂ (by norm_num)))
  set z₀ := y₂ T
  have hm₃ := inv_min_le_two (y₀ := z₀) (a := 1 / 2) (by linarith) (by linarith) (by norm_num)
  obtain ⟨y₃, hc₃, hb₃, he₃, hd₃⟩ := lin_flow (y₀ := z₀) (a := 1 / 2) (c := -20) (T := T)
    (by norm_num) (by linarith) (by linarith) (by
      rw [hT, abs_of_neg (by norm_num : (-20 : ℝ) < 0)]; nlinarith)
  have hT₃ := hd₃ T le_rfl
  rw [hT] at hT₃
  have hT₃' := abs_le.1 (hT₃.trans (mul_le_mul_of_nonneg_right hm₃ (by norm_num)))
  refine ⟨y₂, y₃, hc₂, hc₃, fun t ht => ?_, he₂, fun t ht => ?_, he₃, by linarith, by linarith⟩
  · have h := hb₂ t ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := hb₃ t ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-! ### The gap crosses `π` -/

theorem holdGap_tendsto (x : ℝ) : Tendsto (holdGap x) atTop (𝓝 Real.pi) := by
  have he : Tendsto (fun s : ℝ => Real.exp (-s / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const two_pos)
  have h := ((Real.continuous_arccos.tendsto _).comp (he.mul_const (Real.cos (x / 2)))).const_mul 2
  rw [zero_mul, Real.arccos_zero, mul_div_cancel₀ _ two_ne_zero] at h
  exact h

open IGBlueprint.Lib.N20_1X in
/-- **The gap crosses `π` with positive probability** (IG.tex, completion of 20.1): hold the
driver for a time `L`, then move it up for time `T = 1/100`, then down for time `T`. -/
theorem cross_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 (2 * Real.pi))
    {T : ℝ≥0} (hT : (T : ℝ) = 1 / 100) :
    ∃ L : ℝ≥0, 0 < OneRadial q ρ μ w x
      {r | (r.rest L).oneGap T < Real.pi ∧ Real.pi < ((r.rest L).rest T).oneGap T} := by
  have hπ := Real.pi_gt_three
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((holdGap_tendsto x).eventually
    (Metric.closedBall_mem_nhds Real.pi (by norm_num : (0 : ℝ) < 1 / 100)))
  set L : ℝ≥0 := N.toNNReal
  have hL : |holdGap x L - Real.pi| ≤ 1 / 100 := by
    have := hN L (Real.le_coe_toNNReal N)
    rwa [Real.dist_eq] at this
  obtain ⟨y₂, y₃, hc₂, hc₃, hb₂, he₂, hb₃, he₃, hlo, hhi⟩ := control hL hT
  obtain ⟨E₂, hE₂def⟩ : ∃ E : ℝ, E = Real.exp (1 / (2 * min (Real.sin ((Real.pi - 3 / 2) / 2))
      (Real.sin ((Real.pi + 3 / 2) / 2)) ^ 2) * T) := ⟨_, rfl⟩
  have hE₂ : 1 ≤ E₂ := by rw [hE₂def]; exact Real.one_le_exp (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂E⟩ : ∃ d : ℝ, 0 < d ∧ d * (2 * E₂) = 1 / 40 :=
    ⟨1 / 40 / (2 * E₂), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have hδ₂le : δ₂ ≤ 1 / 80 := by nlinarith
  have hm₁ : 0 < min x Real.pi := lt_min hx.1 Real.pi_pos
  have hM₁ : max x Real.pi < 2 * Real.pi := max_lt hx.2 (by linarith)
  obtain ⟨δ₁, hδ₁, hδ₁₂, hδ₁m, hδ₁M⟩ : ∃ d : ℝ, 0 < d ∧ d * (2 * E₂) ≤ δ₂ ∧
      d ≤ min x Real.pi / 2 ∧ d ≤ (2 * Real.pi - max x Real.pi) / 2 := by
    refine ⟨min (δ₂ / (2 * E₂)) (min (min x Real.pi / 2) ((2 * Real.pi - max x Real.pi) / 2)),
      lt_min (by positivity) (lt_min (by linarith) (by linarith)), ?_,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    calc _ ≤ δ₂ / (2 * E₂) * (2 * E₂) := mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by positivity)
      _ = δ₂ := div_mul_cancel₀ _ (by positivity)
  have hdiv : ∀ E : ℝ, 0 < E → (δ₁ / (2 * E) + 0) * E < δ₁ := fun E hE => by
    rw [add_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have key := chain3 (μ := μ) (w := w) hq hρ (Ioo_subset_Icc_self hx)
    (α₁ := min x Real.pi - δ₁) (β₁ := max x Real.pi + δ₁) (δ₁ := δ₁) (ε₀ := 0) (c₁ := 0)
    (y₀ := x) (T₁ := L) (y₁ := fun t : ℝ≥0 => holdGap x t)
    (ε₁ := δ₁ / (2 * Real.exp (1 / (2 * min (Real.sin ((min x Real.pi - δ₁) / 2))
      (Real.sin ((max x Real.pi + δ₁) / 2)) ^ 2) * L)))
    (by linarith) (by linarith [min_le_max (a := x) (b := Real.pi)]) (by linarith)
    (by positivity) ((continuous_holdGap x).comp NNReal.continuous_coe)
    (fun t _ => by
      have h := holdGap_mem hx t.coe_nonneg
      exact ⟨by linarith [h.1], by linarith [h.2]⟩)
    (fun t _ => holdGap_eq hx t) (by simp) (hdiv _ (Real.exp_pos _))
    (Set.countable_singleton L) (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) rfl
    (α₂ := Real.pi - 3 / 2) (β₂ := Real.pi + 3 / 2) (δ₂ := δ₂) (ε₂ := δ₁ / 2) (c₂ := 10)
    (T₂ := T) (y₂ := y₂)
    (by linarith) (by linarith) (by linarith) (by positivity) hc₂
    (fun t ht => ⟨by linarith [(hb₂ t ht).1], by linarith [(hb₂ t ht).2]⟩) he₂
    (by rw [← hE₂def]; nlinarith)
    (Set.countable_singleton T) (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl)) rfl
    (α₃ := Real.pi - 3 / 2) (β₃ := Real.pi + 3 / 2) (δ₃ := 1 / 40) (ε₃ := δ₂ / 2) (c₃ := -20)
    (T₃ := T) (y₃ := y₃)
    (by linarith) (by linarith) (by linarith) (by positivity) hc₃
    (fun t ht => ⟨by linarith [(hb₃ t ht).1], by linarith [(hb₃ t ht).2]⟩) he₃
    (by rw [← hE₂def]; nlinarith)
    (Set.countable_singleton T) (Set.singleton_subset_iff.2 (Set.mem_Iic.2 le_rfl))
  refine ⟨L, lt_of_lt_of_le key (measure_mono fun r hr => ?_)⟩
  simp only [Set.mem_ofPred_eq, TubeP, Set.mem_singleton_iff, forall_eq] at hr ⊢
  obtain ⟨-, ⟨-, g2⟩, -, g3⟩ := hr
  rw [abs_le] at g2 g3
  constructor <;> linarith

end IGBlueprint.Lib.N20_1Q
