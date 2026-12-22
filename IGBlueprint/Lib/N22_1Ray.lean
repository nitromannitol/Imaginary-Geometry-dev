import IGBlueprint.Lib.N22_1FinPathDef
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N21_3FinCanon
import IGBlueprint.Lib.N20_0CausalTrace

/-!
# Node 22.1, uniqueness: a stopped ray is determined by its centre value

Two admissible rays, stopped at their exits from `V`, which follow the separator equation from every
early time and have the same centre value up to the smaller exit time, are equal
(`ray_eq_of_noise`). Eliminating the driver from the separator equation gives an equation for the
separator driven by the centre value only; its solutions contract exponentially
(`X_eq_of_noise`). Then the drivers agree, and the trace is read from the driver
(`eta_eq_of_driver`), so both rays exit at the same time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin

namespace IGBlueprint.Lib.N22_1Ray

open IGBlueprint.Lib.N20_0

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

/-! ### Decay of the square -/

/-- A primitive `D` of `f` with `D f ≤ -(a/2) D²` decays at rate `a` in the square. -/
theorem sq_decay {D f : ℝ → ℝ} {a s t : ℝ} (hst : s ≤ t) (hf : IntervalIntegrable f volume s t)
    (hD : ∀ v ∈ Icc s t, D v = D s + ∫ r in s..v, f r)
    (hs : ∀ᵐ v ∂volume, v ∈ Icc s t → D v * f v ≤ -(a / 2) * D v ^ 2) :
    Real.exp (a * t) * D t ^ 2 ≤ Real.exp (a * s) * D s ^ 2 := by
  let D' : ℝ → ℝ := fun v => D s + ∫ r in s..v, f r
  have h0 : s ∈ uIcc s t := left_mem_uIcc
  have hA : AbsolutelyContinuousOnInterval D' s t :=
    ((LipschitzWith.const (D s)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hexp : AbsolutelyContinuousOnInterval (fun v : ℝ => Real.exp (a * v)) s t :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn)
  have hE := (hexp.mul (hA.mul hA)).integral_deriv_eq_sub
  have hneg : ∀ᵐ v ∂volume.restrict (Icc s t),
      deriv ((fun v : ℝ => Real.exp (a * v)) * (D' * D')) v ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hs, hf.ae_hasDerivAt_integral] with v hv hd hvI
    have hd1 : HasDerivAt D' (f v) v :=
      (hd (by rwa [uIcc_of_le hst]) s h0).const_add (D s)
    have hd2 : HasDerivAt (fun v : ℝ => Real.exp (a * v)) (Real.exp (a * v) * (a * 1)) v :=
      ((hasDerivAt_id v).const_mul a).exp
    rw [(hd2.mul (hd1.mul hd1)).deriv]
    have h1 := hv hvI
    have h2 : D' v = D v := (hD v hvI).symm
    simp only [Pi.mul_apply, h2]
    have h3 := Real.exp_pos (a * v)
    have h4 : Real.exp (a * v) * (a * 1) * (D v * D v) +
        Real.exp (a * v) * (f v * D v + D v * f v) =
        2 * (Real.exp (a * v) * (D v * f v + a / 2 * D v ^ 2)) := by ring
    rw [h4]
    have h5 : D v * f v + a / 2 * D v ^ 2 ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos h3.le h5
    linarith
  have hint : ∫ v in s..t, deriv ((fun v : ℝ => Real.exp (a * v)) * (D' * D')) v ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]
    refine integral_nonpos_of_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hneg
  rw [hE] at hint
  simp only [Pi.mul_apply] at hint
  have e1 : D' t = D t := (hD t ⟨hst, le_rfl⟩).symm
  have e2 : D' s = D s := by simp [D']
  rw [e1, e2] at hint
  nlinarith

/-! ### The separator equation up to a time -/

theorem passiveUp_mono {e : PlaneRay} {S T : ℝ} (h : PassiveUp e T) (hS : S ≤ T) :
    PassiveUp e S := fun r hr => by
  obtain ⟨h1, h2, h3⟩ := h r (hr.trans hS)
  have hsub : Ioc r S ⊆ Ioc r T := Ioc_subset_Ioc_right hS
  exact ⟨ae_restrict_of_ae_restrict_of_subset hsub h1, h2.mono_set hsub,
    fun t ht => h3 t ⟨ht.1, ht.2.trans hS⟩⟩

/-- The cotangent of the half gap is integrable. -/
theorem intervalIntegrable_cot {e : PlaneRay} (hX : Continuous e.X) {S T : ℝ} (h : PassiveUp e T)
    (hST : S ≤ T) : IntervalIntegrable (fun v => Real.cot (e.X v / 2)) volume S T := by
  obtain ⟨h1, h2, -⟩ := h S hST
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hST]
  refine Integrable.mono' h2
    (GapContraction.measurable_cot'.comp (hX.measurable.div_const 2)).aestronglyMeasurable ?_
  filter_upwards [h1] with v hv
  rw [Real.norm_eq_abs, Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hv, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hv.le) (Real.abs_cos_le_one _)

/-- The gap is almost everywhere in the open interval. -/
theorem ae_mem_Ioo {e : PlaneRay} {S T : ℝ} (h : PassiveUp e T) (hST : S ≤ T)
    (hI : ∀ t ≤ T, e.X t ∈ Icc 0 (2 * π)) :
    ∀ᵐ v ∂volume, v ∈ Icc S T → e.X v ∈ Ioo 0 (2 * π) := by
  have h1 := (ae_restrict_iff' measurableSet_Ioc).1 (h S hST).1
  have hne : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ S := by simp [ae_iff]
  filter_upwards [h1, hne] with v hv hvS hvI
  have hs := hv ⟨lt_of_le_of_ne hvI.1 (Ne.symm hvS), hvI.2⟩
  obtain ⟨ha, hb⟩ := hI v hvI.2
  refine ⟨lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_⟩
  · rw [← h0] at hs; simp at hs
  · rw [h0] at hs; simp at hs

theorem dco_sub_uco (hp : p.good) : 0 < dco p - uco p := by
  have h1 := Real.sqrt_pos.2 hp.1
  have : dco p - uco p = (Real.sqrt p.q)⁻¹ := by
    unfold dco uco; field_simp; ring
  rw [this]; positivity

/-- **The separator is determined by the centre value.** -/
theorem X_eq_of_noise (hp : p.good) {e e' : PlaneRay} {T : ℝ} (hX : Continuous e.X)
    (hX' : Continuous e'.X) (hI : ∀ t ≤ T, e.X t ∈ Icc 0 (2 * π))
    (hI' : ∀ t ≤ T, e'.X t ∈ Icc 0 (2 * π)) (hP : PassiveUp e T) (hP' : PassiveUp e' T)
    (hN : ∀ t ≤ T, centerValue e p t = centerValue e' p t) : EqOn e.X e'.X (Iic T) := by
  intro t ht
  have hd := dco_pos hp
  have hk := dco_sub_uco hp
  set k := dco p - uco p with hkd
  set a := dco p / k with had
  have ha : 0 < a := div_pos hd hk
  have hak : a * k = dco p := div_mul_cancel₀ _ hk.ne'
  have key : ∀ s ≤ t, Real.exp (a * t) * (e.X t - e'.X t) ^ 2 ≤
      Real.exp (a * s) * (2 * π) ^ 2 := fun s hs => by
    have hQ := passiveUp_mono hP ht
    have hQ' := passiveUp_mono hP' ht
    have hi := intervalIntegrable_cot hX hQ hs
    have hi' := intervalIntegrable_cot hX' hQ' hs
    have h1 := sq_decay (D := fun v => e.X v - e'.X v) (a := a)
      (f := fun v => a * (Real.cot (e.X v / 2) - Real.cot (e'.X v / 2))) hs
      ((hi.sub hi').const_mul a) (fun v hv => ?_) ?_
    · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have b := hI s (hs.trans ht)
      have b' := hI' s (hs.trans ht)
      exact sq_le_sq' (by linarith [b.1, b'.2]) (by linarith [b.2, b'.1])
    · have hsub : uIcc s v ⊆ uIcc s t := by
        rw [uIcc_of_le hv.1, uIcc_of_le hs]; exact Icc_subset_Icc le_rfl hv.2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi.mono_set hsub)
        (hi'.mono_set hsub), ← (hQ s hs).2.2 v hv, ← (hQ' s hs).2.2 v hv]
      have n1 := hN v (hv.2.trans ht)
      have n2 := hN s (hs.trans ht)
      rw [centerValue_eq, centerValue_eq] at n1 n2
      refine mul_left_cancel₀ hk.ne' ?_
      rw [mul_add, ← mul_assoc, mul_comm k a, hak, hkd]
      linear_combination n2 - n1
    · filter_upwards [ae_mem_Ioo hQ hs fun r hr => hI r (hr.trans ht),
        ae_mem_Ioo hQ' hs fun r hr => hI' r (hr.trans ht)] with v h2 h3 hv
      have m := h2 hv
      have m' := h3 hv
      have h4 : (e.X v - e'.X v) * (Real.cot (e.X v / 2) - Real.cot (e'.X v / 2)) ≤
          -(1 / 2) * (e.X v - e'.X v) ^ 2 := by
        rcases le_total (e'.X v) (e.X v) with hh | hh
        · have h5 := GapContraction.antitoneOn_cot_half m' m hh
          simp only at h5
          nlinarith
        · have h5 := GapContraction.antitoneOn_cot_half m m' hh
          simp only at h5
          nlinarith
      have := mul_le_mul_of_nonneg_left h4 ha.le
      linarith
  have hlim : Tendsto (fun s : ℝ => Real.exp (a * s) * (2 * π) ^ 2) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)).mul_const
      ((2 * π) ^ 2)
  have h0 : Real.exp (a * t) * (e.X t - e'.X t) ^ 2 ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Iic_mem_atBot t] with s hs using key s hs)
  have h1 : (e.X t - e'.X t) ^ 2 ≤ 0 := by
    by_contra hh
    exact absurd h0 (not_le.2 (mul_pos (Real.exp_pos _) (not_le.1 hh)))
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

/-! ### The trace is read from the driver -/

/-- The distance of the trace from the finite tip, for a ray generated up to `T`. -/
theorem dist_finiteTip {a : PlaneRay} {T : ℝ} (ha : a.geometricTo T) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) : ‖a.η t - finiteExteriorTip a.U s t‖ ≤ 5 * Real.exp s := by
  let u := (t - s).toNNReal
  have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have he : s + (u : ℝ) = t := by rw [hu]; ring
  have hat := (ha.2.2.2 s (hst.trans htT)).2.1
  have hstep := (ha.2.2.2 s (hst.trans htT)).2.2.2 u (he.le.trans htT)
  let z := (a.inward s).tip u
  have hsub : radialDomain (a.inward s).W u ⊆ D := N20_1.radialDomain_subset
  have hz : z ∈ closure D := closure_mono hsub (N20_2.radialTip_mem_closure hstep.1)
  have hAz : a.inv s (pt z) = pt (a.η t) := by simpa only [he] using hstep.2.1
  have hz₀ : z ≠ 0 := by
    intro h
    have hA₀ : a.inv s (pt 0) = pole := hat.1.2.1
    rw [h, hA₀] at hAz
    exact SphereRiemann.pt_ne_pole _ hAz.symm
  have htip := (radial_geometry_of_cis (inward_cis_exteriorDriver a s)).2.2.2
  have hz' : z = radialInv (exteriorDriver a.U s) u (cis (-a.U t)) := by
    show radialTip (a.inward s).W u = _
    rw [htip]
    simp only [radialTip, exteriorDriver, he]
  have hF : finiteExteriorTip a.U s t = (Real.exp s : ℂ) / z := by
    unfold finiteExteriorTip finiteExterior
    rw [hz', div_eq_mul_inv]
  rw [hF]
  simpa only [hAz, SphereRiemann.value_pt] using
    (KoebeAreaBound.exterior_estimates hat.1 (mem_insert _ _)).2 z hz hz₀

/-- The finite tip reads the driver up to its time only. -/
theorem finiteTip_congr {W W' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (h : EqOn W W' (Iic t)) :
    finiteExteriorTip W s t = finiteExteriorTip W' s t := by
  have hu : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have hc : ∀ r ≤ (t - s).toNNReal, cis (exteriorDriver W s r) = cis (exteriorDriver W' s r) :=
    fun r hr => by
      have h1 : (r : ℝ) ≤ t - s := hu ▸ NNReal.coe_le_coe.2 hr
      unfold exteriorDriver
      rw [h (mem_Iic.2 (by linarith : s + (r : ℝ) ≤ t))]
  unfold finiteExteriorTip finiteExterior
  rw [(radial_geometry_prefix_of_cis hc _ le_rfl).2.2.1, h (mem_Iic.2 le_rfl)]

/-- **Rays generated up to `T` with the same driver up to `T` have the same trace up to `T`.** -/
theorem eta_eq_of_driver {e e' : PlaneRay} {T : ℝ} (h : e.geometricTo T) (h' : e'.geometricTo T)
    (hU : EqOn e.U e'.U (Iic T)) : EqOn e.η e'.η (Iic T) := by
  intro t ht
  have key : ∀ s ≤ t, ‖e.η t - e'.η t‖ ≤ 10 * Real.exp s := fun s hs => by
    have h1 := dist_finiteTip h hs ht
    have h2 := dist_finiteTip h' hs ht
    rw [← finiteTip_congr hs (hU.mono (Iic_subset_Iic.2 ht)), norm_sub_rev] at h2
    calc ‖e.η t - e'.η t‖ = ‖(e.η t - finiteExteriorTip e.U s t) +
          (finiteExteriorTip e.U s t - e'.η t)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hlim : Tendsto (fun s : ℝ => 10 * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (10 : ℝ)
  have h0 : ‖e.η t - e'.η t‖ ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Iic_mem_atBot t] with s hs using key s hs)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! ### The ray -/

/-- **A stopped ray is determined by its centre value.** -/
theorem ray_eq_of_noise {p : Seed} (hp : p.good) {V : Window} (hV0 : (0 : ℂ) ∈ points V)
    (hVc : IsCompact (closure (points V))) {e e' : PlaneRay} (h : Adm p V e) (h' : Adm p V e')
    (hP : PassiveUp e (e.exitTime V)) (hP' : PassiveUp e' (e'.exitTime V))
    (hN : ∀ t ≤ min (e.exitTime V) (e'.exitTime V), centerValue e p t = centerValue e' p t) :
    e = e' := by
  set T := min (e.exitTime V) (e'.exitTime V) with hT
  have hTe : T ≤ e.exitTime V := min_le_left _ _
  have hTe' : T ≤ e'.exitTime V := min_le_right _ _
  have hg := h.geometricTo_le hTe
  have hg' := h'.geometricTo_le hTe'
  have hX : EqOn e.X e'.X (Iic T) := X_eq_of_noise hp h.continuous_X h'.continuous_X
    (fun t ht => (hg.2.2.2 t ht).1) (fun t ht => (hg'.2.2.2 t ht).1) (passiveUp_mono hP hTe)
    (passiveUp_mono hP' hTe') hN
  have hU : EqOn e.U e'.U (Iic T) := fun t ht => by
    have h1 := hN t ht
    rw [centerValue_eq, centerValue_eq, hX ht] at h1
    exact mul_left_cancel₀ (dco_pos hp).ne' (by linarith)
  have hsp : SamePast e e' T := ⟨hU, hX, eta_eq_of_driver hg hg' hU⟩
  have hexit : e'.exitTime V = e.exitTime V := by
    rcases le_total (e.exitTime V) (e'.exitTime V) with hh | hh
    · exact exitTime_congr hsp h.leaves (le_min le_rfl hh)
    · exact (exitTime_congr hsp.symm h'.leaves (le_min hh le_rfl)).symm
  have hTx : e.exitTime V ≤ T := le_min le_rfl hexit.ge
  rw [← h.fixed, ← h'.fixed, hexit]
  exact hsp.absolute_eq hTx

end IGBlueprint.Lib.N22_1Ray
