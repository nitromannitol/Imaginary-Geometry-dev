import IGBlueprint.Lib.N36_2FinWidCod
import IGBlueprint.Lib.N36_2FinOrd
import IGBlueprint.Lib.N36_2FinSyn
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N16_1FinThr
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N15_8FinTarget

/-!
# Node 36.2, step `ScaleStep`: the change of the scale

`target_scale`: the branch of the scaled field is the branch to the scaled target, for each field. `rule_scale`: the same for the order rule.
`law_scale`: the scale keeps the law of the field. `Dl` lemmas: a dilation keeps `Sparse`, the trace and the order of two points.
`scaleStep`: so the two curves have the same order at almost every pair of points, and `orderStep` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint
open IGBlueprint.Lib.N33_1Fin (dh dh_mem one_sub_ne hasDerivAt_dh)
open SupercriticalConformalCovariance (IsConformalBijection)

local notation "I" => unitInterval

namespace Scl

variable {K s : ℝ} {A : Curve}

theorem smul_H (hs : 0 < s) {z : ℂ} (hz : z ∈ H) : (s * z : ℂ) ∈ H := by
  have h : 0 < z.im := hz
  show 0 < (s * z : ℂ).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos hs h

theorem pt_inj {a b : ℂ} (h : pt a = pt b) : a = b := OnePoint.coe_injective h

theorem arg_cont : ContinuousOn (fun z : ℂ => (1 - z).arg) D := fun z hz => by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h2 : 1 - z ∈ Complex.slitPlane := Or.inl (by
    have := Complex.re_le_norm z
    rw [Complex.sub_re, Complex.one_re]; linarith)
  exact ((Complex.continuousAt_arg h2).comp (f := fun z : ℂ => 1 - z) (by fun_prop)).continuousWithinAt

/-- **The branch of the scaled field is the branch to the scaled target.** -/
theorem target_scale (K : ℝ) {v : ℂ} (hv : v ∈ H) (hs : 0 < s) (g : HField) :
    radialTarget K .bare v (scaleField s g) = radialTarget K .bare (s * v) g := by
  have hs1 : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have ha : ((s:ℂ) * v).arg = v.arg := Complex.arg_real_mul v hs
  have hpts : points dWin = D := N33_1Fin.points_dWin
  have hsv : ((s:ℂ) * v) ∈ H := smul_H hs hv
  have e1 : Word.bare.circular K ((s:ℂ) * v) = Word.bare.circular K v := by
    simp [Word.circular, Word.bare, ha]
  have e2 : Word.bare.diskConstant K ((s:ℂ) * v) = Word.bare.diskConstant K v := by
    have e0 : Word.bare.mean K ((s:ℂ) * v) = Word.bare.mean K v := by
      rw [N36_2Fin.bare_mean K hsv, N36_2Fin.bare_mean K hv]; unfold N9_5Fin.two; rw [ha]
    simp only [Word.diskConstant, e0, e1]
  have d1 : ∀ w : ℂ, DifferentiableOn ℂ (dh w) D := fun w z hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt
  have b1 : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) D :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul arg_cont))
  have c1 : ∀ w : ℂ, EqOn (localCoord (diskToHalf w)) (dh w) D := fun w z hz => N33_1Fin.localCoord_diskToHalf hz
  have t1 : ∀ (w : ℂ) (h : HField), diskTargetField K w h = pullAdd dWin (dh w) (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) h :=
    fun w h => N14_1.pullAdd_congrOn (hpts ▸ c1 w) (fun _ _ => rfl) h
  have e3 : diskTargetField K v (scaleField s g) = diskTargetField K ((s:ℂ) * v) g := by
    rw [t1, t1]
    have hm : MapsTo (fun z : ℂ => (s:ℂ) * z) H H := fun z hz => smul_H hs hz
    have e := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := dWin) (f := fun z : ℂ => (s:ℂ) * z) (a := 0)
      ((differentiable_const _).mul differentiable_id).differentiableOn (fun z _ w _ e => mul_left_cancel₀ hs1 e) hm continuousOn_const
      (g := dh v) (hpts ▸ d1 v) (hpts ▸ N33_1Fin.injOn_dh hv) (hpts ▸ fun z hz => dh_mem hv hz) (hpts ▸ b1) g
    refine e.trans (N14_1.pullAdd_congrOn (fun z _ => ?_) (fun z _ => by simp) g)
    show (s:ℂ) * dh v z = dh (s*v) z
    unfold dh
    rw [show star ((s:ℂ) * v) = s * star v by simp]; ring
  show IGBlueprint.jointDisk K 0 _ = IGBlueprint.jointDisk K 0 _
  rw [e1, e2, e3]

theorem toHalf_scale (hs : 0 < s) (v ζ w : ℂ) : diskToHalf (s * v) (pt ζ) = pt (s * w) ↔ diskToHalf v (pt ζ) = pt w := by
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have e : ∀ x : ℂ, diskToHalf x (pt ζ) = if ζ = 1 then pole else pt ((x - ζ * star x) / (1 - ζ)) := fun _ => rfl
  rw [e, e]
  split_ifs with h
  · exact ⟨fun h => absurd h (OnePoint.infty_ne_coe _), fun h => absurd h (OnePoint.infty_ne_coe _)⟩
  · have h1 : star ((s : ℂ) * v) = s * star v := by simp
    rw [h1, show ((s : ℂ) * v - ζ * (s * star v)) / (1 - ζ) = s * ((v - ζ * star v) / (1 - ζ)) by ring]
    exact ⟨fun h => congrArg pt (mul_left_cancel₀ h0 (pt_inj h)), fun h => congrArg (fun x : ℂ => pt (s * x)) (pt_inj h)⟩

/-- **The order rule in another scale**, for each field. -/
theorem rule_scale (K : ℝ) (hs : 0 < s) {v : ℂ} (hv : v ∈ H) (w : ℂ) (g : HField) :
    Rule K v w (scaleField s g) ↔ Rule K (s * v) (s * w) g := by
  unfold N36_2Fin.Rule
  simp only [target_scale K hv hs, toHalf_scale hs]

theorem bij_scale (hs : 0 < s) : IsConformalBijection (fun z : ℂ => (s:ℂ) * z) H H := by
  have hs1 : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine ⟨((differentiable_const _).mul differentiable_id).differentiableOn, fun z hz => smul_H hs hz,
    fun z _ w _ e => mul_left_cancel₀ hs1 e, fun z hz => ⟨((s⁻¹ : ℝ) : ℂ) * z, smul_H (inv_pos.2 hs) hz, ?_⟩⟩
  show (s:ℂ) * (((s⁻¹ : ℝ) : ℂ) * z) = z
  push_cast; rw [mul_inv_cancel_left₀ hs1]

/-- **The scale keeps the law of the field.** -/
theorem law_scale (K : ℝ) (hs : 0 < s) : Measurable (scaleField s) ∧ (J K).map (scaleField s) = J K := by
  have hU : LQGMetric.ZBAdmissible hWin := N7_1F.hWin_adm
  have hc : ContinuousOn (Word.bare.mean K) (points hWin) := N2_2Integrand.continuousOn_mean Word.bare K
  have hB : IsConformalBijection (fun z : ℂ => (s:ℂ) * z) (points hWin) (points hWin) := bij_scale hs
  have h0 : ContinuousOn (0 : ℂ → ℝ) (points hWin) := continuousOn_const
  refine ⟨N9_5Fin.meas_pull hB h0, ?_⟩
  refine (N9_5Fin.pull_law hU hU hB hc h0).trans ?_
  refine N34_5FinDsk.gff_congr hU ((hc.comp hB.1.continuousOn hB.2.mapsTo).add h0) fun z hz => ?_
  have hz' : z ∈ H := hz
  show Word.bare.mean K (s * z) + 0 = Word.bare.mean K z
  rw [N36_2Fin.bare_mean K (smul_H hs hz'), N36_2Fin.bare_mean K hz', add_zero]
  unfold N9_5Fin.two
  rw [Complex.arg_real_mul z hs]

/-! ### A dilated curve -/

theorem cont_dil (hs : 0 < s) : Continuous (dilation s) := N17_2Rev.continuous_dilation hs

theorem inj_dil (hs : 0 < s) : Function.Injective (dilation s) := N61_1.dilation_injective hs.ne'

/-- A curve with `Sparse` is constant on no interval. -/
theorem nc_of_sparse (h : Sparse A) : NC A.run := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  obtain ⟨t, ⟨v, -, ht⟩, htab⟩ := Metric.mem_closure_iff.1 (h.2 (show (a+b)/2 ∈ I from ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩))
    ((b-a)/4) (by linarith)
  rw [Real.dist_eq, abs_lt] at htab
  have h1 : t ∈ A.times (pt v) := by rw [ht]; rfl
  have h2 : A.run a = pt v := by rw [← hn t ⟨by linarith, by linarith⟩]; exact h1.2
  have h3 : a ∈ A.times (pt v) := ⟨ha, h2⟩
  rw [ht, mem_singleton_iff] at h3
  linarith

/-- The clock of the dilated curve. -/
theorem clock (hs : 0 < s) (hA : Sparse A) : ∃ e : I ≃o I, ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t) := by
  refine run_iso (F := dilation s ∘ A.run) ((cont_dil hs).comp (cont A)).continuousOn fun a ha b hb hab => ?_
  obtain ⟨t, ht, h1⟩ := nc_of_sparse hA a ha b hb hab
  exact ⟨t, ht, fun h2 => h1 (inj_dil hs h2)⟩

variable {e : I ≃o I}

theorem times_dil (hs : 0 < s) (he : ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t)) (x : Sph) (t : I) :
    ((e t : I) : ℝ) ∈ (A.map (dilation s)).times (dilation s x) ↔ (t : ℝ) ∈ A.times x :=
  ⟨fun h1 => ⟨t.2, inj_dil hs ((he t).symm.trans h1.2)⟩, fun h1 => ⟨(e t).2, (he t).trans (congrArg _ h1.2)⟩⟩

theorem single_dil (hs : 0 < s) (he : ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t)) {x : Sph} {t : I}
    (h1 : A.times x = {(t : ℝ)}) : (A.map (dilation s)).times (dilation s x) = {((e t : I) : ℝ)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨(times_dil hs he x t).2 (by rw [h1]; rfl), fun r hr => ?_⟩
  have h2 := (times_dil hs he x (e.symm ⟨r, hr.1⟩)).1 (by rw [OrderIso.apply_symm_apply]; exact hr)
  rw [h1, mem_singleton_iff] at h2
  have h3 := Subtype.ext h2
  rw [← h3, OrderIso.apply_symm_apply]

theorem once_dil (hs : 0 < s) (hA : Sparse A) {v : ℂ} (h1 : Once A v) : Once (A.map (dilation s)) (s * v) := by
  obtain ⟨e, he⟩ := clock hs hA
  have h2 := times_of_once h1
  have h3 : A.firstTime {pt v} ∈ A.times (pt v) := by rw [h2]; rfl
  exact once_of_times (single_dil hs he (t := ⟨_, h3.1⟩) h2)

theorem first_dil (hs : 0 < s) (he : ∀ t : I, (A.map (dilation s)).run (e t) = dilation s (A.run t)) {x : Sph} (hx : x ∈ A.trace) :
    ∃ t : I, A.firstTime {x} = t ∧ (A.map (dilation s)).firstTime {dilation s x} = e t := by
  obtain ⟨k1, k2⟩ := N17_2Step.firstTime_spec hx
  refine ⟨⟨_, k1⟩, rfl, ?_⟩
  refine le_antisymm (N16_1Fin.firstTime_le (e _).2 ((he ⟨_, k1⟩).trans (congrArg _ k2)))
    (N16_1Fin.le_firstTime (e _).2 fun r hr h1 => ?_)
  have h2 := (times_dil hs he x (e.symm ⟨r, hr⟩)).1 (by rw [OrderIso.apply_symm_apply]; exact ⟨hr, h1⟩)
  have h4 : (⟨_, k1⟩ : I) ≤ e.symm ⟨r, hr⟩ := N16_1Fin.firstTime_le h2.1 h2.2
  have h5 := e.monotone h4
  rw [OrderIso.apply_symm_apply] at h5
  exact h5

/-- **The order of two points** of the dilated curve. -/
theorem prior_dil (hs : 0 < s) (hA : Sparse A) (ht : A.trace = closure half) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    Prior (A.map (dilation s)) (s * w) (s * v) ↔ Prior A w v := by
  obtain ⟨e, he⟩ := clock hs hA
  obtain ⟨a, a1, a2⟩ := first_dil hs he (x := pt w) (by rw [ht]; exact subset_closure ⟨w, hw, rfl⟩)
  obtain ⟨b, b1, b2⟩ := first_dil hs he (x := pt v) (by rw [ht]; exact subset_closure ⟨v, hv, rfl⟩)
  have a2 : (A.map (dilation s)).firstTime {pt (s * w)} = e a := a2
  have b2 : (A.map (dilation s)).firstTime {pt (s * v)} = e b := b2
  unfold N36_2Fin.Prior
  rw [a1, a2, b1, b2]
  exact Subtype.coe_lt_coe.trans (e.lt_iff_lt.trans Subtype.coe_lt_coe.symm)

theorem trace_dil (hs : 0 < s) (hA : A.trace = closure half) : (A.map (dilation s)).trace = closure half := by
  rw [N6_3Fin.map_trace_of (cont_dil hs), hA]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩; exact N8_1Fin.dilation_mem hs hx
  · exact ⟨dilation s⁻¹ x, N8_1Fin.dilation_mem (inv_pos.2 hs) hx, PocketExist.dilation_inv hs x⟩

/-- The multiplication keeps the null sets of the half-plane. -/
theorem qmp_mul (hs : 0 < s) : Measure.QuasiMeasurePreserving (fun v : ℂ => (s:ℂ) * v) HA HA := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℂ) hs.ne').restrict (s := H) (t := H) fun v hv => by
    show s • v ∈ H
    rw [Complex.real_smul]; exact smul_H hs hv
  have e : (fun v : ℂ => s • v) = fun v : ℂ => (s:ℂ) * v := funext fun v => Complex.real_smul
  rwa [e] at h

/-- The product of two maps which keep the null sets. -/
theorem qmp_prod {X Y X' Y' : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X}
    {ν : Measure Y} {μ' : Measure X'} {ν' : Measure Y'} [SFinite μ] [SFinite ν] [SFinite μ'] [SFinite ν'] {a : X → X'} {b : Y → Y'}
    (ha : Measure.QuasiMeasurePreserving a μ μ') (hb : Measure.QuasiMeasurePreserving b ν ν') :
    Measure.QuasiMeasurePreserving (Prod.map a b) (μ.prod ν) (μ'.prod ν') := by
  refine ⟨ha.1.prodMap hb.1, ?_⟩
  rw [← Measure.map_prod_map _ _ ha.1 hb.1]
  exact ha.2.prod hb.2

theorem mul_back (hs : 0 < s) (v : ℂ) : (s:ℂ) * (((s⁻¹ : ℝ) : ℂ) * v) = v := by
  push_cast; rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne')]

theorem sparse_dil (hs : 0 < s) (hA : Sparse A) : Sparse (A.map (dilation s)) := by
  constructor
  · filter_upwards [(qmp_mul (inv_pos.2 hs)).ae hA.1] with v hv
    have := once_dil hs hA hv
    rwa [mul_back hs] at this
  · obtain ⟨e, he⟩ := clock hs hA
    intro r hr
    rw [Metric.mem_closure_iff]
    intro ε hε
    set r' : I := e.symm ⟨r, hr⟩
    obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 e.continuous r' ε hε
    obtain ⟨t, ⟨v, hv, ht⟩, h2⟩ := Metric.mem_closure_iff.1 (hA.2 r'.2) δ hδ
    have h3 : t ∈ A.times (pt v) := by rw [ht]; rfl
    refine ⟨e ⟨t, h3.1⟩, ⟨s * v, smul_H hs hv, single_dil hs he (t := ⟨t, h3.1⟩) ht⟩, ?_⟩
    have h4 := h1 ⟨t, h3.1⟩ (by rw [Subtype.dist_eq, dist_comm]; exact h2)
    rw [show e r' = ⟨r, hr⟩ from e.apply_symm_apply _, dist_comm] at h4
    exact h4

end Scl

/-- **The change of the scale.** -/
theorem scaleStep : ScaleStep := by
  intro K _ G _ h s hs
  obtain ⟨hm, hl⟩ := Scl.law_scale K hs
  have h1 := ae_of_ae_map hm.aemeasurable (by rw [hl]; exact h)
  filter_upwards [h, h1] with g ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  refine orderStep _ _ (Scl.trace_dil hs b1) a1 (Scl.sparse_dil hs b3) a3 ?_
  have q := Scl.qmp_prod (Scl.qmp_mul (inv_pos.2 hs)) (Scl.qmp_mul (inv_pos.2 hs))
  have hH : ∀ᵐ p ∂HA.prod HA, p.1 ∈ H ∧ p.2 ∈ H := (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measH)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measH))
  filter_upwards [q.ae b2, a2, hH] with p h2 h3 ⟨h4, h5⟩
  set v := ((s⁻¹ : ℝ) : ℂ) * p.1 with hv
  set w := ((s⁻¹ : ℝ) : ℂ) * p.2 with hw
  have ev : (s:ℂ) * v = p.1 := Scl.mul_back hs _
  have ew : (s:ℂ) * w = p.2 := Scl.mul_back hs _
  have hvH : v ∈ H := Scl.smul_H (inv_pos.2 hs) h4
  have hwH : w ∈ H := Scl.smul_H (inv_pos.2 hs) h5
  have h6 : Prior (G (scaleField s g)) w v ↔ Rule K v w (scaleField s g) := h2
  rw [h3, ← ev, ← ew, Scl.prior_dil hs b3 b1 hvH hwH, h6, Scl.rule_scale K hs hvH]

end IGBlueprint.Lib.N36_2Fin
