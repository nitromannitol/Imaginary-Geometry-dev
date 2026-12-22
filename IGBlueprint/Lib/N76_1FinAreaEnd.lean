import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinGood
import IGBlueprint.Lib.N76_1FinTransport

/-!
# Node 76.1, step 6: the area measure of a good sample and its coordinate change

`step_area_end`: from the window property of the circle averages, the area measure of every pull-back
exists and is carried by the chart to the weighted area measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1ZeroWidth N76_1CirclePatch N76_1FreeWindowCore

theorem pullAdd_id {U : Window} {b : ℂ → ℝ} (hb : ∀ z, b z = 0) (h : Fld U) :
    pullAdd U id b h = h := by
  have hb' : b = fun _ => 0 := funext hb
  subst hb'
  obtain ⟨P, p1, p2, -, p4⟩ := N4_6FieldCompose.pullAdd_rule (U := U) (V := U) differentiableOn_id
    (injOn_id _) (mapsTo_id _) (b := fun _ => (0 : ℝ)) continuousOn_const
  have hP : ∀ φ, P φ = φ := fun φ => by
    ext z
    by_cases hz : z ∈ points U
    · have := p4 φ z hz
      simpa using this
    · have h1 : P φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (by
        have := p1 φ h
        rwa [image_id] at this)
      have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      rw [h1, h2]
  ext φ
  rw [p2, hP]
  simp

/-- The pull-back rule for integrals over the image of a chart. -/
theorem integral_image {V : Set ℂ} (hV : IsOpen V) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F V)
    (hi : InjOn F V) (g : ℂ → ℝ) :
    ∫ y in F '' V, g y = ∫ x in V, ‖deriv F x‖ ^ (2 : ℝ) * g (F x) := by
  have hd : ∀ z ∈ V, DifferentiableAt ℂ F z := fun z hz => hF.differentiableAt (hV.mem_nhds hz)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet
    (fun z hz => (hd z hz).real_of_complex.hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hV.measurableSet fun z hz => ?_
  simp only [smul_eq_mul]
  rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd z hz), Real.rpow_two]

theorem quantumQ_mul {γ : ℝ} (hγ : 0 < γ) : γ * quantumQ γ = 2 + γ ^ 2 / 2 := by
  unfold quantumQ
  field_simp

theorem measurable_circle {V : Window} (g : Fld V) (ε : ℝ) :
    Measurable fun z : ℂ => quantumCircle g z ε :=
  (N76_1Readings.measurable_quantumCircle V).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem eventually_small {p : ℝ → Prop} (h : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Ioo 0 η, p r) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), p r := by
  obtain ⟨η, hη, h⟩ := h
  exact mem_of_superset (Ioo_mem_nhdsGT hη) h

theorem patch_cont {V : Window} {g : Fld V} (hg : CirclePatch g (points V)) {K : Set ℂ}
    (hKV : K ⊆ points V) (hK : IsCompact K) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun z => quantumCircle g z ε) K) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, closedBall z ε ⊆ points V := by
  obtain ⟨δ, hδ, h1, h2⟩ := hg K hKV hK
  refine ⟨eventually_small ⟨δ, hδ, fun ε hε => ?_⟩,
    eventually_small ⟨δ, hδ, fun ε hε z hz => (h2 z hz ε hε).1⟩⟩
  exact h1.comp (f := fun z : ℂ => (z, ε)) (continuous_id.prodMk continuous_const).continuousOn
    fun z hz => ⟨hz, hε⟩

theorem deriv_pos {V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) : ∀ z ∈ points V, 0 < ‖deriv F z‖ := fun _ hz =>
  norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hF hi hz)

theorem corr_cont {V : Window} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) {v : ℂ → ℝ} (hv : ContinuousOn v (F '' points V)) (Q : ℝ) :
    ContinuousOn (fun z => v (F z) + Q * Real.log ‖deriv F z‖) (points V) :=
  (hv.comp hF.continuousOn (mapsTo_image _ _)).add (continuousOn_const.mul
    ((hF.deriv V.isOpen).continuousOn.norm.log fun z hz => (deriv_pos hF hi z hz).ne'))

/-- The area measure of a pull-back. -/
theorem area_transport {U V : Window} (hU : Bornology.IsBounded (points U)) {h : Fld U}
    (hh : ChartGood h) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : F '' points V ⊆ points U) {v : ℂ → ℝ} (hv : ContinuousOn v (points U)) {γ : ℝ}
    (hγ : 0 < γ) {c c' : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1))
    {μ : Measure ℂ} (hW : HasWindowProperty volume (F '' points V) γ (γ ^ 2 / 2) c c'
      (fun y r => areaProc h y r + v y) μ) :
    let g := pullAdd V F (fun z => v (F z) + quantumQ γ * Real.log ‖deriv F z‖) h
    let ν := areaLimit γ g
    CirclePatch g (points V) ∧ AreaLimit γ g ν ∧ diffuseSupport (points V) ν ∧ ν.map F = μ := by
  intro g ν
  have hm' : MapsTo F (points V) (points U) := mapsTo_iff_image_subset.2 hm
  have hb := corr_cont hF hi (hv.mono hm) (quantumQ γ)
  have hraw := raw_pull hh hF hi hm' hb
  have hpatch : CirclePatch g (points V) := hraw.patch Subset.rfl
  obtain ⟨hDo, F', T, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := N76_1.chart V.isOpen hF hi
  have hu : ContinuousOn (fun z => ‖deriv F z‖) (points V) := (hF.deriv V.isOpen).continuousOn.norm
  have key := transport (vol := volume) V.isOpen hDo (F := F') (T := T)
    ⟨i1, i2, i4, i5, i6, i7, i8, i9⟩ (quantumQ_mul hγ) hu (deriv_pos hF hi)
    (fun f => by
      rw [integral_image V.isOpen hF hi]
      exact setIntegral_congr_fun V.isOpen.measurableSet fun z hz => by simp only [i3 hz])
    hW hc hc' (R := fun ε z => quantumCircle g z ε) (measurable_circle g)
    (fun K hKV hK => (patch_cont hpatch hKV hK).1)
    (by
      intro K hKV hK δ hδ
      have hUc := compl_nonempty_of_isBounded hU
      filter_upwards [eventually_small (unif_read hh hF hi hm' hK hKV (half_pos hδ)),
        eventually_small (avg_small hb hK hKV (half_pos hδ)),
        eventually_small (small_mul hK (hu.mono hKV) (ρ := fun z => coarseRad (points U) (F z))
          ((continuous_coarseRad _).comp_continuousOn (hF.continuousOn.mono hKV))
          fun z hz => coarseRad_pos U.isOpen hUc (hm' (hKV hz))),
        (patch_cont hpatch hKV hK).2, self_mem_nhdsWithin] with ε e1 e2 e3 e4 e5 z hz
      have h1 := e1 z hz
      have h2 := e2 z hz
      rw [i3 (hKV hz), hraw.quantum ⟨e5, e4 z hz⟩]
      unfold areaProc
      rw [min_eq_left (e3 z hz)]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (A := fun ε => {z | closedBall z ε ⊆ points V}) (fun K hKV hK => (patch_cont hpatch hKV hK).2)
    (m := localArea γ g) (fun ε => rfl)
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨hpatch, k1, k2, ?_⟩
  rw [← k3]
  refine Measure.map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 k1.1] with z hz
  exact (i3 (not_not.1 hz)).symm

/-- **Step 6.** -/
theorem step_area_end : StepAreaEnd := by
  intro γ hγ c c' hc hc' U hU h hh μ hW
  have hid := area_transport (V := U) hU hh (F := id) differentiableOn_id (injOn_id _)
    (by rw [image_id]) (v := fun _ => 0) continuousOn_const hγ.1 hc hc' (μ := μ) (by
      rw [image_id]
      exact hasWindow_congr U.isOpen (fun _ _ _ _ => add_zero _) hW)
  rw [pullAdd_id (fun z => by simp)] at hid
  obtain ⟨a1, a2, a3, a4⟩ := hid
  rw [Measure.map_id] at a4
  refine ⟨a1, a2, a3, fun V F v hF hi hm hv => ?_⟩
  refine area_transport hU hh hF hi hm hv hγ.1 hc hc' ?_
  rw [a4]
  have h1 := hasWindowProperty_of_add_continuous U.isOpen hW
    (Z' := fun y r => areaProc h y r + v y)
    (hW.1.add (hv.comp continuousOn_fst fun p hp => hp.1)) hv (R := fun _ => 1) continuousOn_const
    (fun _ _ => one_pos) (fun _ _ _ _ _ => rfl)
  exact hasWindow_restrict U.isOpen (N76_1.chart V.isOpen hF hi).1 hm h1

end IGBlueprint.Lib.N76_1Fin
