import MoT.S04L5C
import MoT.S03A8
import MoT.Sk03Bridge

/-!
# 4.L5, part F: the area is a size, on the half-plane and on the punctured plane

`V` is the window on which the area is read (`ℍ`, or the punctured plane), `Φ h` is the image of the area of `h|_V` under `|z|`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Anc S04L4 S03S2

variable {U V : Window} {G : ℂ → ℂ → ℝ} {v γ : ℝ}

/-- The radial addition, on a window. -/
theorem rest_radField (γ : ℝ) (hVU : V ≤ U) {f : C(ℝ, ℝ)} (hf : Tme f) (Y : Fld U) :
    restrictField V (radField γ f Y) = restrictField V (latField γ Y) + regular V fun z => f (Real.log ‖z‖) := by
  have hl : LocallyIntegrable fun z : ℂ => (0 : ℝ) - Q γ * Real.log ‖z‖ := (locallyIntegrable_const (0 : ℝ)).sub (loc_log.smul (Q γ))
  have h1 : (radField γ f Y : Fld U) = latField γ Y + regular U fun z => f (Real.log ‖z‖) := by
    show Y + regular U (fun z => f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) = Y + regular U (fun z => 0 - Q γ * Real.log ‖z‖) + _
    rw [add_assoc, ← reg_add (hl.locallyIntegrableOn _) (hf.locallyIntegrableOn _)]
    congr 2; funext z; ring
  rw [h1, rest_add hVU, rest_reg hVU (hf.locallyIntegrableOn _)]

theorem rest_shift (hVU : V ≤ U) (h : Fld U) (c : ℝ) : restrictField V (shift h c) = restrictField V h + regular V fun _ => c := by
  show restrictField V (h + regular U fun _ => c) = _
  rw [rest_add hVU, rest_reg hVU ((locallyIntegrable_const c).locallyIntegrableOn _)]

theorem measurable_radial (f : C(ℝ, ℝ)) (lam : ℝ) : Measurable fun r : ℝ => ENNReal.ofReal (Real.exp (lam * f (Real.log r))) :=
  ((f.continuous.measurable.comp Real.measurable_log).const_mul lam).exp.ennreal_ofReal

theorem dil_onto (hc : ∀ T : ℝ, Conf (mulChart (Real.exp T)) V V) (T : ℝ) : mulChart (Real.exp T) '' points V = points V := by
  refine Subset.antisymm (mapsTo_iff_image_subset.1 (hc T).maps) fun z hz => ⟨mulChart (Real.exp (-T)) z, (hc (-T)).maps hz, ?_⟩
  show ((Real.exp T : ℝ) : ℂ) * (((Real.exp (-T) : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem mass_points {h : Fld V} (H : Sk03.AreaGood γ h) : qArea γ h univ = qArea γ h (points V) := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [← union_compl_self (points V)]
  exact (measure_union_le _ _).trans (by rw [H.lim.1, add_zero])

/-- The radii of the area. -/
def radArea (γ : ℝ) (V : Window) (h : Fld U) : Measure ℝ := (qArea γ (restrictField V h)).map fun z => ‖z‖

theorem measurable_radArea (γ : ℝ) (hVU : V ≤ U) : Measurable (radArea γ V : Fld U → Measure ℝ) := by
  have h1 : Measurable (qArea γ : Fld V → Measure ℂ) := ((MoT.S03A2M.choice_borel γ).1 V).1
  have h2 : Measurable (restrictField V : Fld U → Fld V) := Lib.N2_3R.measurable_restrictField hVU
  exact (Measure.measurable_map _ measurable_norm).comp (h1.comp h2)

theorem radArea_univ (γ : ℝ) (V : Window) (h : Fld U) : radArea γ V h univ = qArea γ (restrictField V h) univ := by
  unfold radArea; rw [Measure.map_apply measurable_norm MeasurableSet.univ, preimage_univ]

/-- Additions, for one good field. -/
theorem area_weyl (hγ : γ ∈ Ioo 0 2) (hVU : V ≤ U) (h0 : points V ⊆ {0}ᶜ) {Y : Fld U}
    (hY : Sk03.AreaGood γ (restrictField V (latField γ Y))) {f : C(ℝ, ℝ)} (hf : Tme f) :
    Sk03.AreaGood γ (restrictField V (radField γ f Y)) ∧
    radArea γ V (radField γ f Y) = (radArea γ V (latField γ Y)).withDensity fun r => ENNReal.ofReal (Real.exp (γ * f (Real.log r))) := by
  have hu : ContinuousOn (fun z : ℂ => f (Real.log ‖z‖)) (points V) := (log_cont f).mono h0
  obtain ⟨H1, H2⟩ := MoT.S03A2M.area_add hγ hY hu
  rw [← rest_radField γ hVU hf] at H1 H2
  refine ⟨H1, ?_⟩
  have hg := measurable_radial f γ
  unfold radArea
  rw [H2]
  ext B hB
  rw [Measure.map_apply measurable_norm hB, withDensity_apply _ (measurable_norm hB), withDensity_apply _ hB,
    setLIntegral_map hB hg measurable_norm]

/-- Change of chart, for one good field. -/
theorem area_chart (hγ : γ ∈ Ioo 0 2) (hVU : V ≤ U) (hU : ∀ T : ℝ, Conf (mulChart (Real.exp T)) U U)
    (hc : ∀ T : ℝ, Conf (mulChart (Real.exp T)) V V) {h : Fld U} (H : Sk03.AreaGood γ (restrictField V h)) (T a : ℝ) :
    radArea γ V (chg γ U (mulChart (Real.exp T)) (shift h (-a))) univ = ENNReal.ofReal (Real.exp (-(γ * a))) * radArea γ V h univ := by
  obtain ⟨H1, h1⟩ := MoT.S03A2M.area_add hγ H (u := fun _ => -a) continuousOn_const
  rw [← rest_shift hVU] at H1 h1
  obtain ⟨H2, h2⟩ := MoT.S03A4.area_chart hγ H1 (hc T)
  have e : restrictField V (chg γ U (mulChart (Real.exp T)) (shift h (-a))) =
      chg γ V (mulChart (Real.exp T)) (restrictField V (shift h (-a))) := by
    rw [rest_chg γ (hU T) hVU, chg_rest γ (hc T) hVU]
  rw [radArea_univ, radArea_univ, e, mass_points H2, h2 _ subset_rfl V.isOpen.measurableSet, dil_onto hc, ← mass_points H1, h1,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_const, mul_neg]

/-- **The area is a size**, `λ = γ`. -/
theorem size_area (hγ : γ ∈ Ioo 0 2) (hVU : V ≤ U) (h0 : points V ⊆ {0}ᶜ) (hU : ∀ T : ℝ, Conf (mulChart (Real.exp T)) U U)
    (hc : ∀ T : ℝ, Conf (mulChart (Real.exp T)) V V)
    (hl : LocGFF V (((gaussField U G).map (latField γ)).map (restrictField V)))
    (hmom : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, qArea γ (restrictField V (latField γ Y)) (band x) ^ q ∂gaussField U G ≤ C) :
    Size γ γ U G (radArea γ V) := by
  have hgood : ∀ᵐ Y ∂gaussField U G, Sk03.AreaGood γ (restrictField V (latField γ Y)) :=
    ae_of_ae_map (measurable_latField γ).aemeasurable (ae_of_ae_map (Lib.N2_3R.measurable_restrictField hVU).aemeasurable
      ((MoT.Sk03.A2a_of hγ hl).mono fun h H => H.1))
  refine ⟨hγ.1, measurable_radArea γ hVU, hgood.mono fun Y hY f hf => (area_weyl hγ hVU h0 hY hf).2,
    hgood.mono fun Y hY f hf T a => area_chart hγ hVU hU hc (area_weyl hγ hVU h0 hY hf).1 T a, ?_⟩
  obtain ⟨q, h1, h2, C, hC, h⟩ := hmom
  refine ⟨q, h1, h2, C, hC, fun x => (le_of_eq ?_).trans (h x)⟩
  refine lintegral_congr fun Y => ?_
  unfold radArea
  rw [Measure.map_apply measurable_norm measurableSet_Icc]; rfl

/-- What the class gives for the area of a field. -/
theorem ae_rad_area (hγ : γ ∈ Ioo 0 2) (hI : ∀ r : ℝ, 0 < r → (r : ℂ) * Complex.I ∈ points V) {μ : Measure (Fld V)}
    (hμ : LocGFF V μ) : ∀ᵐ h ∂μ, (qArea γ h).map (fun z => ‖z‖) (Iic 0) = 0 ∧ (∀ x, (qArea γ h).map (fun z => ‖z‖) {x} = 0) ∧
      ∀ a b : ℝ, 0 < a → a < b → 0 < (qArea γ h).map (fun z => ‖z‖) (Ioo a b) := by
  filter_upwards [MoT.Sk03.A2a_of hγ hμ, (MoT.S03A8.sections_null hγ V μ hμ).2 0, (S03A5.diffuse_support hγ).1 V μ hμ] with h h1 h2 h3
  refine ⟨?_, fun x => ?_, fun a b ha hab => ?_⟩
  · rw [Measure.map_apply measurable_norm measurableSet_Iic]
    exact measure_mono_null (fun z (hz : ‖z‖ ≤ 0) => (norm_le_zero_iff.1 hz : z = 0)) (h3.1 0)
  · rw [Measure.map_apply measurable_norm (measurableSet_singleton x)]
    exact measure_mono_null (fun z (hz : ‖z‖ = x) => mem_sphere_zero_iff_norm.2 hz) (h2 x)
  · rw [Measure.map_apply measurable_norm measurableSet_Ioo]
    refine (h3.2 (points V ∩ (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b) inter_subset_left (V.isOpen.inter (isOpen_Ioo.preimage continuous_norm)) ?_).trans_le
      (measure_mono inter_subset_right)
    have hr : 0 < (a + b) / 2 := by linarith
    refine ⟨((a + b) / 2 : ℝ) * Complex.I, hI _ hr, ?_⟩
    show ‖(((a + b) / 2 : ℝ) : ℂ) * Complex.I‖ ∈ Ioo a b
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    constructor <;> linarith

end MoT.S04L5
