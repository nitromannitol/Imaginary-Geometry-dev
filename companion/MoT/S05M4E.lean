import MoT.S05M4C
import MoT.S03S2
import MoT.S03A2
import MoT.S03A2M
import MoT.S05M6

/-!
# 5.M4, part E: almost every field is good; the sizes are Borel functions of the field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

open Anc

variable {γ : ℝ}

theorem ae_area (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, Sk03.AreaGood γ h := by
  filter_upwards [S03A2.area_class hγ U μ hμ, S03A2M.class_test.1 U μ hμ] with h h1 h2
  exact ⟨h1.self.lim, h1.self.bands, h2⟩

theorem ae_edge (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} (hμ : LocGFFEdge hWin {0}ᶜ μ) : ∀ᵐ h ∂μ, Sk03.EdgeGood γ {0}ᶜ h := by
  filter_upwards [S03A2.edge_class hγ hWin _ μ flat0 hμ, S03A2M.class_test.2.1 hWin _ μ flat0 hμ] with h h1 h2
  exact ⟨h1.self.lim, h1.self.bands, h2⟩

theorem off_eq : offMarks (![0] : Fin 1 → ℂ) = deletedPlane := by
  unfold offMarks deletedPlane; rw [S03S2.range_zero]

theorem ae_cone (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ h ∂coneField γ W, Sk03.AreaGood γ (restrictField deletedPlane h) := by
  have h1 := (((S03S2.fields hγ).2.2.2.2.2.2.2 W hW).1).1
  rw [off_eq] at h1
  exact ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable (ae_area hγ h1)

theorem measurable_area (γ : ℝ) (U : Window) {B : Set ℂ} (hB : MeasurableSet B) : Measurable fun h : Fld U => qArea γ h B :=
  (Measure.measurable_coe hB).comp ((S03A2M.choice_borel γ).1 U).1

theorem measurable_size (γ : ℝ) (g : Anc.Gauge) (a : ℝ) : Measurable fun h : HField => g.size γ univ h a := by
  cases g with
  | area => simp only [size_area]; exact measurable_area γ hWin measurableSet_ball
  | len s =>
    simp only [size_len, bank_edge]
    exact (Measure.measurable_coe (measurable_const_mul s.sign measurableSet_Ioc)).comp ((S03A2M.choice_borel γ).2 hWin _ flat0).1

theorem measurable_disc (γ a : ℝ) : Measurable fun h : PlaneField => discSize γ univ h a := by
  simp only [size_disc]
  exact (measurable_area γ deletedPlane measurableSet_ball).comp (Lib.N2_3R.measurable_restrictField le_top)

/-- The size in the chart `z ↦ s z`. -/
theorem size_dil (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.AreaGood γ h) (H' : Sk03.EdgeGood γ {0}ᶜ h) (g : Anc.Gauge) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    g.size γ univ (chg γ hWin (mulChart s) h) a = g.size γ univ h (s * a) := by
  cases g with
  | area => rw [size_area, size_area, (half_dil hγ H hs).1]
  | len t => rw [size_len, size_len, len_dil hγ H' hs]

theorem conf_del {s : ℂ} (hs : s ≠ 0) : Conf (mulChart s) deletedPlane deletedPlane := by
  refine ⟨(conf_mul_plane hs).diff.mono (subset_univ _), (conf_mul_plane hs).inj.mono (subset_univ _), fun z hz => ?_⟩
  have e : points deletedPlane = {0}ᶜ := isOpen_compl_singleton.interior_eq
  rw [e] at hz ⊢
  exact mul_ne_zero hs hz

theorem disc_dil (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {s : ℂ} (hs : s ≠ 0) (a : ℝ) :
    discSize γ univ (chg γ ⊤ (mulChart s) h) a = discSize γ univ h (‖s‖ * a) := by
  rw [size_disc, size_disc]
  unfold planeArea
  rw [S03S2.rest_chg γ (conf_mul_plane hs) le_top, ← S03S2.chg_rest γ (conf_del hs) le_top,
    (area_dil hγ H hs (conf_del hs) (conf_del (inv_ne_zero hs))).1]

/-- A random chart `z ↦ x(h) z` is Borel if `x` is. -/
theorem aemeasurable_dil (γ : ℝ) {U : Window} (hU : ∀ s : ℝ, 0 < s → Conf (mulChart s) U U) {μ : Measure (Fld U)} {x : Fld U → ℝ}
    (hx : AEMeasurable x μ) (h0 : ∀ᵐ h ∂μ, 0 < x h) : AEMeasurable (fun h => rescale γ (x h) 0 h) μ := by
  simp only [rescale_eq]
  exact S05M6.aemeasurable_chg γ (F := fun h => mulChart (x h)) aemeasurable_id (h0.mono fun h hh => hU _ hh) fun z _ =>
    (Complex.measurable_ofReal.comp_aemeasurable hx).mul_const z

end MoT.S05M4
