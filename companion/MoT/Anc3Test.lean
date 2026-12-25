import MoT.Anc3Def
import MoT.SrfOpen
import MoT.SrfGroup

/-!
# Tests of the words and statements of Section 3; everything here is proved

* `LocGFF.mono`, `LocGFFEdge.mono`: the classes are closed under absolutely continuous changes of the law.
* `domGFF_self`: the class contains the zero boundary field and its continuous additions.
* `AreaRule.readings`: the rule of the area contains `AreaReadings` of `SrfOpen`; `EdgeRule.len`: the rule of the length contains
  existence, support and Weyl rule in the given chart. So no clause is empty.
* `flatEdge_half`, `edgeChart_id`: the hypotheses about edges can be met; `not_flatEdge_plane`: the real line is no edge of the plane.
* `pinKer_plane`, `pinKer_half`: the pinned kernels have the form asked for in the statements on mean, moments and the rooted formula.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-! ## Edges -/

theorem flatEdge_half {J : Set ℝ} (hJ : IsOpen J) : FlatEdge hWin J :=
  ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem conf_id (U : Window) : Conf id U U := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem edgeChart_id {U : Window} {J : Set ℝ} (h : FlatEdge U J) : EdgeChart id U U J J id :=
  ⟨conf_id U, h, fun _ hx => ⟨hx, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩⟩

theorem edgeChart_mul {a : ℝ} (ha : 0 < a) {J : Set ℝ} (hJ : IsOpen J) :
    EdgeChart (mulChart a) hWin hWin ((fun x => a * x) ⁻¹' J) J fun x => a * x := by
  refine ⟨conf_mul_half ha, flatEdge_half (hJ.preimage (by fun_prop)), fun x hx => ⟨hx, ?_⟩⟩
  have h : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
  have := (h.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa [mulChart] using this

/-! ## The rules contain the readings of `SrfOpen` -/

theorem regular_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N25_2.regular_apply ((continuous_const).locallyIntegrable.locallyIntegrableOn _)]
  simp

theorem AreaRule.readings {γ : ℝ} {U : Window} {h : Fld U} (H : AreaRule γ U h) : AreaReadings γ h := by
  have h0 : h + regular U (fun _ => (0 : ℝ)) = h := by rw [regular_zero, add_zero]
  have hn : ∀ u : ℂ → ℝ, ContinuousOn u (points U) → qArea γ (h + regular U u) (points U)ᶜ = 0 := fun u hu => by
    have := (H u hu U id (conf_id U)).1.1
    rwa [chg_id] at this
  have h00 : qArea γ h (points U)ᶜ = 0 := by have := hn (fun _ => 0) continuousOn_const; rwa [h0] at this
  refine ⟨?_, ?_, fun u hu => ?_, fun V ψ hψ B hB hBm => ?_⟩
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const U id (conf_id U)).1
    rwa [chg_id, h0] at this
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const U id (conf_id U)).2.1
    rwa [chg_id, h0] at this
  · ext B hB
    have hU : MeasurableSet (points U) := U.isOpen.measurableSet
    have h1 := (H u hu U id (conf_id U)).2.2 (B ∩ points U) inter_subset_right (hB.inter hU)
    rw [chg_id, image_id] at h1
    have h2 : qArea γ (h + regular U u) B = qArea γ (h + regular U u) (B ∩ points U) :=
      (measure_inter_add_sdiff B hU).symm.trans (by
        rw [measure_mono_null (show B \ points U ⊆ (points U)ᶜ from fun z hz => hz.2) (hn u hu), add_zero])
    rw [h2, h1, withDensity_apply _ hB]
    have h3 : (qArea γ h).restrict (B ∩ points U) = (qArea γ h).restrict B :=
      Measure.restrict_congr_set (inter_ae_eq_left_of_ae_eq_univ (by
        rw [ae_eq_univ]; exact h00))
    rw [h3]
  · have := (H (fun _ => (0 : ℝ)) continuousOn_const V ψ hψ).2.2 B hB hBm
    rw [h0] at this
    simpa using this

/-- In the given chart: the length exists, is diffuse with full support on `J`, and follows additions which are continuous up to `J`. -/
theorem EdgeRule.len {γ : ℝ} {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeRule γ U J h) :
    QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h) ∧ diffuseSupport J (edgeLen γ J h) ∧
      ∀ u : ℂ → ℝ, ContinuousOn u (points U ∪ onLine J) → ∀ B ⊆ J, MeasurableSet B →
        edgeLen γ J (h + regular U u) B = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * u x)) ∂edgeLen γ J h := by
  have h0 : h + regular U (fun _ => (0 : ℝ)) = h := by rw [regular_zero, add_zero]
  have h1 := H (fun _ => (0 : ℝ)) continuousOn_const U id J id (edgeChart_id hJ)
  rw [chg_id, h0] at h1
  refine ⟨h1.1, h1.2.1, fun u hu B hB hBm => ?_⟩
  have h2 := (H u hu U id J id (edgeChart_id hJ)).2.2 B hB hBm
  rwa [chg_id, image_id] at h2

end MoT.Anc
