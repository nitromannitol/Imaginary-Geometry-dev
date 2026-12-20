import IGBlueprint.Lib.N1_1PhysicalTail
import IGBlueprint.Lib.N1_1Life

/-! The conditional continuation as a gap in physical units. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open scoped ENNReal
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem reciprocal_gap_dilation {c : Curve} (hc : GoodD c) {α : ℝ} (hα : 0 < α)
    (hd : GoodD (c.map (dilation α⁻¹))) (v s : ℝ) :
    α * gapR univ v (c.map (dilation α⁻¹)) (s / α^2) = gapR univ (α * v) c s := by
  let k : ℝ≥0 := ⟨α⁻¹,inv_nonneg.mpr hα.le⟩
  have hk : 0 < k := NNReal.coe_pos.mp (inv_pos.mpr hα)
  have hh := gapR_map_dilation hk (mem_univ c) hc (mem_univ _) hd (α * v) (s / α^2)
  change gapR univ (α⁻¹ * (α * v)) (c.map (dilation α⁻¹)) (s / α^2) =
    α⁻¹ * gapR univ (α * v) c (s / α^2 / (α⁻¹)^2) at hh
  rw [inv_mul_cancel_left₀ hα.ne',show s / α^2 / (α⁻¹)^2 = s by field_simp] at hh
  rw [hh,mul_inv_cancel_left₀ hα.ne']

theorem physical_continuation {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x))
    {E : Set Curve} {Φ : Curve → ℝ≥0∞} (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ w ∈ unitInterval, Φ (c.part 0 w) = capU c w)
    {u : ℝ≥0} (hu : 0 < u) {x : ℝ} (hx : 0 ≤ x)
    {a : Curve} {f : SphereMap} {U : Region} {ν : Measure Curve}
    (hU : IsComp (half \ a.trace) U) (hf : ChordChart f U a.finish pole)
    (hq : MarkQ G x a f ν)
    (hp : ∀ᵐ d ∂ν, (a,d.map f) ∈ goodPairs (passStop Φ u) E) :
    ∃ y : ℝ, 0 ≤ y ∧ ∃ Z : Curve → Curve,
      (∀ F : Curve → ℝ, Measurable F →
        (∫ d, F (N1_1J.joinC (a,d.map f)) ∂ν) = ∫ c, F (Z c) ∂G y) ∧
      ∀ᵐ c ∂G y, Z c ∈ E ∧ (passStop Φ u).cut (Z c) = a ∧ gapR E x (Z c) u = y ∧
        ∀ s : ℝ, 0 ≤ s → gapR E x (Z c) (u + s) = gapR univ y c s := by
  obtain ⟨v,⟨hv,hfv,hm⟩,rfl⟩ := hq
  have : IsProbabilityMeasure (G v) := (hR v hv).1
  obtain ⟨d₀,hp₀⟩ := hp.exists
  obtain ⟨α,b,hα,hfab⟩ := (pre_of_capacity_pair hg he hu hp₀).chart hU hf
  let y := α * v
  have hy : 0 ≤ y := mul_nonneg hα.le hv
  let D := fun c : Curve => c.map (dilation α⁻¹)
  let J := fun d : Curve => N1_1J.joinC (a,d.map f)
  have hd : AEMeasurable D (G y) := N17_2Chart.aemeasurable_map isCompact_univ
    (continuous_dilation' (inv_pos.mpr hα).ne').continuousOn
    (Eventually.of_forall fun c => subset_univ _)
  have hmap : (G y).map D = G v := by
    change inChart (dilation α⁻¹) (G y) = G v
    rw [hdil y hy _ (inv_pos.mpr hα),show α⁻¹ * y = v from inv_mul_cancel_left₀ hα.ne' v]
  have hgood := ae_goodD_family hdil hR
  refine ⟨y,hy,J ∘ D,?_,?_⟩
  · intro F hF
    have hfm : AEMeasurable (fun d : Curve => d.map f) (G v) :=
      N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf.1.2
        ((hgood v hv).mono fun _ h => h.1.1.2.2)
    have hJ : AEMeasurable (fun d => F (J d)) ((G y).map D) := by
      rw [hmap]
      exact ((hF.comp N1_1J.measurable_joinC).comp
        (measurable_prodMk_left (x := a))).comp_aemeasurable hfm
    have hh := integral_map hd hJ.aestronglyMeasurable
    rw [hmap] at hh
    exact hh
  · have h' : ∀ᵐ c ∂G y, GoodD (D c) ∧ (a,(D c).map f) ∈ goodPairs (passStop Φ u) E := by
      apply ae_of_ae_map hd (p := fun d => GoodD d ∧ (a,d.map f) ∈ goodPairs (passStop Φ u) E)
      rw [hmap]
      exact (hgood v hv).and hp
    filter_upwards [hgood y hy,h'] with c hc h
    obtain ⟨hE,-,ha,-⟩ := goodPairs_spec (capacity_cutAt hg he hu) h.2
    obtain ⟨h₀,ht⟩ := gap_on_physical_tail hg he hu hx hα hfab hf hfv hm.1 h.1 h.2
    refine ⟨hE,ha,h₀,fun s hs => ?_⟩
    have hh := ht (s / α^2) (div_nonneg hs (sq_nonneg α))
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hα).ne'] at hh
    exact hh.trans (reciprocal_gap_dilation hc hα h.1 v s)

end IGBlueprint.Lib.N1_1.GapCutoff
