import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N29_2ExteriorRead
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.PathMeasurable

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology
attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

abbrev CutRecord := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

/-- The complex reciprocal chart on the open disk is jointly Borel in
the rationally observed hull and the argument, with equality on every
generated hull. -/
theorem exists_trace_chart (s : ℝ) :
    ∃ G : (ℝ → ℂ) × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → ∀ η : ℝ → ℂ, EqOn η e.η (Iic s) →
        ∀ z ∈ D, G (η,z) = e.inv s (pt z) := by
  let grid (η : ℝ → ℂ) (n : ℕ) := N21_3.finNC fun i : Fin (n+1) => η (N21_3.tq s i)
  let hull (η : ℝ → ℂ) : NonemptyCompacts ℂ := limUnder atTop (grid η)
  have hgrid (n : ℕ) : Measurable fun η : ℝ → ℂ => grid η n :=
    (N21_3.continuous_finNC _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (N21_3.tq s i))
  have hHullMeas : Measurable hull :=
    (StronglyMeasurable.limUnder fun n => (hgrid n).stronglyMeasurable).measurable
  have hHull {e : PlaneRay} (he : e.generated) {η : ℝ → ℂ}
      (hη : EqOn η e.η (Iic s)) : (hull η : Set ℂ) = e.trace s := by
    have hgood : N21_3.GoodRay e := ⟨N24_5.continuous_η_of_generated he, (he s).1⟩
    have hclosed := N21_3.isClosed_trace e s hgood.2 hgood.1.continuousOn
    have hg : grid η = N21_3.gridNC e s := by
      funext n
      apply congrArg N21_3.finNC
      funext i
      exact hη (N21_3.tq_le s i)
    rw [show hull η = N21_3.hullNC e s from
      (show Tendsto (grid η) atTop (𝓝 (N21_3.hullNC e s)) by
        rw [hg]; exact N21_3.tendsto_gridNC hgood s).limUnder_eq,
      N21_3.coe_hullNC hgood s,hclosed.closure_eq]
  obtain ⟨ψ,hψ,hψe⟩ := N21_3.exists_measurable_eqOn
    (S := N21_3.chartSet s ×ˢ ball (0 : ℂ) 1) (φ := N21_3.chartFn2 s)
    fun q hq L hL hLt => N21_3.tendsto_chartFn2 s hq L hL hLt
  let G : (ℝ → ℂ) × ℂ → Sph := fun H => invert (pt (ψ (hull H.1,H.2)))
  have hG : Measurable G := continuous_invert.measurable.comp (OnePoint.continuous_coe.measurable.comp
    (hψ.comp ((hHullMeas.comp measurable_fst).prodMk measurable_snd)))
  refine ⟨G,hG,fun e hg η hη z hz => ?_⟩
  have hrecip := (N24_5Ray.atTip_of_generated hg s).1
  have hmem : (hull η,z) ∈ N21_3.chartSet s ×ˢ ball (0 : ℂ) 1 :=
    ⟨⟨by rw [hHull hg hη]; exact mem_insert _ _,by rw [hHull hg hη]; exact hrecip⟩,hz⟩
  change invert (pt (ψ (hull η,z))) = _
  rw [hψe _ hmem,N21_3.chartFn2,hHull hg hη]
  change invert (pt (value (invert (e.inv s (pt z))))) = _
  have hn : invert (e.inv s (pt z)) ≠ pole := by
    intro h
    have hzdom := hrecip.1.1.2.2.1.mapsTo (show pt z ∈ disc from ⟨z,hz,rfl⟩)
    have h0 : e.inv s (pt z) = pt 0 := by
      rw [← invert_invert (e.inv s (pt z)),h,invert_pole]
    rw [h0] at hzdom
    exact (connectedComponentIn_subset _ _ hzdom) (mem_image_of_mem pt (mem_insert _ _))
  rw [SectorSeparation.pt_value_of_ne hn,invert_invert]

/-- Radial limits extend a joint Borel readout from the open disk to
the closed disk wherever an actual continuous sphere-valued extension
is available. -/
theorem exists_closed_disk_read {X : Type} [MeasurableSpace X]
    {G : X × ℂ → Sph} (hG : Measurable G) :
    ∃ F : X × ℂ → Sph, Measurable F ∧
      ∀ (x : X) (f : SphereMap), ContinuousOn f (closure disc) →
        (∀ z ∈ D, G (x,z) = f (pt z)) →
        ∀ z ∈ closure D, F (x,z) = f (pt z) := by
  let Gseq (n : ℕ) (H : X × ℂ) := G (H.1,(N20_1T.rho n : ℂ)*H.2)
  have hGseq (n : ℕ) : Measurable (Gseq n) :=
    hG.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  let F (H : X × ℂ) := limUnder atTop (fun n => Gseq n H)
  have hm : Measurable F := (StronglyMeasurable.limUnder fun n => (hGseq n).stronglyMeasurable).measurable
  refine ⟨F,hm,fun x f hf hread z hz => ?_⟩
  have hzn : ‖z‖ ≤ 1 := by rwa [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hz
  have hseq (n : ℕ) : (N20_1T.rho n : ℂ)*z ∈ D := by
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (N20_1T.rho_nonneg n)]
    exact (mul_le_of_le_one_right (N20_1T.rho_nonneg n) hzn).trans_lt (N20_1T.rho_lt_one n)
  have hlim : Tendsto (fun n : ℕ => (N20_1T.rho n : ℂ)*z) atTop (𝓝[closure D] z) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,Eventually.of_forall fun n => subset_closure (hseq n)⟩
    have h := ((Complex.continuous_ofReal.tendsto 1).comp N20_1T.tendsto_rho).mul_const z
    simpa using h
  have hcont : ContinuousOn (f ∘ pt) (closure D) :=
    hf.comp OnePoint.continuous_coe.continuousOn
      (fun a ha => image_closure_subset_closure_image OnePoint.continuous_coe ⟨a,ha,rfl⟩)
  have hj := (hcont z hz).tendsto.comp hlim
  have hF : Tendsto (fun n : ℕ => G (x,(N20_1T.rho n : ℂ)*z)) atTop (𝓝 (f (pt z))) :=
    hj.congr fun n => (hread _ (hseq n)).symm
  exact hF.limUnder_eq

/-- The actual reciprocal chart is Borel on the closed disk. -/
theorem exists_closed_trace_chart (s : ℝ) :
    ∃ F : (ℝ → ℂ) × ℂ → Sph, Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ η : ℝ → ℂ, EqOn η e.η (Iic s) →
        ∀ z ∈ closure D, F (η,z) = e.inv s (pt z) := by
  obtain ⟨G,hG,hGread⟩ := exists_trace_chart s
  obtain ⟨F,hF,hread⟩ := exists_closed_disk_read hG
  exact ⟨F,hF,fun e hg η hη =>
    hread η (e.inv s) (N24_5Ray.atTip_of_generated hg s).1.1.2 (hGread e hg η hη)⟩

/-- The reciprocal inverse chart on the closed disk has a joint Borel
readout from the literal restart record. -/
theorem exists_record_chart (s : ℝ) :
    ∃ F : CutRecord × ℂ → Sph, Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ ρ z, z ∈ closure D →
        F (e.record ρ s,z) = e.inv s (pt z) := by
  obtain ⟨G,hG,hGread⟩ := exists_closed_trace_chart s
  let R : CutRecord → (ℝ → ℂ) := fun H t => (H.2.1 t).2.2
  have hp : Measurable fun H : CutRecord => H.2.1 := measurable_fst.comp measurable_snd
  have hR : Measurable R := Measurable.of_eval fun t => by
    have he : Measurable fun H : CutRecord => H.2.1 t := (measurable_pi_apply t).comp hp
    exact measurable_snd.comp (measurable_snd.comp he)
  refine ⟨fun H => G (R H.1,H.2), hG.comp ((hR.comp measurable_fst).prodMk measurable_snd),
    fun e hg ρ z hz => ?_⟩
  apply hGread e hg (R (e.record ρ s)) _ z hz
  intro t ht
  change e.η (min t s) = e.η t
  rw [min_eq_left ht]

end IGBlueprint.Lib.N23_1
