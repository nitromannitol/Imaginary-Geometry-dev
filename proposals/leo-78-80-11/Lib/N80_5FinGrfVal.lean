import IGBlueprint.Lib.N80_5FinGrfHul
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N27_3K1Fib

/-!
# Node 80.5: the exterior value of the grounded mean, plateau and field

* `groundVal_indep`: `groundVal` does not depend on the plateau.
* `exists_ground_field`: it is a distribution on the exterior part of the region.
* `extend_mean`: a distribution on `D` which is the Gaussian mean of a law of fields on the larger `U` extends to `U`.
-/

set_option autoImplicit false

noncomputable section

/-! ### From `N22_1GroundCutoff` -/

section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint

/-- The frozen grounded formula is independent of the smooth plateau.
The change in the Laplacian source cancels the compact smooth change
of the prescribed mean. -/
theorem grounded_cutoff_identity {e : Hull} {U : Window} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) {m ψ χ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    (hψ : plateau (e.trace s) U ψ 1) (hχ : plateau (e.trace s) U χ 1)
    (φ : Test U) (hφ : tsupport φ⊆points U\e.trace s) :
    against (m+ψ*(e.mean p s-m)) φ+greenCov (points U\e.trace s) (e.sourceTerm p s m ψ) φ=
      against (m+χ*(e.mean p s-m)) φ+greenCov (points U\e.trace s) (e.sourceTerm p s m χ) φ := by
  let A : Window := ⟨points U\e.trace s,U.isOpen.sdiff hK⟩
  have hAU : A≤U := sdiff_subset
  let f : zsSub A := ⟨fun z=>(ψ z-χ z)*(e.mean p s z-m z),plateau_difference_test p s hm hb hK hKU hψ hχ⟩
  obtain ⟨S,hS,hSsup⟩ := sourceTerm_test p s hm hb hK hKU hψ
  obtain ⟨T,hT,hTsup⟩ := sourceTerm_test p s hm hb hK hKU hχ
  have hDiff : ((S-T : Test U):ℂ→ℝ)=negLap (-f.1) := by
    funext z
    change S z-T z=negLap (-f.1) z
    rw [show S z=e.sourceTerm p s m ψ z from congrFun hS z,show T z=e.sourceTerm p s m χ z from congrFun hT z]
    by_cases hz : z∈points A
    · have hψa : ContDiffAt ℝ 2 (ψ*(e.mean p s-m)) z := (hψ.1.contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hb.1 z hz.2)).contDiffAt.sub
          (_root_.HarmonicAt.analyticAt (hm z hz.1)).contDiffAt)).of_le (by simp)
      have hχa : ContDiffAt ℝ 2 (χ*(e.mean p s-m)) z := (hχ.1.contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hb.1 z hz.2)).contDiffAt.sub
          (_root_.HarmonicAt.analyticAt (hm z hz.1)).contDiffAt)).of_le (by simp)
      have he : -f.1=χ*(e.mean p s-m)-ψ*(e.mean p s-m) := by funext w;change -((ψ w-χ w)*(e.mean p s w-m w))=_;simp only [Pi.sub_apply,Pi.mul_apply];ring
      have hout : z∈e.outside s := hz.2
      simp only [Hull.sourceTerm,indicator_of_mem hout]
      rw [he]
      change -negLap (ψ*(e.mean p s-m)) z - -negLap (χ*(e.mean p s-m)) z = negLap (fun x=>(χ*(e.mean p s-m)) x-(ψ*(e.mean p s-m)) x) z
      rw [negLap_eq_at (hχa.sub hψa),negLap_eq_at hψa,negLap_eq_at hχa]
      change _ = -(2*π)⁻¹*Laplacian.laplacian (χ*(e.mean p s-m)-ψ*(e.mean p s-m)) z
      rw [hχa.laplacian_sub hψa]
      ring
    · have hzero : z∉tsupport (-f.1) := fun h=>hz (f.2.2.2 ((tsupport_neg f.1) ▸ h))
      have hf0 : (-f.1)=ᶠ[𝓝 z] fun _=>0 := by
        filter_upwards [(isClosed_tsupport (-f.1)).isOpen_compl.mem_nhds hzero] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have hh : InnerProductSpace.HarmonicAt (-f.1) z := (InnerProductSpace.harmonicAt_congr_nhds hf0).2 (InnerProductSpace.harmonicAt_const 0)
      rw [←congrFun hS z,←congrFun hT z,image_eq_zero_of_notMem_tsupport (fun h=>hz (hSsup h)),
        image_eq_zero_of_notMem_tsupport (fun h=>hz (hTsup h)),sub_zero,negLap_eq_at hh.1,hh.2.eq_of_nhds]
      simp
  have hGreen : greenCov (points A) (S:ℂ→ℝ) φ-greenCov (points A) (T:ℂ→ℝ) φ=-(∫ z,f.1 z*φ z) := by
    rw [←ambientCov_sub hU hAU S T φ]
    change greenCov (points A) ((S-T : Test U):ℂ→ℝ) φ=_
    rw [hDiff,show -f.1=(-f:zsSub A).1 from rfl,ambient_green_laplacian hU hAU (-f) φ]
    simp only [Submodule.coe_neg,Pi.neg_apply,neg_mul,integral_neg]
  rw [←hS,←hT] at *
  have hInt (b : ℂ→ℝ) (hb' : smooth b) : Integrable (fun z=>(m z+b z*(e.mean p s z-m z))*φ z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply continuous_iff_continuousAt.2
      intro z
      by_cases hz : z∈points A
      · exact ((hm z hz.1).1.continuousAt.add (hb'.continuous.continuousAt.mul ((hb.1 z hz.2).1.continuousAt.sub (hm z hz.1).1.continuousAt))).mul φ.continuous.continuousAt
      · have hn : ∀ᶠ w in 𝓝 z,w∉tsupport φ := (isClosed_tsupport (φ:ℂ→ℝ)).isOpen_compl.mem_nhds (fun h=>hz (hφ h))
        exact (continuousAt_const (y:=(0:ℝ))).congr (hn.mono fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw])
    · exact φ.hasCompactSupport.mul_left
  have hMean : against (m+ψ*(e.mean p s-m)) φ-against (m+χ*(e.mean p s-m)) φ=∫ z,f.1 z*φ z := by
    unfold against
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    rw [←integral_sub (hInt ψ hψ.1) (hInt χ hχ.1)]
    congr 1
    funext z
    change _=(ψ z-χ z)*(e.mean p s z-m z)*φ z
    ring
  change _+greenCov (points A) (S:ℂ→ℝ) φ=_+greenCov (points A) (T:ℂ→ℝ) φ
  linarith

end IGBlueprint.Lib.N22_1.HullForm

end


namespace IGBlueprint.Lib.N80_5FinGrf

open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5 N21_3 N22_1 N22_1.HullForm N25_2 N30_2EnergyDistribution
open LQGMetric InteractingSLE.GFF
open scoped Real ENNReal

/-- The part of the region in the exterior. -/
def extPart (e : PlaneRay) (s : ℝ) (he : e.geometricTo s) (U : Window) : Window :=
  ⟨points U ∩ e.exterior s, U.isOpen.inter (exterior_open he)⟩

theorem plateau_sub {K : Set ℂ} {U : Window} {ψ : ℂ → ℝ} (h : plateau K U ψ 1) : K ⊆ points U := by
  obtain ⟨-, -, hU, N, -, hKN, h1⟩ := h
  intro z hz
  by_contra hu
  exact one_ne_zero ((h1 (hKN hz)).symm.trans (image_eq_zero_of_notMem_tsupport fun h' => hu (hU h')))

theorem groundVal_hull {e : PlaneRay} {s : ℝ} {p : Seed} {U : Window} {m ψ φ : ℂ → ℝ} :
    groundVal e p U m s ψ φ = against (m + ψ * ((hullOf e p s).mean p s - m)) φ +
      greenCov (points U \ (hullOf e p s).trace s) ((hullOf e p s).sourceTerm p s m ψ) φ := by
  have hs : points U \ (hullOf e p s).trace s = points U ∩ e.exterior s := Set.sdiff_compl
  rw [hs]
  unfold groundVal srcE Hull.sourceTerm
  rw [hullOf_outside]
  rfl

/-- The value does not depend on the plateau. -/
theorem groundVal_indep {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) (p : Seed) {U : Window} (hU : ZBAdmissible U)
    {m ψ χ : ℂ → ℝ} (hm : Harmonic (points U) m) (hψ : plateau (e.exterior s)ᶜ U ψ 1) (hχ : plateau (e.exterior s)ᶜ U χ 1)
    (φ : Test U) (hφ : tsupport φ ⊆ points U ∩ e.exterior s) :
    groundVal e p U m s ψ φ = groundVal e p U m s χ φ := by
  rw [groundVal_hull, groundVal_hull]
  have hs : points U \ (hullOf e p s).trace s = points U ∩ e.exterior s := Set.sdiff_compl
  exact HullForm.grounded_cutoff_identity p s hU hm (hullOf_banks he p) (exterior_open he).isClosed_compl
    (plateau_sub hψ) hψ hχ φ (hs ▸ hφ)

/-- The value as a distribution on the exterior part. -/
theorem exists_ground_field {e : PlaneRay} {s : ℝ} (he : e.geometricTo s) (p : Seed) {U : Window} (hU : ZBAdmissible U)
    (hUne : (points U).Nonempty) {m ψ : ℂ → ℝ} (hm : Harmonic (points U) m) (hψ : plateau (e.exterior s)ᶜ U ψ 1) :
    ∃ G : Fld (extPart e s he U), ∀ φ : Test (extPart e s he U), G φ = groundVal e p U m s ψ φ := by
  have hDU : extPart e s he U ≤ U := fun z hz => hz.1
  obtain ⟨S, hS, -⟩ := HullForm.sourceTerm_test p s hm (hullOf_banks he p) (exterior_open he).isClosed_compl
    (plateau_sub hψ) hψ
  have hS' : (S : ℂ → ℝ) = srcE e p s m ψ := by
    rw [hS]; unfold srcE Hull.sourceTerm; rw [hullOf_outside]; rfl
  have hc : ContinuousOn (m + ψ * (e.extMean p s - m)) (points (extPart e s he U)) := fun z hz => by
    have h1 := (hm z hz.1).1.continuousAt
    have h2 := (N24_3.actual_exterior_mean_harmonic (recip_of he) p z hz.2).1.continuousAt
    exact (h1.add (hψ.1.continuous.continuousAt.mul (h2.sub h1))).continuousWithinAt
  have hl : LocallyIntegrableOn (m + ψ * (e.extMean p s - m)) (points (extPart e s he U)) :=
    hc.locallyIntegrableOn (extPart e s he U).isOpen.measurableSet
  refine ⟨regular _ (m + ψ * (e.extMean p s - m)) + restrictDist _ (ambientCovDist hUne hU hDU S), fun φ => ?_⟩
  show regular _ _ φ + restrictDist _ (ambientCovDist hUne hU hDU S) φ = _
  rw [N25_2.regular_apply hl, restrictDist_apply, ambientCovDist_apply hUne hU hDU, coe_testIncl hDU, hS']
  rfl

/-- **The mean extends.** -/
theorem extend_mean {U D : Window} (hU : ZBAdmissible U) (hDU : D ≤ U) (κ : Measure (Fld U)) [IsProbabilityMeasure κ]
    (G : Fld D) (h : ∀ φ : Test D, (∫ T, cis (T (testIncl D U φ)) ∂κ) = charGaussian (G φ) (greenCov (points D) φ φ)) :
    ∃ N : Fld U, ∀ φ : Test D, N (testIncl D U φ) = G φ := by
  obtain ⟨ξ, hξ, -, hξC⟩ := exists_ambient_zb_law hU hDU
  have hr : Measurable (fun T : Fld U => (restrictDist D T : Fld D)) := measurable_restrictDist D
  have hr2 : Measurable (fun T : Fld U => (restrictDist D T : Fld D) + G) := (N25_2.measurable_add_fld G).comp hr
  have hcm : ∀ φ : Test D, Measurable fun T : Fld D => cis (T φ) := fun φ =>
    N22_1Fin.continuous_cis.measurable.comp (measurable_distOn_apply φ)
  have hlaw : κ.map (fun T : Fld U => (restrictDist D T : Fld D)) = ξ.map (fun T : Fld U => (restrictDist D T : Fld D) + G) := by
    have : IsProbabilityMeasure (κ.map (fun T : Fld U => (restrictDist D T : Fld D))) :=
      (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ξ.map (fun T : Fld U => (restrictDist D T : Fld D) + G)) :=
      (Measure.isProbabilityMeasure_map_iff hr2.aemeasurable).2 inferInstance
    refine fld_measure_eq_of_comb_char fun c => ?_
    rw [integral_map hr.aemeasurable (hcm _).aestronglyMeasurable, integral_map hr2.aemeasurable (hcm _).aestronglyMeasurable]
    simp only [restrictDist_apply, _root_.add_apply]
    rw [h]
    have e1 : ∀ T : Fld U, cis (T (testIncl D U (comb D c)) + G (comb D c)) =
        cis (T (testIncl D U (comb D c))) * cis (G (comb D c)) := fun T => by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e1]
    rw [integral_mul_const, hξC, coe_testIncl hDU, N27_3K1.charG_eq (G _), N27_3K1.charG_eq 0]
  -- a common point of the two images
  have hS : StandardBorelSpace (Fld U) := standardBorelSpace_distOn U
  have hSD : StandardBorelSpace (Fld D) := standardBorelSpace_distOn D
  have hne : Nonempty (Fld U) := ⟨0⟩
  have hfib : ∀ (P : Measure (Fld U)) [IsProbabilityMeasure P] (f : Fld U → Fld D), Measurable f →
      ∀ᵐ v ∂P.map f, ∃ T, f T = v := by
    intro P _ f hf
    have h1 := compProd_map_condDistrib (X := f) (Y := (id : Fld U → Fld U)) (μ := P) hf.aemeasurable measurable_id.aemeasurable
    have h2 : ∀ᵐ q ∂P.map (fun T => (f T, id T)), f q.2 = q.1 :=
      (ae_map_iff (hf.prodMk measurable_id).aemeasurable (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2
        (ae_of_all _ fun _ => rfl)
    rw [← h1] at h2
    filter_upwards [Measure.ae_ae_of_ae_compProd h2] with v hv
    exact hv.exists
  have h1 := hfib κ _ hr
  have h2 := hfib ξ _ hr2
  rw [← hlaw] at h2
  have : IsProbabilityMeasure (κ.map (fun T : Fld U => (restrictDist D T : Fld D))) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  obtain ⟨v, ⟨T, hT⟩, X, hX⟩ := (h1.and h2).exists
  refine ⟨T - X, fun φ => ?_⟩
  have h3 : (restrictDist D T : Fld D) φ = ((restrictDist D X : Fld D) + G) φ := by rw [hT, hX]
  rw [_root_.add_apply, restrictDist_apply, restrictDist_apply] at h3
  show T _ - X _ = G φ
  rw [h3]; ring

/-- Countably many windows are enough between a compact set and an open set. -/
theorem exists_windows : ∃ W : ℕ → Window, ∀ (C O : Set ℂ), IsCompact C → IsOpen O → C ⊆ O →
    ∃ n, C ⊆ points (W n) ∧ points (W n) ⊆ O := by
  have hB := isBasis_countableBasis ℂ
  have hcB := countable_countableBasis ℂ
  have : Countable (countableBasis ℂ) := hcB.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset (countableBasis ℂ))
  refine ⟨fun n => ⟨⋃ b ∈ f n, (b : Set ℂ), isOpen_biUnion fun b _ => hB.isOpen b.2⟩, fun C O hC hO hCO => ?_⟩
  have : Nonempty (countableBasis ℂ) := by
    obtain ⟨b, hb, -⟩ := hB.exists_subset_of_mem_open (mem_univ (0 : ℂ)) isOpen_univ
    exact ⟨⟨b, hb⟩⟩
  have h1 : ∀ z ∈ C, ∃ b : countableBasis ℂ, z ∈ (b : Set ℂ) ∧ (b : Set ℂ) ⊆ O := fun z hz => by
    obtain ⟨b, hb, hzb, hbO⟩ := hB.exists_subset_of_mem_open (hCO hz) hO
    exact ⟨⟨b, hb⟩, hzb, hbO⟩
  choose! b hzb hbO using h1
  obtain ⟨t, ht, htC⟩ := hC.elim_nhds_subcover (fun z => (b z : Set ℂ)) fun z hz =>
    (hB.isOpen (b z).2).mem_nhds (hzb z hz)
  obtain ⟨n, hn⟩ := hf (t.image b)
  refine ⟨n, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (htC hz)
    refine mem_iUnion₂.2 ⟨b w, ?_, hzw⟩
    rw [hn]; exact Finset.mem_image_of_mem b hw
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    rw [hn, Finset.mem_image] at hc
    obtain ⟨w, hw, rfl⟩ := hc
    exact hbO w (ht w hw) hzc

end IGBlueprint.Lib.N80_5FinGrf

end
