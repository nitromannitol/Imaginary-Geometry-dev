import IGBlueprint.Lib.N27_5TravelLight
import IGBlueprint.Lib.CurveMeasCore
import QuantumZipper.Proofs.Thm18.G4CMeasLusin

/-!
# Travelling light: from a fixed seed to sets of seeds of positive area
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A univalent map does not send a set of positive area to a null set. -/
theorem volume_image_pos {f : ℂ → ℂ} {U Z : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hZU : Z ⊆ U) (hZ : 0 < volume Z) :
    0 < volume (f '' Z) := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  set g := (QuantumZipper.CA.univalentOPH hU hf hfi).symm with hg
  have hgd : DifferentiableOn ℂ g (f '' U) :=
    QuantumZipper.CA.differentiableOn_univalentOPH_symm hU hf hfi
  have h1 : volume (g '' (f '' Z)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((hgd.restrictScalars ℝ).mono (image_mono hZU)) h0
  have h2 : g '' (f '' Z) = Z := by
    rw [image_image]
    refine (image_congr fun z hz => ?_).trans (image_id' _)
    exact QuantumZipper.CA.univalentOPH_symm_apply_apply hU hf hfi (hZU hz)
  rw [h2] at h1
  exact hZ.ne' h1

/-- A recorded curve stays recorded after a univalent change of coordinates. -/
theorem travelLight {k : ℝ} (hk : flowing k) {R : Test} (hr : Sites k R) : Travel k R := by
  classical
  intro A E W hA hE hW hEW' B f α hAB hf hfi hfm hl
  have hEW : E ≤ W := fun w hw => hEW'.2 (subset_closure hw)
  have hAsB : points A ⊆ points B := fun w hw => hAB.2 (subset_closure hw)
  set μ : Measure (Fld W) := gffLaw W (fun _ => 0) with hμ
  haveI : IsProbabilityMeasure μ :=
    N25_2.isProbabilityMeasure_gffLaw (disk_facts hW).2.1 locallyIntegrableOn_zero
  let H : Fld W → Fld A := fun h => coordField A f α (chi k) (restrictField E h)
  have hHm : Measurable H :=
    (N27_1.CorridorPlace.measurable_coordField (chi k) (hf.mono hAsB) (hfi.mono hAsB)
      (hfm.mono_left hAsB) (hl.1.mono hAsB)).comp (measurable_restrict_window hEW)
  -- the compact chart of the curves
  set K : Set Sph := pt '' closure (points A) with hKdef
  have hK : IsCompact K := (disk_compact_closure hA).image OnePoint.continuous_coe
  have hfK : ContinuousOn (atInfinity f) K :=
    continuousOn_atInfinity (hf.continuousOn.mono hAB.2)
  have hAK : onSphere A ⊆ K := image_mono subset_closure
  obtain ⟨c0, r0, hr0, hAeq⟩ := id hA
  have hc0 : (c0 : Sph) ∈ K :=
    ⟨c0, subset_closure (by rw [hAeq]; exact mem_ball_self hr0), rfl⟩
  let φ : C(K, Sph) := ⟨K.restrict (atInfinity f), hfK.restrict⟩
  let G : Curve × ℝ × ℝ → Curve := fun x =>
    Curve.ofRaw (N4_6RandomMap.rawImage φ (x.1.part x.2.1 x.2.2))
  have hGm : Measurable G :=
    CurveBorel.continuous_ofRaw.measurable.comp
      ((N4_6RandomMap.measurable_rawImage hK ⟨_, hc0⟩).comp
        (measurable_const.prodMk CurveMeas.measurable_part))
  let f' : ℂ → ℂ := (points A).piecewise f (fun _ => 0)
  have hf'm : Measurable f' :=
    ContinuousOn.measurable_piecewise (hf.continuousOn.mono hAsB) continuousOn_const
      A.isOpen.measurableSet
  have hOpen : IsOpen (onSphere A) := OnePoint.isOpenEmbedding_coe.isOpenMap _ A.isOpen
  have hinm : MeasurableSet {c : Curve | ∀ u, c.rep u ∈ onSphere A} := by
    have h1 := (ContinuousMap.isOpen_setOf_mapsTo (X := unitInterval) (Y := Sph) isCompact_univ
      hOpen).measurableSet.preimage CurveRepMeasurable.measurable_rep
    have e : {c : Curve | ∀ u, c.rep u ∈ onSphere A}
        = Curve.rep ⁻¹' {g : C(unitInterval, Sph) | MapsTo g univ (onSphere A)} := by
      ext c
      exact ⟨fun h u _ => h u, fun h u => h (mem_univ u)⟩
    rw [e]; exact h1
  -- the measurable set of failures
  let T : Set ((Fld W × ℂ) × (Curve × ℝ × ℝ)) := {x | x.1.2 ∈ points A ∧ x.2.1.Simple ∧
    (∀ u, x.2.1.rep u ∈ onSphere A) ∧
    (H x.1.1, x.1.2, x.2.1) ∈ {y : Fld A × ℂ × Curve | R A y.1 y.2.1 y.2.2} ∧
    (0 ≤ x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧ x.2.2.2 ≤ 1) ∧
    (restrictField E x.1.1, f' x.1.2, G x.2) ∉ {y : Fld E × ℂ × Curve | R E y.1 y.2.1 y.2.2}}
  have hTm : MeasurableSet T := by
    have hh : Measurable fun x : (Fld W × ℂ) × (Curve × ℝ × ℝ) => x.1.1 :=
      measurable_fst.comp measurable_fst
    have hz : Measurable fun x : (Fld W × ℂ) × (Curve × ℝ × ℝ) => x.1.2 :=
      measurable_snd.comp measurable_fst
    have hJ : Measurable fun x : (Fld W × ℂ) × (Curve × ℝ × ℝ) => x.2.1 :=
      measurable_fst.comp measurable_snd
    have hu : Measurable fun x : (Fld W × ℂ) × (Curve × ℝ × ℝ) => x.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hv : Measurable fun x : (Fld W × ℂ) × (Curve × ℝ × ℝ) => x.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    refine (A.isOpen.measurableSet.preimage hz).inter
      ((N4_5I.measurableSet_simple.preimage hJ).inter ((hinm.preimage hJ).inter
        (((hr.1 A hA).preimage ((hHm.comp hh).prodMk (hz.prodMk hJ))).inter
          (((measurableSet_le measurable_const hu).inter ((measurableSet_lt hu hv).inter
              (measurableSet_le hv measurable_const))).inter
            ((hr.1 E hE).preimage ?_).compl))))
    exact ((measurable_restrict_window hEW).comp hh).prodMk
      ((hf'm.comp hz).prodMk (hGm.comp measurable_snd))
  set S : Set (Fld W × ℂ) := Prod.fst '' T with hSdef
  have hSn : NullMeasurableSet S (μ.prod volume) := by
    obtain ⟨e, he⟩ := exists_measurableEmbedding_real (Fld W × ℂ)
    have h1 : AnalyticSet (e '' S) := by
      rw [hSdef, image_image]
      exact hTm.analyticSet_image (he.measurable.comp measurable_fst)
    have h2 : NullMeasurableSet (e '' S) ((μ.prod volume).map e) :=
      QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet_of_sFinite h1 _
    have hq : Measure.QuasiMeasurePreserving e (μ.prod volume) ((μ.prod volume).map e) :=
      ⟨he.measurable, Measure.AbsolutelyContinuous.rfl⟩
    have h3 := h2.preimage hq
    rwa [he.injective.preimage_image] at h3
  have hrep : ∀ c : Curve, (∀ u, c.rep u ∈ onSphere A) ↔ c.trace ⊆ onSphere A := by
    intro c
    constructor
    · rintro h _ ⟨s, hs, rfl⟩
      have e : c.run s = c.rep ⟨s, hs⟩ := by rw [Curve.run, dif_pos hs]
      rw [e]; exact h _
    · exact fun h u => h (N17_2Chart.rep_mem_trace c u)
  have hG : ∀ (J : Curve) (u v : ℝ), J.trace ⊆ onSphere A → 0 ≤ u → u < v → v ≤ 1 →
      G (J, u, v) = (J.part u v).map (atInfinity f) := by
    intro J u v hJA hu huv hv
    exact N4_6RandomMap.rawImage_eq hK hfK (fun _ => rfl)
      (((N30_1Subparts.trace_part_subset hu huv.le hv).trans hJA).trans hAK)
  -- every slice is null
  have hslice : ∀ z, μ ((fun h => (h, z)) ⁻¹' S) = 0 := by
    intro z
    by_cases hz : z ∈ points A
    · have hfix := travel_fixed hk hr hA hE hW hEW' hAB hf hfi hfm hl hz
      refine measure_mono_null ?_ (ae_iff.1 hfix)
      rintro h ⟨⟨⟨h', z'⟩, J, u, v⟩, hx, he⟩ hP
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨-, hJs, hJr, hR, ⟨hu, huv, hv⟩, hnR⟩ := hx
      have hJA := (hrep J).1 hJr
      refine hnR ?_
      have e1 : f' z' = f z' := piecewise_eq_of_mem _ _ _ hz
      show R E (restrictField E h') (f' z') (G (J, u, v))
      rw [e1, hG J u v hJA hu huv hv]
      exact hP J hJs (simple_nontrivial hJs) hJA hR u v hu huv hv
    · have e : (fun h => (h, z)) ⁻¹' S = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro h ⟨⟨⟨h', z'⟩, y⟩, hx, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact hz hx.1
      rw [e, measure_empty]
  have h0 : (μ.prod volume) S = 0 := by
    obtain ⟨t, hts, htm, hte⟩ := hSn.exists_measurable_subset_ae_eq
    rw [← measure_congr hte, Measure.prod_apply_symm htm]
    have e : (fun z => μ ((fun h => (h, z)) ⁻¹' t)) = fun _ => 0 :=
      funext fun z => measure_mono_null (preimage_mono hts) (hslice z)
    rw [e, lintegral_zero]
  have hae : ∀ᵐ h ∂μ, volume (Prod.mk h ⁻¹' S) = 0 := Measure.measure_ae_null_of_prod_null h0
  filter_upwards [hae] with h hh J hJs _ hJA hit u v hu huv hv
  set Z : Set ℂ := {z ∈ points A | R A (H h) z J} \ (Prod.mk h ⁻¹' S) with hZdef
  have hZ : 0 < volume Z := by
    rw [hZdef, measure_sdiff_null hh]; exact hit
  have hZA : Z ⊆ points A := fun z hz => hz.1.1
  refine lt_of_lt_of_le (volume_image_pos B.isOpen hf hfi (hZA.trans hAsB) hZ) (measure_mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  have hzA := hZA hz
  refine ⟨hfm (hAsB hzA), by_contra fun hc => hz.2 ?_⟩
  refine ⟨((h, z), (J, u, v)), ⟨hzA, hJs, (hrep J).2 hJA, hz.1.2, ⟨hu, huv, hv⟩, fun h1 => hc ?_⟩,
    rfl⟩
  have e1 : f' z = f z := piecewise_eq_of_mem _ _ _ hzA
  have h2 : R E (restrictField E h) (f' z) (G (J, u, v)) := h1
  rwa [e1, hG J u v hJA hu huv hv] at h2

end IGBlueprint.Lib.N27_5
