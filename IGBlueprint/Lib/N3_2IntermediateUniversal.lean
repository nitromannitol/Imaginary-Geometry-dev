import IGBlueprint.Lib.N3_2IntermediatePathBorel
import IGBlueprint.Lib.N3_2ZhanGapLaunch
import InteractingSLE.Spec.Sec2.Assembly2Strong

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint.Lib.N21_1Pair InteractingSLE

/-- Exact global intermediate-path relation is Borel on the
continuous Brownian and two-gap records. -/
theorem measurableSet_gapGlobalRelation {k ρ d : ℝ} (hd : 0<d) :
    MeasurableSet {z : GapRecord | GapGlobalRelation k ρ d z} := by
  have hB (t : ℝ≥0) : Measurable (fun z : GapRecord=>z.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have hX (t : ℝ≥0) : Measurable (fun z : GapRecord=>z.2.1 t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_fst.comp measurable_snd)
  have hD (t : ℝ≥0) : Measurable (fun z : GapRecord=>z.2.2 t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_snd.comp measurable_snd)
  obtain ⟨hFX,hFD⟩ := measurable_gap_drifts k ρ
  have hPosX := measurableSet_positive_gap_paths.preimage (measurable_fst.comp measurable_snd :
    Measurable (fun z : GapRecord=>z.2.1))
  have hPosD := measurableSet_positive_gap_paths.preimage (measurable_snd.comp measurable_snd :
    Measurable (fun z : GapRecord=>z.2.2))
  have hI (n : ℕ) : MeasurableSet {z : GapRecord | IntervalIntegrable (gapXDrift k ρ z) volume 0 n ∧
      IntervalIntegrable (gapDDrift z) volume 0 n} :=
    (measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hFX (measurable_const (a:=(n:ℝ≥0))))).inter
    (measurableSet_setOfPred.2 (measurable_intervalIntegrable_at hFD (measurable_const (a:=(n:ℝ≥0)))))
  have hEqX (q : ℚ) : MeasurableSet {z : GapRecord |
      z.2.1 (max 0 (q:ℝ)).toNNReal=z.2.1 0-Real.sqrt k*z.1 (max 0 (q:ℝ)).toNNReal+
        ∫ t in (0:ℝ)..max 0 (q:ℝ),gapXDrift k ρ z t} := by
    have hh := measurableSet_eq_fun (hX (max 0 (q:ℝ)).toNNReal)
      (((hX 0).sub (measurable_const.mul (hB (max 0 (q:ℝ)).toNNReal))).add
        (measurable_intervalIntegral_at hFX (measurable_const (a:=(max 0 (q:ℝ)).toNNReal))))
    simpa [Real.coe_toNNReal _ (le_max_left _ _)] using hh
  have hEqD (q : ℚ) : MeasurableSet {z : GapRecord |
      z.2.2 (max 0 (q:ℝ)).toNNReal=z.2.2 0+
        ∫ t in (0:ℝ)..max 0 (q:ℝ),gapDDrift z t} := by
    have hh := measurableSet_eq_fun (hD (max 0 (q:ℝ)).toNNReal)
      ((hD 0).add (measurable_intervalIntegral_at hFD (measurable_const (a:=(max 0 (q:ℝ)).toNNReal))))
    simpa [Real.coe_toNNReal _ (le_max_left _ _)] using hh
  simp_rw [gapGlobalRelation_countable hd]
  rw [setOf_and,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and,setOf_and]
  exact (measurableSet_eq_fun (hB 0) measurable_const).inter
    ((measurableSet_eq_fun (hX 0) measurable_const).inter
      ((measurableSet_eq_fun (hD 0) measurable_const).inter
        (hPosX.inter (hPosD.inter ((by rw [setOf_forall];exact MeasurableSet.iInter hI).inter
          ((by rw [setOf_forall];exact MeasurableSet.iInter hEqX).inter
            (by rw [setOf_forall];exact MeasurableSet.iInter hEqD)))))))

/-- Unique Brownian-driven solution record, recovered by the
measurable inverse of its actual Brownian projection. -/
def gapProj (k ρ d : ℝ) : {z : GapRecord // GapGlobalRelation k ρ d z}→GapPath := fun z=>z.1.1

theorem measurableEmbedding_gapProj {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    MeasurableEmbedding (gapProj k ρ d) := by
  have := (measurableSet_gapGlobalRelation (k:=k) (ρ:=ρ) hd).standardBorel
  apply (measurable_fst.comp measurable_subtype_coe).measurableEmbedding
  intro a b hab
  apply Subtype.ext
  apply Prod.ext hab
  apply Prod.ext
  · ext t
    have ha := a.2.2.2.2 t
    have hb := b.2.2.2.2 t
    change a.1.1=b.1.1 at hab
    rw [←hab] at hb
    have he := ha.seed_unique hk hk4 hρ t.coe_nonneg hb
      (by simp [a.2.2.1,b.2.2.1]) (by simp [a.2.2.2.1,b.2.2.2.1])
    simpa using he.1 t ⟨t.coe_nonneg,le_rfl⟩
  · ext t
    have ha := a.2.2.2.2 t
    have hb := b.2.2.2.2 t
    change a.1.1=b.1.1 at hab
    rw [←hab] at hb
    have he := ha.seed_unique hk hk4 hρ t.coe_nonneg hb
      (by simp [a.2.2.1,b.2.2.1]) (by simp [a.2.2.2.1,b.2.2.2.1])
    simpa using he.2 t ⟨t.coe_nonneg,le_rfl⟩

def gapSolve (k ρ d : ℝ) : GapPath→GapRecord :=
  Function.extend (gapProj k ρ d) Subtype.val (fun _=>0)

theorem measurable_gapSolve {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    Measurable (gapSolve k ρ d) :=
  (measurableEmbedding_gapProj hk hk4 hρ hd).measurable_extend measurable_subtype_coe measurable_const

theorem gapSolve_of_relation {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    {z : GapRecord} (hz : GapGlobalRelation k ρ d z) :
    gapSolve k ρ d z.1=z :=
  (measurableEmbedding_gapProj hk hk4 hρ hd).injective.extend_apply _ _ ⟨z,hz⟩

/-- Every continuous Brownian motion admits the same actual global
zero-seed solution read, independent of its probability space.
Existence is transferred from the checked weak entrance law, and
uniqueness identifies the read on every admissible prefix. -/
theorem ae_gapSolve_of_brownian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    let b := BesselHit.toC B hBc
    ∀ᵐ ω∂P, (gapSolve k ρ d (b ω)).1=b ω ∧ GapGlobalRelation k ρ d (gapSolve k ρ d (b ω)) := by
  intro b
  obtain ⟨Ω',m',Q,hQ,F,B',X',D',hB',hBc',hB0',hXm',hDm',hLoc'⟩ :=
    exists_intermediate_global_zero_gaps hk hk4 hρ hd
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  let b' := BesselHit.toC B' hBc'
  have hb := BesselHit.measurable_toC hBc (fun t=>(hB.stronglyAdapted t).measurable.mono (𝓕.le' t) le_rfl)
  have hb' := BesselHit.measurable_toC hBc' (fun t=>(hB'.stronglyAdapted t).measurable.mono (F.le' t) le_rfl)
  have hLaw : P.map b=Q.map b' := by
    apply BesselHit.measure_C_ext
    rw [Measure.map_map BesselHit.measurable_coeC hb,Measure.map_map BesselHit.measurable_coeC hb']
    rw [map_eq_iff_forall_finset_map_restrict_eq
      ((BesselHit.measurable_coeC.comp hb).aemeasurable) ((BesselHit.measurable_coeC.comp hb').aemeasurable)]
    intro I
    rw [((isFilteredPreBrownian_of_isFilteredBrownianReal hB).1.hasLaw I).map_eq,
      ((isFilteredPreBrownian_of_isFilteredBrownianReal hB').1.hasLaw I).map_eq]
  let good := Set.range (gapProj k ρ d)
  have hg : MeasurableSet good := (measurableEmbedding_gapProj hk hk4 hρ hd).measurableSet_range
  have hgood' : ∀ᵐ ω∂Q,b' ω∈good := by
    filter_upwards [hLoc'] with ω ⟨hx,hd',hpath⟩
    have hX : Continuous (X' · ω) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact ((hpath (t+1)).contX.comp_continuousWithinAt NNReal.continuous_coe.continuousWithinAt
        (fun r hr=>⟨r.coe_nonneg,NNReal.coe_le_coe.2 hr.le⟩) ⟨t.coe_nonneg,by exact_mod_cast le_add_of_nonneg_right zero_le_one⟩).continuousAt
          (Iio_mem_nhds (lt_add_one t))
    have hD : Continuous (D' · ω) := by
      apply continuous_iff_continuousAt.2
      intro t
      exact ((hpath (t+1)).contD.comp_continuousWithinAt NNReal.continuous_coe.continuousWithinAt
        (fun r hr=>⟨r.coe_nonneg,NNReal.coe_le_coe.2 hr.le⟩) ⟨t.coe_nonneg,by exact_mod_cast le_add_of_nonneg_right zero_le_one⟩).continuousAt
          (Iio_mem_nhds (lt_add_one t))
    exact ⟨⟨(b' ω,⟨_,hX⟩,⟨_,hD⟩),hB0' ω,hx,hd',hpath⟩,rfl⟩
  have hgood : ∀ᵐ ω∂P,b ω∈good := by
    rw [←ae_map_iff hb.aemeasurable hg,hLaw,ae_map_iff hb'.aemeasurable hg]
    exact hgood'
  filter_upwards [hgood] with ω ⟨z,hz⟩
  change z.1.1=b ω at hz
  rw [←hz,gapSolve_of_relation hk hk4 hρ hd z.2]
  exact ⟨rfl,z.2⟩

end IGBlueprint.Lib.N3_2
