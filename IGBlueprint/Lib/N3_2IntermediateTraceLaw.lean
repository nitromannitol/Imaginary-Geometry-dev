import IGBlueprint.Lib.N3_2IntermediateDriverRead
import IGBlueprint.Lib.N3_2ZhanGlobalRecover
import IGBlueprint.Lib.N3_2ZhanTraceUnbounded
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- The actual nonlinear drift is integrable on a finite launch
whenever both inverse force gaps are integrable. The Euler correction
is continuous, including at the initial zero first gap. -/
theorem intermediateJ_integrable_of_launch {k ρ T : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hT : 0≤T) {X D : ℝ→ℝ} (hX : ContinuousOn X (Icc 0 T))
    (hD : ContinuousOn D (Icc 0 T))
    (hXp : ∀ t∈Icc 0 T,0≤X t) (hDp : ∀ t∈Icc 0 T,0<D t)
    (hXi : IntervalIntegrable (fun t=>(X t)⁻¹) volume 0 T)
    (hYi : IntervalIntegrable (fun t=>(X t+D t)⁻¹) volume 0 T) :
    IntervalIntegrable (fun t=>intermediateJ k ρ (X t) (X t+D t)) volume 0 T := by
  have hY := hX.add hD
  have hYp (t : ℝ) (ht : t∈Icc 0 T) := add_pos_of_nonneg_of_pos (hXp t ht) (hDp t ht)
  have hQc := hX.div hY (fun t ht=>(hYp t ht).ne')
  have hMaps : MapsTo (fun t=>X t/(X t+D t)) (Icc 0 T) (Ioo (-1:ℝ) 1) := by
    intro t ht
    exact ⟨by linarith [div_nonneg (hXp t ht) (hYp t ht).le],
      (div_lt_one (hYp t ht)).2 (lt_add_of_pos_right _ (hDp t ht))⟩
  obtain ⟨hU,hUp⟩ := intermediateU_smooth_positive hk hk4 hρ
  have hU₁ : ContDiffOn ℝ 1 (intermediateU k ρ) (Ioo (-1:ℝ) 1) := hU.of_le (by simp)
  have hU₂ : ContDiffOn ℝ 1 (deriv (intermediateU k ρ)) (Ioo (-1:ℝ) 1) := hU.deriv_of_isOpen isOpen_Ioo (by simp)
  have hLi := (hU₂.continuousOn.comp hQc hMaps).div (hU₁.continuousOn.comp hQc hMaps)
    (fun t ht=>(hUp _ (hMaps ht)).ne')
  have hG : ContinuousOn (fun t=>intermediateG k ρ (X t/(X t+D t))) (Icc 0 T) := by
    apply (continuousOn_const.add ((continuousOn_const.mul hQc).mul hLi)).congr
    intro t ht
    rw [intermediateG_eq_U]
    ring
  have hf := ((hXi.sub hYi).neg).mul_continuousOn (by rw [uIcc_of_le hT];exact hG)
  simpa [intermediateJ,one_div] using hf

/-- Canonical tip evaluations read from the universal intermediate
solution at a fixed time are Borel. -/
def intermediateTip (k ρ d : ℝ) (b : GapPath) (t : ℝ≥0) : ℂ :=
  LP.traceAt t (gapDriver (gapSolve k ρ d b))

theorem measurable_intermediateTip {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d)
    (t : ℝ≥0) : Measurable (fun b=>intermediateTip k ρ d b t) :=
  (LP.measurable_traceAt t).comp (measurable_pi_iff.2 fun s=>
    (measurable_gapDriver s).comp (measurable_gapSolve hk hk4 hρ hd))

/-- The infinite-capacity intermediate path has unbounded physical
range on countably many time reads. This is the Borel event needed
for terminal contact under any actual tilted column Brownian. -/
def intermediateUnbounded (k ρ d : ℝ) (b : GapPath) : Prop :=
  ∀ n : ℕ,∃ r : ℚ, (n:ℝ)<‖intermediateTip k ρ d b (r:ℝ).toNNReal‖

theorem measurableSet_intermediateUnbounded {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    MeasurableSet {b | intermediateUnbounded k ρ d b} := by
  unfold intermediateUnbounded
  rw [setOf_forall]
  exact MeasurableSet.iInter fun n=>by
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun r=>measurableSet_lt measurable_const
      (measurable_intermediateTip hk hk4 hρ hd (r:ℝ).toNNReal).norm

/-- The universal unboundedness event has full Brownian measure.
Use the actual global weak evolution, genuine generated trace and
the unique universal Brownian gap read; then transfer its Borel event. -/
theorem ae_intermediateUnbounded_of_brownian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    ∀ᵐ ω∂P,intermediateUnbounded k ρ d (BesselHit.toC B hBc ω) := by
  obtain ⟨Ω',m',Q,hQ,F,W,V,B',hB',hWm,hVm,hPath⟩ :=
    exists_intermediate_global_zero_evolution hk hk4 hρ hd
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨Bv,_,hBvc,hBv0,hBv,hBvae⟩ := ZhanGT4.exists_continuous_version_zero hB'
  have hGen := intermediate_global_has_trace hk hk4 hρ hd hB' hWm hVm
    (hPath.mono fun ω h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,h.2.2.2.2.2.2.1 0,h.2.2.2.2.2.2.2.1,
      fun t=>by simpa [h.2.2.2.1] using h.2.2.2.2.2.2.2.2 0 t⟩)
  let b := BesselHit.toC B hBc
  let b' := BesselHit.toC Bv hBvc
  have hb := BesselHit.measurable_toC hBc (fun t=>(hB.stronglyAdapted t).measurable.mono (𝓕.le' t) le_rfl)
  have hb' := BesselHit.measurable_toC hBvc (fun t=>(hBv.stronglyAdapted t).measurable.mono ((usualAugmentation F Q).le' t) le_rfl)
  have hLaw : P.map b=Q.map b' := by
    apply BesselHit.measure_C_ext
    rw [Measure.map_map BesselHit.measurable_coeC hb,Measure.map_map BesselHit.measurable_coeC hb']
    rw [map_eq_iff_forall_finset_map_restrict_eq
      ((BesselHit.measurable_coeC.comp hb).aemeasurable) ((BesselHit.measurable_coeC.comp hb').aemeasurable)]
    intro I
    rw [((isFilteredPreBrownian_of_isFilteredBrownianReal hB).1.hasLaw I).map_eq,
      ((isFilteredPreBrownian_of_isFilteredBrownianReal hBv).1.hasLaw I).map_eq]
  have hGood : ∀ᵐ ω∂Q,intermediateUnbounded k ρ d (b' ω) := by
    filter_upwards [hPath,hGen,hBvae] with ω ⟨hWc,hVc,hW0,hV0,hV1,hsep,hVi,hWe,hVe⟩ hGenω hBω
    let X : GapPath := ⟨fun t=>V 0 t ω-W t ω,(hVc 0).sub hWc⟩
    let D : GapPath := ⟨fun t=>V 1 t ω-V 0 t ω,(hVc 1).sub (hVc 0)⟩
    let z : GapRecord := (b' ω,X,D)
    have hX0 : X 0=0 := by simp [X,hW0,hV0]
    have hD0 : D 0=d := by simp [D,hV0,hV1]
    have hJi (t : ℝ≥0) : IntervalIntegrable (fun s : ℝ=>intermediateJ k ρ
        (V 0 s.toNNReal ω-W s.toNNReal ω) (V 1 s.toNNReal ω-W s.toNNReal ω)) volume 0 t := by
      have hXp (s : ℝ) (hs : s∈Icc 0 t) : 0≤X s.toNNReal := by
        rcases hs.1.eq_or_lt with he|he
        · simp [←he,hX0]
        · exact (sub_pos.2 (hsep _ (Real.toNNReal_pos.2 he)).1).le
      have hDp (s : ℝ) (hs : s∈Icc 0 t) : 0<D s.toNNReal := by
        rcases hs.1.eq_or_lt with he|he
        · simpa [←he,hD0] using hd
        · exact sub_pos.2 (hsep _ (Real.toNNReal_pos.2 he)).2
      have hi := intermediateJ_integrable_of_launch hk hk4 hρ t.coe_nonneg
        (X.continuous.comp Real.continuous_toNNReal).continuousOn
        (D.continuous.comp Real.continuous_toNNReal).continuousOn hXp hDp (hVi 0 t)
        ((hVi 1 t).congr fun s _=>by dsimp [X,D];ring_nf)
      apply hi.congr
      intro s _
      dsimp [X,D]
      congr 2 <;> ring
    have hRel : GapGlobalRelation k ρ d z := by
      refine ⟨hBv0 ω,hX0,hD0,fun T=>?_⟩
      exact intermediateGapOn_of_launch hWc hVc hW0 hV0 hV1 hd (fun t ht _=>hsep t ht)
        (fun t _=>by rw [hBω];exact hWe t) (fun i t _=>hVe i t)
        (fun t _=>hJi t) (fun i t _=>hVi i t)
    have he := gapSolve_of_relation hk hk4 hρ hd hRel
    have hRead : gapDriver z=(W · ω) := by
      funext t
      dsimp [gapDriver,z,X]
      rw [←show V 0 t ω=∫ s in (0:ℝ)..t,2/(V 0 s.toNNReal ω-W s.toNNReal ω) by simpa [hV0] using hVe 0 t]
      ring
    have hTip (t : ℝ≥0) : intermediateTip k ρ d (b' ω) t=LP.traceAt t (W · ω) := by
      unfold intermediateTip
      rw [show b' ω=z.1 from rfl,he,hRead]
    have hc : Continuous (fun t=>LP.traceAt t (W · ω)) :=
      continuousOn_univ.1 (hGenω.2.1.mono fun _ _=>le_top)
    have hDense : DenseRange (fun q : ℚ=>(q:ℝ).toNNReal) :=
      Real.surjective_toNNReal.denseRange.comp Rat.denseRange_cast Real.continuous_toNNReal
    intro n
    obtain ⟨t,ht⟩ := global_generating_trace_unbounded hWc hW0 hGenω (n:ℝ)
    have hopen : IsOpen {t : ℝ≥0 | (n:ℝ)<‖LP.traceAt t (W · ω)‖} :=
      isOpen_lt continuous_const hc.norm
    obtain ⟨r,hr⟩ := hDense.exists_mem_open hopen ⟨t,ht⟩
    exact ⟨r,by rw [hTip];exact hr⟩
  have hm := measurableSet_intermediateUnbounded hk hk4 hρ hd
  rw [←ae_map_iff hb.aemeasurable hm,hLaw,ae_map_iff hb'.aemeasurable hm]
  exact hGood

end IGBlueprint.Lib.N3_2
