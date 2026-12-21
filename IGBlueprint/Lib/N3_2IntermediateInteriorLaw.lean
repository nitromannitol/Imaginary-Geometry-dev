import IGBlueprint.Lib.N3_2IntermediateInteriorEvent
import IGBlueprint.Lib.N3_2ZhanGlobalRecover

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- The exact universal global intermediate trace is interior at
every finite positive time under every continuous filtered Brownian
law, by the actual weak global simple trace and Borel law transfer. -/
theorem ae_intermediate_interior_of_brownian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {B : ℝ≥0→Ω→ℝ}
    (hB : IsFilteredBrownianReal 𝓕 B P) (hBc : ∀ ω,Continuous (B · ω))
    {k ρ d : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    ∀ᵐ ω∂P,GapInteriorTrace k ρ d (gapSolve k ρ d (BesselHit.toC B hBc ω)) := by
  obtain ⟨Ω',m',Q,hQ,F,W,V,B',hB',hWm,hVm,hPath⟩ :=
    exists_intermediate_global_zero_evolution hk hk4 hρ hd
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨Bv,_,hBvc,hBv0,hBv,hBvae⟩ := ZhanGT4.exists_continuous_version_zero hB'
  have hGen := intermediate_global_has_simple_trace hk hk4 hρ hd hB' hWm hVm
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
  have hGood : ∀ᵐ ω∂Q,GapInteriorTrace k ρ d (gapSolve k ρ d (b' ω)) := by
    filter_upwards [hPath,hGen,hBvae] with ω ⟨hWc,hVc,hW0,hV0,hV1,hsep,hVi,hWe,hVe⟩ ⟨hGenω,hInj,hInterior⟩ hBω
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
    change GapInteriorTrace k ρ d (gapSolve k ρ d z.1)
    rw [he]
    refine ⟨hRel,?_,?_⟩
    · intro n
      rw [hRead]
      exact ⟨fun t=>LP.traceAt t (W · ω),hGenω.mono_horizon le_top⟩
    · rw [hRead]
      exact interiorTipTest_iff (continuousOn_univ.1 (hGenω.2.1.mono fun _ _=>le_top)) |>.2 hInterior
  have hm := (measurableSet_gapInteriorTrace hk hk4 hρ hd).preimage (measurable_gapSolve hk hk4 hρ hd)
  rw [←ae_map_iff hb.aemeasurable hm,hLaw,ae_map_iff hb'.aemeasurable hm]
  exact hGood

end IGBlueprint.Lib.N3_2
