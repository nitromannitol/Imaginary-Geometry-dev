import IGBlueprint.Lib.N3_2ZhanGapGlobalEntrance
import IGBlueprint.Lib.N3_2ZhanDegenerateLaunch
import InteractingSLE.Spec.ZhanGT4.CrosscutRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE

/-- The actual zero-seed driver and two force equations give the
two-gap integral record, including integrability at the degenerate seed. -/
theorem intermediateGapOn_of_launch {k ρ d : ℝ} {T : ℝ≥0}
    {B W : ℝ≥0 → ℝ} {V : Fin 2 → ℝ≥0 → ℝ}
    (hWc : Continuous W) (hVc : ∀ i,Continuous (V i))
    (hW0 : W 0=0) (hV0 : V 0 0=0) (hV1 : V 1 0=d) (hd : 0<d)
    (hsep : ∀ t,0<t → t≤T → W t<V 0 t ∧ V 0 t<V 1 t)
    (hWe : ∀ t≤T,W t=Real.sqrt k*B t+∫ s in (0:ℝ)..t,intermediateJ k ρ
      (V 0 s.toNNReal-W s.toNNReal) (V 1 s.toNNReal-W s.toNNReal))
    (hVe : ∀ i t,t≤T → V i t=V i 0+∫ s in (0:ℝ)..t,2/(V i s.toNNReal-W s.toNNReal))
    (hJi : ∀ t≤T,IntervalIntegrable (fun s : ℝ=>intermediateJ k ρ
      (V 0 s.toNNReal-W s.toNNReal) (V 1 s.toNNReal-W s.toNNReal)) volume 0 t)
    (hVi : ∀ i t,t≤T → IntervalIntegrable (fun s : ℝ=>(V i s.toNNReal-W s.toNNReal)⁻¹) volume 0 t) :
    IntermediateGapOn k ρ T (fun t=>B t.toNNReal)
      (fun t=>V 0 t.toNNReal-W t.toNNReal) (fun t=>V 1 t.toNNReal-V 0 t.toNNReal) := by
  let X := fun s : ℝ=>V 0 s.toNNReal-W s.toNNReal
  let D := fun s : ℝ=>V 1 s.toNNReal-V 0 s.toNNReal
  let f := fun s : ℝ=>2/(V 0 s.toNNReal-W s.toNNReal)
  let g := fun s : ℝ=>2/(V 1 s.toNNReal-W s.toNNReal)
  let J := fun s : ℝ=>intermediateJ k ρ (V 0 s.toNNReal-W s.toNNReal) (V 1 s.toNNReal-W s.toNNReal)
  have hX0 : X 0=0 := by simp [X,hW0,hV0]
  have hD0 : D 0=d := by simp [D,hV0,hV1]
  have hpos (s : ℝ) (hs : s∈Ioc (0:ℝ) T) : 0<X s ∧ 0<D s := by
    obtain ⟨h1,h2⟩ := hsep s.toNNReal (Real.toNNReal_pos.2 hs.1) (Real.toNNReal_le_iff_le_coe.2 hs.2)
    exact ⟨sub_pos.mpr h1,sub_pos.mpr h2⟩
  have hFI (t : ℝ≥0) (ht : t≤T) : IntervalIntegrable f volume 0 t := by
    simpa [f,div_eq_mul_inv] using (hVi 0 t ht).const_mul 2
  have hGI (t : ℝ≥0) (ht : t≤T) : IntervalIntegrable g volume 0 t := by
    simpa [g,div_eq_mul_inv] using (hVi 1 t ht).const_mul 2
  have hJX (s : ℝ) : J s=intermediateJ k ρ (X s) (X s+D s) := by
    congr 1; dsimp [X,D]; ring
  have hDX (s : ℝ) (hs : s∈Ioc (0:ℝ) T) : g s-f s=-2*D s/(X s*(X s+D s)) := by
    have hp := hpos s hs
    have he : V 1 s.toNNReal-W s.toNNReal=X s+D s := by dsimp [X,D]; ring
    change 2/(V 1 s.toNNReal-W s.toNNReal)-2/X s=_
    rw [he]
    field_simp [hp.1.ne',(add_pos hp.1 hp.2).ne']
    ring
  refine ⟨((hVc 0).sub hWc).comp continuous_real_toNNReal |>.continuousOn,
    ((hVc 1).sub (hVc 0)).comp continuous_real_toNNReal |>.continuousOn,?_,?_,fun t ht=>(hpos t ht).1,?_,?_,?_,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,hX0]
    · exact (hpos t ⟨he,ht.2⟩).1.le
  · intro t ht
    rcases ht.1.eq_or_lt with he|he
    · simpa [←he,hD0] using hd
    · exact (hpos t ⟨he,ht.2⟩).2
  · exact ((hFI T le_rfl).sub (hJi T le_rfl)).congr (fun s _=>by rw [hJX]; rfl)
  · exact ((hGI T le_rfl).sub (hFI T le_rfl)).congr (by rw [uIoc_of_le T.2]; exact hDX)
  · intro t ht
    have htt : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h0 := hVe 0 t.toNNReal htt
    have h1 := hWe t.toNNReal htt
    have hF := intervalIntegral.integral_sub (hFI t.toNNReal htt) (hJi t.toNNReal htt)
    simp only [Real.coe_toNNReal _ ht.1] at h0 h1 hF
    change X t=X 0-Real.sqrt k*B t.toNNReal+_
    rw [hX0]
    change V 0 t.toNNReal-W t.toNNReal=_
    rw [h0,h1,hV0]
    simp_rw [←hJX]
    rw [hF]
    ring
  · intro t ht
    have htt : t.toNNReal≤T := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h0 := hVe 0 t.toNNReal htt
    have h1 := hVe 1 t.toNNReal htt
    have hF := intervalIntegral.integral_sub (hGI t.toNNReal htt) (hFI t.toNNReal htt)
    simp only [Real.coe_toNNReal _ ht.1] at h0 h1 hF
    change D t=D 0+_
    rw [hD0]
    change V 1 t.toNNReal-V 0 t.toNNReal=_
    rw [h0,h1,hV0,hV1]
    have hE : (∫ s in (0:ℝ)..t,g s-f s)=∫ s in (0:ℝ)..t,-2*D s/(X s*(X s+D s)) := by
      apply intervalIntegral.integral_congr_ae
      refine ae_of_all _ fun s hs=>hDX s ?_
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1,hs.2.trans ht.2⟩
    rw [←hE,hF]
    ring

/-- The actual bounded-Girsanov zero-seed entrance admits a global
adapted two-gap extension on the usual Brownian augmentation. -/
theorem exists_intermediate_global_zero_gaps {k ρ d : ℝ}
    (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) (hd : 0<d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q)
      (𝓕 : Filtration ℝ≥0 mΩ) (B X D : ℝ≥0 → Ω → ℝ),
      IsFilteredBrownianReal 𝓕 B Q ∧ (∀ ω,Continuous (B · ω)) ∧ (∀ ω,B 0 ω=0) ∧
      (∀ t,Measurable[𝓕 t] (X t)) ∧ (∀ t,Measurable[𝓕 t] (D t)) ∧
      ∀ᵐ ω ∂Q,X 0 ω=0 ∧ D 0 ω=d ∧
        ∀ T : ℝ≥0,IntermediateGapOn k ρ T (fun t=>B t.toNNReal ω)
          (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω) := by
  obtain ⟨Ω,mΩ,Q,hQ,𝓕,W,V,B,hB,hW,hV,hLoc⟩ := exists_intermediate_degenerate_launch_integrable hk hk4 hρ hd
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨B',hBm,hBc,hB0,hB',hBae⟩ := ZhanGT4.exists_continuous_version_zero hB
  let F := usualAugmentation 𝓕 Q
  let X := fun t ω=>V 0 t ω-W t ω
  let D := fun t ω=>V 1 t ω-V 0 t ω
  have hXm (t : ℝ≥0) : Measurable[F t] (X t) := ((hV 0 t).sub (hW t)).mono (Ito.le_usualAugmentation 𝓕 Q t) le_rfl
  have hDm (t : ℝ≥0) : Measurable[F t] (D t) := ((hV 1 t).sub (hV 0 t)).mono (Ito.le_usualAugmentation 𝓕 Q t) le_rfl
  have hLoc' : ∀ᵐ ω ∂Q,∃ T : ℝ≥0,0<T ∧ IntermediateGapOn k ρ T
      (fun t=>B' t.toNNReal ω) (fun t=>X t.toNNReal ω) (fun t=>D t.toNNReal ω) := by
    filter_upwards [hLoc,hBae] with ω ⟨hWc,hVc,hW0,hV0,hV1,T,hT,hsep,hWe,hVe,hJi,hVi⟩ hBω
    refine ⟨T,hT,intermediateGapOn_of_launch hWc hVc hW0 hV0 hV1 hd hsep
      (fun t ht=>by rw [hBω]; exact hWe t ht) hVe hJi hVi⟩
  obtain ⟨X',D',hX',hD',he⟩ := exists_intermediate_global_from_entrance hB' hBc hB0 hXm hDm hk hk4 hρ hLoc'
  refine ⟨Ω,mΩ,Q,hQ,F,B',X',D',hB',hBc,hB0,hX',hD',?_⟩
  filter_upwards [hLoc,he] with ω ⟨_,_,hW0,hV0,hV1,-⟩ ⟨hx,hd',h⟩
  exact ⟨by rw [hx]; simp [X,hW0,hV0],by rw [hd']; simp [D,hV0,hV1],h⟩

end IGBlueprint.Lib.N3_2
