import IGBlueprint.Lib.N76_1AreaCovariance
import IGBlueprint.Lib.N76_1LengthCovariance

/-! A genuine full-radius vague limit on a compact continuous patch
selects the actual frozen dyadic measure. Diffuseness and full support
are transported by the exact chart, on its open source domain. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1Select
open N76_1WindowRestrict N76_1CirclePatch N76_1AreaChange N76_1LengthChange N76_1Readings N76_1ReadBasics

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A weight continuous on the compact in question gives finite mass
there, also for the guarded reference measure. -/
theorem weighted_compact_finite {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {A K : Set X} (hK : IsCompact K) {w : X→ℝ} (hw : ContinuousOn w K) :
    weight (vol.restrict A) w K<⊤ := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hw
  unfold weight
  rw [withDensity_apply _ hK.measurableSet]
  have hle : (∫⁻ x in K,ENNReal.ofReal (w x)∂vol.restrict A)≤
      ENNReal.ofReal (max M 0)*vol K := by
    calc
      _ ≤ ∫⁻ _ in K,ENNReal.ofReal (max M 0)∂vol.restrict A := by
        apply setLIntegral_mono' hK.measurableSet
        intro x hx
        apply ENNReal.ofReal_le_ofReal
        exact (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hM x hx).trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M 0)*(vol.restrict A) K := by rw [setLIntegral_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Measure.restrict_le_self K) bot_le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- A small-circle area patch has eventually finite regularized mass
on each actual compact, hence the chosen measure equals its full limit. -/
theorem area_select {V : Window} {g : Fld V} {γ : ℝ} {ν : Measure ℂ}
    (hp : CirclePatch g (points V)) (hν : AreaLimit γ g ν) : areaLimit γ g=ν := by
  apply choose_dyadic V.isOpen hν
  intro K hKV hK
  obtain ⟨δ,hδ,hc,_⟩ := hp K hKV hK
  have hr : Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with n hn
  let ε := ((2:ℝ)^n)⁻¹
  have he : ε∈Ioo (0:ℝ) δ := ⟨by positivity,hn⟩
  apply weighted_compact_finite hK
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (hc.comp (continuousOn_id.prodMk continuousOn_const) (fun z hz=>⟨hz,he⟩))))

/-- Compact length finiteness follows from the same complex patch at
real centers. -/
theorem length_select {V : Window} {g : Fld V} {J : Set ℝ} (hJ : IsOpen J) {γ : ℝ} {ν : Measure ℝ}
    (hp : CirclePatch g (Complex.ofReal '' J)) (hν : LengthLimit γ J g ν) : lengthLimit γ J g=ν := by
  apply choose_dyadic hJ hν
  intro K hKJ hK
  obtain ⟨δ,hδ,hc,_⟩ := hp (Complex.ofReal '' K) (image_mono hKJ) (hK.image Complex.continuous_ofReal)
  have hr : Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div,inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  filter_upwards [hr.eventually (Iio_mem_nhds hδ)] with n hn
  let ε := ((2:ℝ)^n)⁻¹
  have he : ε∈Ioo (0:ℝ) δ := ⟨by positivity,hn⟩
  apply weighted_compact_finite hK
  exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul (hc.comp (Complex.continuous_ofReal.continuousOn.prodMk continuousOn_const)
      (fun z hz=>⟨mem_image_of_mem _ hz,he⟩))).div_const 2))

/-- Inverting an injective chart on a supported source takes diffuse,
locally full-support target mass to diffuse, locally full-support
source mass. The inverse is continuous on the open target. -/
theorem diffuse_pullback {V O : Set X} (hV : IsOpen V) (hO : IsOpen O)
    {F G : X→X} (hF : Measurable F) (hG : Measurable G)
    (hFc : ContinuousOn F V) (hGc : ContinuousOn G O)
    (hFW : MapsTo F V O) (hGV : MapsTo G O V)
    (hGF : ∀ x∈V,G (F x)=x) (hFG : ∀ y∈O,F (G y)=y)
    {ν μ : Measure X} (hν : ν Vᶜ=0) (hmap : ν.map F=μ.restrict O) (hμ : diffuseSupport O μ) :
    diffuseSupport V ν := by
  refine ⟨fun x=>?_,fun B hBV hBo hBne=>?_⟩
  · by_cases hx:x∈V
    · have hnull : (ν.map F) {F x}=0 := by
        rw [hmap,Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (hμ.1 _)
      rw [Measure.map_apply hF (measurableSet_singleton _)] at hnull
      exact measure_mono_null (fun y hy=>by rw [mem_singleton_iff.1 hy];rfl) hnull
    · exact measure_mono_null (singleton_subset_iff.2 hx) hν
  · have hImg : F '' B=O∩G ⁻¹' B := by
      ext y;constructor
      · rintro ⟨x,hx,rfl⟩;exact ⟨hFW (hBV hx),by rw [mem_preimage,hGF _ (hBV hx)];exact hx⟩
      · rintro ⟨hy,hyB⟩;exact ⟨G y,hyB,hFG y hy⟩
    have hBo' : IsOpen (F '' B) := by rw [hImg];exact hGc.isOpen_inter_preimage hO hBo
    have hBO : F '' B⊆O := image_subset_iff.2 (hFW.mono_left hBV)
    have hP : 0<(ν.map F) (F '' B) := by
      rw [hmap,Measure.restrict_apply hBo'.measurableSet,inter_eq_left.2 hBO]
      exact hμ.2 _ hBO hBo' (hBne.image F)
    rw [Measure.map_apply hF hBo'.measurableSet] at hP
    have hEq : ν (F ⁻¹' (F '' B))=ν B := by
      have he : F ⁻¹' (F '' B)=ᵐ[ν] B := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with x hx
        have hxV := not_not.1 hx
        change (F x∈F '' B)=(x∈B)
        apply propext;constructor
        · rintro ⟨y,hy,he⟩
          rw [←hGF x hxV,←he,hGF y (hBV hy)];exact hy
        · exact mem_image_of_mem F
      exact measure_congr he
    rwa [hEq] at hP

end IGBlueprint.Lib.N76_1Select

#print axioms IGBlueprint.Lib.N76_1Select.weighted_compact_finite
#print axioms IGBlueprint.Lib.N76_1Select.area_select
#print axioms IGBlueprint.Lib.N76_1Select.length_select
#print axioms IGBlueprint.Lib.N76_1Select.diffuse_pullback
