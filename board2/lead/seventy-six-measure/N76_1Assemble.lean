import IGBlueprint.Lib.N76_1Select
import IGBlueprint.Lib.N76_1AreaActualWindow
import IGBlueprint.Lib.N76_1OrdinaryRaw

/-! Assembly of the exact simultaneous frozen 76.1 conclusion. The
single countable common-class event and the actual window-limit event
are intersected before quantifying over arbitrary charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1Assemble
open N76_1Select N76_1WindowRestrict N76_1Readings N76_1CirclePatch N76_1CommonReadings
open N76_1OrdinaryRaw N76_1AreaActualWindow N76_1LengthActualWindow N76_1AreaCovariance N76_1LengthCovariance N76_1ChartPatch
open N76_1ReflectionCommon N76_1RealChart N76_1AreaChange N76_1LengthChange N21_1Pair

/-- The empty window has exactly the zero frozen area measure and an
empty local patch. -/
theorem empty_area {V : Window} (hV : points V=∅) (γ : ℝ) (g : Fld V) :
    CirclePatch g (points V) ∧ AreaLimit γ g (areaLimit γ g) ∧
      diffuseSupport (points V) (areaLimit γ g) ∧ areaLimit γ g=0 := by
  have hp : CirclePatch g (points V) := by
    intro K hK _
    have he : K=∅ := subset_empty_iff.1 (hV ▸ hK)
    subst K
    exact ⟨1,one_pos,by simp,by simp⟩
  have hv : AreaLimit γ g 0 := by
    refine ⟨by simp,fun _ _ _=>by simp,fun f _ _ hs=>?_⟩
    have he : ∀ z,f z=0 := fun z=>image_eq_zero_of_notMem_tsupport (fun hz=>by simpa [hV] using hs hz)
    simp [he]
  have hs := area_select hp hv
  rw [hs]
  exact ⟨hp,hv,⟨by simp,fun B hB _ hNe=>by have hE : B=∅ := subset_empty_iff.1 (hV ▸ hB);simp [hE] at hNe⟩,rfl⟩

/-- The exponential weighting has diffuse full support on the
original window with a continuous correction defined only there. -/
theorem weighted_diffuse {U : Window} {μ : Measure ℂ} (hμ0 : μ (points U)ᶜ=0)
    (hμ : diffuseSupport (points U) μ) {v : ℂ→ℝ} (hv : ContinuousOn v (points U)) :
    diffuseSupport (points U) (weight μ (fun z=>Real.exp (v z))) := by
  let v' := (points U).piecewise v (fun _=>0)
  have hm : Measurable v' := hv.measurable_piecewise continuousOn_const U.isOpen.measurableSet
  have he : weight μ (fun z=>Real.exp (v z))=weight μ (fun z=>Real.exp (v' z)) := by
    unfold weight
    apply withDensity_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ0] with z hz
    rw [piecewise_eq_of_mem _ _ _ (not_not.1 hz)]
  rw [he]
  exact N76_1.diffuse_weight hμ hm

/-- On any chart from the same ordinary sample, the actual scalar
patch determines the chosen full-radius measure and its support. -/
theorem area_all_charts {U : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty) (hg : Common U g)
    {γ : ℝ} (hγ : 0<γ) {μ : Measure ℂ}
    (hW : N76_1FreeWindowCore.HasWindowProperty volume (points U) γ (γ^2/2) (QuantumZipper.E6.swC γ) (QuantumZipper.E6.swC' γ)
      (fun z r=>quantumCircle g z (min r (N76_1FreeWindowCore.coarseRad (points U) z))) μ)
    (hμ : AreaLimit γ g μ) (hD : diffuseSupport (points U) μ)
    (V : Window) (F : ℂ→ℂ) (v : ℂ→ℝ) (hd : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hFU : F '' points V⊆points U) (hv : ContinuousOn v (points U)) :
    let g' := pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g
    let ν := areaLimit γ g'
    CirclePatch g' (points V) ∧ AreaLimit γ g' ν ∧ diffuseSupport (points V) ν ∧
      ν.map F=(weight μ (fun z=>Real.exp (γ*v z))).restrict (F '' points V) := by
  let a (z:ℂ) := v (F z)+quantumQ γ*Real.log ‖deriv F z‖
  let g' := pullAdd V F a g
  have hm := image_subset_iff.1 hFU
  have hDer := (hd.deriv V.isOpen).continuousOn.norm
  have ha : ContinuousOn a (points V) := (hv.comp hd.continuousOn hm).add (continuousOn_const.mul
    (hDer.log fun z hz=>norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)))
  have hp := chart_patch hg hd hi hm ha
  obtain ⟨ν,hν,hmν⟩ := area_chart_limit hUc hg hγ hW hμ hd hi hFU hv
  have hSel := area_select hp hν
  obtain ⟨hO,F',G,hFm,hGm,hFe,hFc,hGc,hFO,hGV,hGF,hFG⟩ := N76_1.chart V.isOpen hd hi
  have hFe' : F'=ᵐ[ν] F := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν.1] with x hx
    exact hFe (not_not.1 hx)
  have hmν' : ν.map F'=(weight μ (fun z=>Real.exp (γ*v z))).restrict (F '' points V) := by
    rw [Measure.map_congr hFe'];exact hmν
  have hw := weighted_diffuse hμ.1 hD (continuousOn_const.mul hv)
  have hw' : diffuseSupport (F '' points V) (weight μ (fun z=>Real.exp (γ*v z))) :=
    ⟨hw.1,fun B hB hBo hNe=>hw.2 B (hB.trans hFU) hBo hNe⟩
  have hDν := diffuse_pullback V.isOpen hO hFm hGm hFc hGc hFO hGV hGF hFG hν.1 hmν' hw'
  rw [hSel]
  exact ⟨hp,hν,hDν,hmν⟩

/-- The exact ordinary area clause, on a single common event before
quantifying over windows, charts and continuous additions. -/
theorem ae_area_clause (γ : ℝ) (hγ : γ∈Ioo 0 2) (U : Window) (hUb : Bornology.IsBounded (points U)) :
    ∀ᵐ g∂gffLaw U 0,
      let μ := areaLimit γ g
      CirclePatch g (points U) ∧ AreaLimit γ g μ ∧ diffuseSupport (points U) μ ∧
        ∀ (V : Window) (F : ℂ→ℂ) (v : ℂ→ℝ),DifferentiableOn ℂ F (points V)→InjOn F (points V)→
          F '' points V⊆points U→ContinuousOn v (points U)→
          let g' := pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g
          let ν := areaLimit γ g'
          CirclePatch g' (points V) ∧ AreaLimit γ g' ν ∧ diffuseSupport (points V) ν ∧
            ν.map F=(weight μ (fun z=>Real.exp (γ*v z))).restrict (F '' points V) := by
  have hUc : (points U)ᶜ.Nonempty := by
    by_contra hn
    have he : points U=univ := compl_eq_empty_iff.1 (not_nonempty_iff_eq_empty.1 hn)
    exact NormedSpace.unbounded_univ ℂ ℂ (he ▸ hUb)
  rcases (points U).eq_empty_or_nonempty with hE|hNe
  · apply Eventually.of_forall
    intro g
    obtain ⟨hp,hμ,hD,h0⟩ := empty_area hE γ g
    refine ⟨hp,hμ,hD,fun V F v hd hi hm hv=>?_⟩
    have hV : points V=∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have hh := hm (mem_image_of_mem F hz)
      simpa [hE] using hh
    obtain ⟨hp',hν,hD',h0'⟩ := empty_area hV γ (pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g)
    exact ⟨hp',hν,hD',by rw [h0',h0];simp [weight]⟩
  have hCommon := ae_common (zbAdmissible_of_isBounded hUb)
  have hRaw : ∀ᵐ g∂gffLaw U 0,∀ z r,(z,r)∈circleDomain U→
      Tendsto (fun n=>g (circleTest (U:=U) z r n)) atTop (𝓝 (quantumCircle g z r)) := hCommon.mono fun g hg=>(common_ordinary_raw hUc hg).2
  have hCont := hCommon.mono fun g hg=>(common_ordinary_raw hUc hg).1
  filter_upwards [hCommon,ae_actual_area_window hUb hNe hUc hγ hRaw hCont] with g hg ⟨μ,hW,hμ,hSel,hD⟩
  have hR := common_ordinary_raw hUc hg
  have hp : CirclePatch g (points U) := circlePatch_of_raw subset_rfl hR.1 hR.2
  rw [hSel] at hD ⊢
  exact ⟨hp,hμ,hD,area_all_charts hUc hg hγ.1 hW hμ hD⟩

/-- The exact reflected length clause on the original disk law. -/
theorem ae_length_clause (γ : ℝ) (hγ : γ∈Ioo 0 2) :
    ∀ᵐ h∂gffLaw dWin 0,
      let G := reflectedDisk h
      let I := Ioo (-1:ℝ) 1
      let ν := lengthLimit γ I G
      CirclePatch G (Complex.ofReal '' I) ∧ LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
        ∀ (J : Set ℝ) (f : ℝ→ℝ) (F : ℂ→ℂ) (W : Window),IsOpen J→
          (∀ t∈J,(t:ℂ)∈points W ∧ F (t:ℂ)=(f t:ℂ))→
          DifferentiableOn ℂ F (points W)→InjOn F (points W)→f '' J⊆I→
          let V := win (points W∩F ⁻¹' points dWin)
          let h' := pullAdd V F (fun z=>quantumQ γ*Real.log ‖deriv F z‖) G
          let ν' := lengthLimit γ J h'
          CirclePatch h' (Complex.ofReal '' J) ∧ LengthLimit γ J h' ν' ∧ diffuseSupport J ν' ∧
            ν'.map f=ν.restrict (f '' J) := by
  have hDc : (points dWin)ᶜ.Nonempty := by rw [points_diskWin];exact ⟨1,by simp [D]⟩
  have hCommon := ae_common diskWin_admissible
  have hRaw : ∀ᵐ g∂gffLaw dWin 0,∀ z r,(z,r)∈circleDomain dWin→
      Tendsto (fun n=>g (circleTest (U:=dWin) z r n)) atTop (𝓝 (quantumCircle g z r)) := hCommon.mono fun g hg=>(common_ordinary_raw hDc hg).2
  have hCont := hCommon.mono fun g hg=>(common_ordinary_raw hDc hg).1
  filter_upwards [hCommon,ae_actual_length_window hγ hRaw hCont] with g hg ⟨ν,hWin,hν,hSel,hD⟩
  have hg' := reflected_common hg
  have hR := common_ordinary_raw hDc hg'
  have hI : Complex.ofReal '' Ioo (-1:ℝ) 1⊆points dWin := by
    rw [points_diskWin]
    rintro _ ⟨t,ht,rfl⟩
    change (t:ℂ)∈ball (0:ℂ) 1
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ht
  have hp := circlePatch_of_raw hI hR.1 hR.2
  change CirclePatch (reflectedDisk g) (Complex.ofReal '' Ioo (-1:ℝ) 1) ∧ _
  rw [hSel] at hD ⊢
  refine ⟨hp,hν,hD,fun J f F W hJ hF hd hi hImg=>?_⟩
  let V := win (points W∩F ⁻¹' points dWin)
  let h' := pullAdd V F (fun z=>quantumQ γ*Real.log ‖deriv F z‖) (reflectedDisk g)
  obtain ⟨hVW,hMap,hJV⟩ := real_window hF hd hImg
  have hd' := hd.mono hVW
  have hi' := hi.mono hVW
  have hF' : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ) := fun t ht=>⟨hJV (mem_image_of_mem _ ht),(hF t ht).2⟩
  have ha : ContinuousOn (fun z=>quantumQ γ*Real.log ‖deriv F z‖) (points V) :=
    continuousOn_const.mul ((hd'.deriv V.isOpen).continuousOn.norm.log fun z hz=>norm_ne_zero_iff.2
      (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd' hi' hz))
  have hp' := chart_patch hg' hd' hi' hMap ha
  have hpJ : CirclePatch h' (Complex.ofReal '' J) := fun K hK hKc=>hp' K (hK.trans hJV) hKc
  obtain ⟨ν',hν',hmap⟩ := length_chart_limit hg' (common_ordinary_raw hDc hg).2 hγ.1 hWin hν hJ hF' hd' hi' hMap hImg
  have hSel' := length_select hJ hpJ hν'
  obtain ⟨hO,f',G,hfm,hGm,hff,hfc,hGc,hfO,hGJ,hGF,hFG⟩ := real_chart hJ hF' hd' hi'
  have hff' : f'=ᵐ[ν'] f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν'.1] with t ht
    exact hff (not_not.1 ht)
  have hm' : ν'.map f'=ν.restrict (f '' J) := by rw [Measure.map_congr hff'];exact hmap
  have hD' : diffuseSupport (f '' J) ν := ⟨hD.1,fun B hB hBo hNe=>hD.2 B (hB.trans hImg) hBo hNe⟩
  have hDν' := diffuse_pullback hJ hO hfm hGm hfc hGc hfO hGJ hGF hFG hν'.1 hm' hD'
  rw [hSel']
  exact ⟨hpJ,hν',hDν',hmap⟩

end IGBlueprint.Lib.N76_1Assemble

#print axioms IGBlueprint.Lib.N76_1Assemble.empty_area
#print axioms IGBlueprint.Lib.N76_1Assemble.weighted_diffuse
#print axioms IGBlueprint.Lib.N76_1Assemble.area_all_charts
#print axioms IGBlueprint.Lib.N76_1Assemble.ae_area_clause
#print axioms IGBlueprint.Lib.N76_1Assemble.ae_length_clause
