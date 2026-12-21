import IGBlueprint.Lib.N76_1AreaChange

/-! The area measure on the same bounded-domain sample transports under
any allowed holomorphic chart, with the actual spatially variable
radius and uniformly vanishing scalar error. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory QuantumZipper
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1AreaCovariance
open N76_1CommonReadings N76_1ChartPatch N76_1ChartDensity N76_1AreaChange
open N76_1FreeWindowCore N76_1WindowRestrict
open QuantumZipper.E6

/-- The exact image-test limit for the actual changed area measure. -/
theorem image_test_limit {U V : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty)
    (hg : Common U g) {γ : ℝ} (hγ : 0<γ) {μ : Measure ℂ}
    (hW : HasWindowProperty volume (points U) γ (γ^2/2) (swC γ) (swC' γ)
      (fun z r=>quantumCircle g z (min r (coarseRad (points U) z))) μ)
    {F G : ℂ→ℂ} (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hO : IsOpen (F '' points V)) (hFU : F '' points V⊆points U)
    (hGc : ContinuousOn G (F '' points V)) (hGV : MapsTo G (F '' points V) (points V))
    (hGF : ∀ z∈points V,G (F z)=z) (hFG : ∀ y∈F '' points V,F (G y)=y)
    {v : ℂ→ℝ} (hv : ContinuousOn v (points U))
    {f : ℂ→ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (hSupp : tsupport f⊆F '' points V) :
    let g' := pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g
    Tendsto (fun ε=>∫ z,f (F z)∂localArea γ g' ε) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y,f y*Real.exp (γ*v y)∂μ)) := by
  let O := F '' points V
  let K := tsupport f
  let L := G '' K
  let a (z : ℂ) := v (F z)+quantumQ γ*Real.log ‖deriv F z‖
  let g' := pullAdd V F a g
  let u (y : ℂ) := ‖deriv F (G y)‖
  let W (ε : ℝ) (y : ℂ) := quantumCircle g' (G y) ε-v y-quantumQ γ*Real.log (u y)
  let Z (y : ℂ) (r : ℝ) := quantumCircle g y (min r (coarseRad (points U) y))
  let f' (y : ℂ) := f y*Real.exp (γ*v y)
  have hK : IsCompact K := hfs
  have hL : IsCompact L := hK.image_of_continuousOn (hGc.mono hSupp)
  have hLV : L⊆points V := image_subset_iff.2 (hGV.mono_left hSupp)
  have hFMap : MapsTo F (points V) (points U) := image_subset_iff.1 hFU
  have hDer : ContinuousOn (fun z=>‖deriv F z‖) (points V) := (hd.deriv V.isOpen).continuousOn.norm
  have hu : ContinuousOn u O := hDer.comp hGc hGV
  have hu0 (y : ℂ) (hy : y∈O) : 0<u y := norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi (hGV hy))
  have ha : ContinuousOn a (points V) :=
    (hv.comp hd.continuousOn hFMap).add (continuousOn_const.mul
      (hDer.log fun z hz=>norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)))
  have hPatch := chart_patch hg hd hi hFMap ha
  have hErr := chart_error hUc hg hL hLV hd hi hFMap ha
  have hf' : Continuous f' := N76_1.continuous_mul_of_tsupport U.isOpen hf
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hv)) (hSupp.trans hFU)
  have hSupp' : tsupport f'⊆K := tsupport_mul_subset_left
  have hfs' : HasCompactSupport f' := hK.of_isClosed_subset (isClosed_tsupport _) hSupp'
  by_cases hNe : K.Nonempty
  · obtain ⟨x₀,hx₀,hMin⟩ := hK.exists_isMinOn hNe (continuous_coarseRad (points U)).continuousOn
    have hmin : 0<coarseRad (points U) x₀ := coarseRad_pos U.isOpen hUc (hFU (hSupp hx₀))
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hu.mono hSupp)
    let C' := max C 1
    have hC' : 0<C' := zero_lt_one.trans_le (le_max_right _ _)
    have hClip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ y∈K,ε*u y≤coarseRad (points U) y := by
      filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin (div_pos hmin hC')] with ε hε hε' y hy
      have hUy := hu0 y (hSupp hy)
      have hBound : u y≤C' := (by simpa [Real.norm_eq_abs,abs_of_pos hUy] using hC y hy).trans (le_max_left _ _)
      exact le_trans (mul_le_mul_of_nonneg_left hBound hε.le) ((le_of_lt ((lt_div_iff₀ hC').1 hε')).trans (hMin hy))
    obtain ⟨δ,hδ,hCont,hGuard⟩ := hPatch L hLV hL
    have hWc : ∀ᶠ ε in 𝓝[>] (0:ℝ),ContinuousOn (W ε) (tsupport f') := by
      filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ] with ε hε he
      have hPair : MapsTo (fun y:ℂ=>(G y,ε)) (tsupport f') (L×ˢIoo 0 δ) :=
        fun y hy=>⟨mem_image_of_mem G (hSupp' hy),⟨hε,he⟩⟩
      exact ((hCont.comp ((hGc.mono (hSupp'.trans hSupp)).prodMk continuousOn_const) hPair).sub
        (hv.mono (hSupp'.trans (hSupp.trans hFU)))).sub
        (continuousOn_const.mul ((hu.mono (hSupp'.trans hSupp)).log fun y hy=>(hu0 y (hSupp (hSupp' hy))).ne'))
    have hWunif : ∀ η>0,∀ᶠ ε in 𝓝[>] (0:ℝ),∀ y∈tsupport f',|W ε y-Z y (ε*u y)|≤η := by
      intro η hη
      obtain ⟨δ',hδ',hE⟩ := hErr η hη
      filter_upwards [hClip,self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ'] with ε hCε he hε' y hy
      have hyK := hSupp' hy
      have hyO := hSupp hyK
      have hgy : G y∈L := mem_image_of_mem G hyK
      have hh := hE (G y) hgy ε ⟨he,hε'⟩
      rw [hFG y hyO] at hh
      change |quantumCircle g' (G y) ε-quantumCircle g y (ε*u y)-a (G y)|<η at hh
      unfold W Z
      rw [min_eq_left (hCε y hyK)]
      unfold a at hh
      rw [hFG y hyO] at hh
      have heq : quantumCircle g' (G y) ε-v y-quantumQ γ*Real.log (u y)-quantumCircle g y (ε*u y)=
        quantumCircle g' (G y) ε-quantumCircle g y (ε*u y)-(v y+quantumQ γ*Real.log ‖deriv F (G y)‖) := by unfold u;ring
      rw [heq]
      exact hh.le
    have hWr := window_restrict U.isOpen hO hFU hW
    have hLim := tendsto_varScale_perturb_of_hasWindowProperty hO hWr (tendsto_swC γ) (tendsto_swC' γ)
      hf' hfs' (hSupp'.trans hSupp) hu hu0 hWc hWunif
    rw [integral_restrict_supported (hSupp'.trans hSupp)] at hLim
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ] with ε he hε
    exact (area_change hγ hd hi hO hFU hGc hGV hGF hFG g' v hf hfs hSupp he
      (fun z hz=>(hGuard z hz ε ⟨he,hε⟩).1)).symm
  · have hz : ∀ y,f y=0 := fun y=>image_eq_zero_of_notMem_tsupport (fun hy=>hNe ⟨y,hy⟩)
    simp [hz]

/-- Exact changed vague limit with its correct original-field weighted
pushforward; this is independent of the later dyadic choice. -/
theorem area_chart_limit {U V : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty)
    (hg : Common U g) {γ : ℝ} (hγ : 0<γ) {μ : Measure ℂ}
    (hW : HasWindowProperty volume (points U) γ (γ^2/2) (swC γ) (swC' γ)
      (fun z r=>quantumCircle g z (min r (coarseRad (points U) z))) μ)
    (hμ : AreaLimit γ g μ) {F : ℂ→ℂ} (hd : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hFU : F '' points V⊆points U) {v : ℂ→ℝ} (hv : ContinuousOn v (points U)) :
    let g' := pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g
    ∃ ν,AreaLimit γ g' ν ∧ ν.map F=(weight μ (fun z=>Real.exp (γ*v z))).restrict (F '' points V) := by
  obtain ⟨hO,F',G,hFm,hGm,hFF,hFc,hGc,hFW,hGV,hGF,hFG⟩ := N76_1.chart V.isOpen hd hi
  have hGF' (z : ℂ) (hz : z∈points V) : G (F z)=z := by rw [←hFF hz,hGF z hz]
  have hFG' (y : ℂ) (hy : y∈F '' points V) : F (G y)=y := by rw [←hFF (hGV hy),hFG y hy]
  let g' := pullAdd V F (fun z=>v (F z)+quantumQ γ*Real.log ‖deriv F z‖) g
  apply N76_1.coord_holo U.isOpen V.isOpen hd hi hFU hμ (v:=fun z=>γ*v z)
    (continuousOn_const.mul hv) (m':=localArea γ g')
    (self_mem_nhdsWithin.mono fun ε hε=>area_supported γ g' hε)
  intro f hf hfs hSupp
  have hLimit := image_test_limit hUc hg hγ hW hd hi hO hFU hGc hGV hGF' hFG' hv hf hfs hSupp
  have hf' : Continuous (fun y=>f y*Real.exp (γ*v y)) := N76_1.continuous_mul_of_tsupport U.isOpen hf
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hv)) (hSupp.trans hFU)
  have hK : tsupport (fun y=>f y*Real.exp (γ*v y))⊆tsupport f := tsupport_mul_subset_left
  have hfs' : HasCompactSupport (fun y=>f y*Real.exp (γ*v y)) := hfs.of_isClosed_subset (isClosed_tsupport _) hK
  simpa only [sub_self] using hLimit.sub (hμ.2.2 _ hf' hfs' (hK.trans (hSupp.trans hFU)))

end IGBlueprint.Lib.N76_1AreaCovariance

#print axioms IGBlueprint.Lib.N76_1AreaCovariance.image_test_limit
#print axioms IGBlueprint.Lib.N76_1AreaCovariance.area_chart_limit
