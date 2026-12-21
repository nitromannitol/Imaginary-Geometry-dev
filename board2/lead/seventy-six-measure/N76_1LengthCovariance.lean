import IGBlueprint.Lib.N76_1LengthChange
import IGBlueprint.Lib.N76_1ReflectionCommon

/-! Every allowed real analytic chart on the same reflected disk sample
has the variable-scale limit of the original frozen length measure. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory QuantumZipper
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N76_1LengthCovariance
open N76_1LengthActualWindow N76_1LengthChange N76_1RealChart N76_1FreeTransferLength
open N76_1FreeWindowCore N76_1WindowRestrict N76_1ChartPatch N76_1CommonReadings N76_1CirclePatch
open QuantumZipper.E6

/-- Test convergence on the image of the chosen real chart. The scale
comparison is pointwise in the same original sample and uniform on
compact subsets of the real interval. -/
theorem length_image_test {g : Fld dWin} (hg : Common dWin (reflectedDisk g))
    (hraw : ∀ z r,(z,r)∈circleDomain dWin→
      Tendsto (fun n=>g (circleTest (U:=dWin) z r n)) atTop (𝓝 (quantumCircle g z r)))
    {γ : ℝ} (hγ : 0<γ) {ν : Measure ℝ}
    (hW : HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/Real.sqrt 2)) (swC' (γ/Real.sqrt 2))
      (fun x r=>Real.sqrt 2*quantumCircle g (x:ℂ) (min r (coarseRad unitI x))) ν)
    {J : Set ℝ} (hJ : IsOpen J) {f G : ℝ→ℝ} {F : ℂ→ℂ} {V : Window}
    (hF : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hMap : MapsTo F (points V) (points dWin))
    (hO : IsOpen (f '' J)) (hI : f '' J⊆unitI)
    (hGc : ContinuousOn G (f '' J)) (hGJ : MapsTo G (f '' J) J)
    (hGF : ∀ t∈J,G (f t)=t) (hFG : ∀ y∈f '' J,f (G y)=y)
    {p : ℝ→ℝ} (hp : Continuous p) (hpc : HasCompactSupport p) (hSupp : tsupport p⊆f '' J) :
    let g' := pullAdd V F (fun z=>quantumQ γ*Real.log ‖deriv F z‖) (reflectedDisk g)
    Tendsto (fun ε=>∫ t,p (f t)∂localLength γ J g' ε) (𝓝[>] (0:ℝ)) (𝓝 (∫ y,p y∂ν)) := by
  let O := f '' J
  let K := tsupport p
  let L := Complex.ofReal '' (G '' K)
  let a (z:ℂ) := quantumQ γ*Real.log ‖deriv F z‖
  let g' := pullAdd V F a (reflectedDisk g)
  let u (y:ℝ) := ‖deriv F (G y:ℂ)‖
  let W (ε:ℝ) (y:ℝ) := quantumCircle g' (G y:ℂ) ε-quantumQ γ*Real.log (u y)
  let Z (y:ℝ) (r:ℝ) := Real.sqrt 2*quantumCircle g (y:ℂ) (min r (coarseRad unitI y))
  have hL : IsCompact L := (hpc.image_of_continuousOn (hGc.mono hSupp)).image Complex.continuous_ofReal
  have hLV : L⊆points V := by
    rintro _ ⟨t,⟨y,hy,rfl⟩,rfl⟩
    exact (hF _ (hGJ (hSupp hy))).1
  have hDer : ContinuousOn (fun z=>‖deriv F z‖) (points V) := (hd.deriv V.isOpen).continuousOn.norm
  have hSrc : MapsTo (fun y:ℝ=>(G y:ℂ)) O (points V) := fun y hy=>(hF _ (hGJ hy)).1
  have hu : ContinuousOn u O := hDer.comp (Complex.continuous_ofReal.comp_continuousOn hGc) hSrc
  have hu0 (y:ℝ) (hy:y∈O) : 0<u y := norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi (hSrc hy))
  have ha : ContinuousOn a (points V) := continuousOn_const.mul (hDer.log fun z hz=>
    norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz))
  have hDc : (points dWin)ᶜ.Nonempty := by rw [N21_1Pair.points_diskWin];exact ⟨1,by simp [D]⟩
  have hPatch := chart_patch hg hd hi hMap ha
  have hErr := chart_error hDc hg hL hLV hd hi hMap ha
  by_cases hNe : K.Nonempty
  · obtain ⟨x₀,hx₀,hMin⟩ := hpc.exists_isMinOn hNe (continuous_coarseRad unitI).continuousOn
    have hmin : 0<coarseRad unitI x₀ := coarseRad_pos isOpen_unitI compl_nonempty_unitI (hI (hSupp hx₀))
    obtain ⟨C,hC⟩ := hpc.exists_bound_of_continuousOn (hu.mono hSupp)
    let C' := max C 1
    have hC' : 0<C' := zero_lt_one.trans_le (le_max_right _ _)
    have hClip : ∀ᶠ ε in 𝓝[>] (0:ℝ),∀ y∈K,ε*u y≤coarseRad unitI y := by
      filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin (div_pos hmin hC')] with ε hε hε' y hy
      have hUy := hu0 y (hSupp hy)
      have hBound : u y≤C' := (by simpa [Real.norm_eq_abs,abs_of_pos hUy] using hC y hy).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_left hBound hε.le).trans ((le_of_lt ((lt_div_iff₀ hC').1 hε')).trans (hMin hy))
    obtain ⟨δ,hδ,hCont,hGuard⟩ := hPatch L hLV hL
    have hWc : ∀ᶠ ε in 𝓝[>] (0:ℝ),ContinuousOn (W ε) K := by
      filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ] with ε hε he
      have hPair : MapsTo (fun y:ℝ=>((G y:ℂ),ε)) K (L×ˢIoo 0 δ) :=
        fun y hy=>⟨mem_image_of_mem _ (mem_image_of_mem G hy),⟨hε,he⟩⟩
      exact (hCont.comp ((Complex.continuous_ofReal.comp_continuousOn (hGc.mono hSupp)).prodMk continuousOn_const) hPair).sub
        (continuousOn_const.mul ((hu.mono hSupp).log fun y hy=>(hu0 y (hSupp hy)).ne'))
    have hWunif : ∀ η>0,∀ᶠ ε in 𝓝[>] (0:ℝ),∀ y∈K,|W ε y-Z y (ε*u y)|≤η := by
      intro η hη
      obtain ⟨δ',hδ',hE⟩ := hErr η hη
      filter_upwards [hClip,self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ'] with ε hCε he hε' y hy
      have hyO := hSupp hy
      have hgy : (G y:ℂ)∈L := mem_image_of_mem _ (mem_image_of_mem G hy)
      have hh := hE (G y:ℂ) hgy ε ⟨he,hε'⟩
      rw [(hF _ (hGJ hyO)).2,hFG y hyO] at hh
      unfold W Z
      unfold a at hh
      rw [min_eq_left (hCε y hy),←reflected_small_read g hraw (hI hyO) (mul_pos he (hu0 y hyO)) (hCε y hy)]
      have heq : quantumCircle g' (G y:ℂ) ε-quantumQ γ*Real.log (u y)-quantumCircle (reflectedDisk g) (y:ℂ) (ε*u y)=
        quantumCircle g' (G y:ℂ) ε-quantumCircle (reflectedDisk g) (y:ℂ) (ε*u y)-quantumQ γ*Real.log ‖deriv F (G y:ℂ)‖ := by unfold u;ring
      rw [heq]
      exact hh.le
    have hWr := window_restrict isOpen_unitI hO hI hW
    have hLim := tendsto_varScale_perturb_of_hasWindowProperty hO hWr (tendsto_swC (γ/Real.sqrt 2)) (tendsto_swC' (γ/Real.sqrt 2))
      hp hpc hSupp hu hu0 hWc hWunif
    rw [integral_restrict_supported hSupp] at hLim
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,Iio_mem_nhdsWithin hδ] with ε he hε
    exact (length_change hγ hJ hF hd hi hGc hGJ hGF hFG g' hp hpc hSupp he
      (fun t ht=>(hGuard (t:ℂ) (mem_image_of_mem _ ht) ε ⟨he,hε⟩).1)).symm
  · have hz : ∀ y,p y=0 := fun y=>image_eq_zero_of_notMem_tsupport (fun hy=>hNe ⟨y,hy⟩)
    simp [hz]

/-- Full vague limit of the changed length approximants and the exact
pushforward identity, including the canonical Borel extension outside
the allowed real chart. -/
theorem length_chart_limit {g : Fld dWin} (hg : Common dWin (reflectedDisk g))
    (hraw : ∀ z r,(z,r)∈circleDomain dWin→
      Tendsto (fun n=>g (circleTest (U:=dWin) z r n)) atTop (𝓝 (quantumCircle g z r)))
    {γ : ℝ} (hγ : 0<γ) {ν : Measure ℝ}
    (hW : HasWindowProperty volume unitI (γ/2) (γ^2/4) (swC (γ/Real.sqrt 2)) (swC' (γ/Real.sqrt 2))
      (fun x r=>Real.sqrt 2*quantumCircle g (x:ℂ) (min r (coarseRad unitI x))) ν)
    (hν : LengthLimit γ unitI (reflectedDisk g) ν)
    {J : Set ℝ} (hJ : IsOpen J) {f : ℝ→ℝ} {F : ℂ→ℂ} {V : Window}
    (hF : ∀ t∈J,(t:ℂ)∈points V ∧ F (t:ℂ)=(f t:ℂ))
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hMap : MapsTo F (points V) (points dWin)) (hI : f '' J⊆unitI) :
    let g' := pullAdd V F (fun z=>quantumQ γ*Real.log ‖deriv F z‖) (reflectedDisk g)
    ∃ ν',LengthLimit γ J g' ν' ∧ ν'.map f=ν.restrict (f '' J) := by
  obtain ⟨hO,f',G,hfm,hGm,hff,hfc,hGc,hfO,hGJ,hGF,hFG⟩ := real_chart hJ hF hd hi
  have hGF' (t:ℝ) (ht:t∈J) : G (f t)=t := by rw [←hff ht,hGF t ht]
  have hFG' (y:ℝ) (hy:y∈f '' J) : f (G y)=y := by rw [←hff (hGJ hy),hFG y hy]
  let g' := pullAdd V F (fun z=>quantumQ γ*Real.log ‖deriv F z‖) (reflectedDisk g)
  have hS : ∀ᶠ ε in 𝓝[>] (0:ℝ),localLength γ J g' ε Jᶜ=0 :=
    Eventually.of_forall fun ε=>length_supported γ J hJ g' ε
  obtain ⟨ν',hν',hmap⟩ := N76_1.coord_rule isOpen_unitI hJ hO hI hfm hGm hfc hGc hfO hGJ hGF hFG
    hν (v:=fun _=>0) measurable_const continuousOn_const hS (fun p hp hpc hSupp=>by
      have hL := length_image_test hg hraw hγ hW hJ hF hd hi hMap hO hI hGc hGJ hGF' hFG' hp hpc hSupp
      have he : ∀ ε,(∫ y,p y∂(localLength γ J g' ε).map f')=∫ t,p (f t)∂localLength γ J g' ε := by
        intro ε
        rw [integral_map hfm.aemeasurable hp.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (length_supported γ J hJ g' ε)] with t ht
        rw [hff (not_not.1 ht)]
      simp_rw [he,Real.exp_zero,mul_one]
      simpa only [sub_self] using hL.sub (hν.2.2 p hp hpc (hSupp.trans hI)))
  have hEq : f'=ᵐ[ν'] f := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν'.1] with t ht
    exact hff (not_not.1 ht)
  refine ⟨ν',hν',?_⟩
  rw [←Measure.map_congr hEq,hmap]
  simp [weight]

end IGBlueprint.Lib.N76_1LengthCovariance

#print axioms IGBlueprint.Lib.N76_1LengthCovariance.length_image_test
#print axioms IGBlueprint.Lib.N76_1LengthCovariance.length_chart_limit
