import IGBlueprint.Lib.N21_1DiskBracketExtend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew IGBlueprint.Lib.SW

/-- The restarted-window covariance bracket for arbitrary ambient disk
tests, including points swallowed earlier or during this window. -/
theorem window_sewn_green {r : Radial} (hc : Continuous r.W) (hv : r.valid) {s t : ℝ≥0}
    (hs : (s:ℝ≥0∞)<r.life) (hst : ((s+t:ℝ≥0):ℝ≥0∞)<r.life) (hvr : (r.rest s).valid)
    {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow (r.rest s).W T θ A C u)
    (hc0 : chordDriver A C θ (r.rest s).W u T 0=0) {η : ℝ → ℂ}
    (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ (r.rest s).W u T) (u T) η)
    (hηc : ContinuousOn η (Icc 0 (u T))) (ht : (t:ℝ)<T) (φ ψ : DiskTest) :
    IntervalIntegrable (fun v : ℝ => against (r.poisson (s+v.toNNReal)) φ * against (r.poisson (s+v.toNNReal)) ψ) volume 0 t ∧
      ∫ v in (0:ℝ)..t,against (r.poisson (s+v.toNNReal)) φ*against (r.poisson (s+v.toNNReal)) ψ =
        greenCov (r.residual s) φ ψ-greenCov (r.residual (s+t)) φ ψ := by
  have ht0 : (0:ℝ)≤(t:ℝ) := t.2
  have ht' : (t:ℝ≥0∞)<(r.rest s).life := by
    change (t:ℝ≥0∞)<r.life-(s:ℝ≥0∞)
    rw [lt_tsub_iff_left,← ENNReal.coe_add];exact hst
  let U : Window := ⟨r.dom s,RadGen.isOpen_radialDomain (contW hc s)⟩
  let O := r.inv s '' (r.rest s).residual t
  have hU : (U:Set ℂ)⊆D := fun _ h => radialDomain_subset_D h
  have hOsub : O⊆U := image_subset_iff.2 fun _ h => (RadGen.bijOn_radialInv (contW hc s)).mapsTo h.1
  have hO : IsOpen O := RadGen.isOpen_image_radialInv (contW hc s) (radial_residual_open hvr ht').1 (sdiff_subset : (r.rest s).residual t⊆D)
  obtain ⟨K,hKm,hK0,hKz,hKe⟩ := window_sewn_poisson_borel hc hw
  let μ := volume.restrict (Icc 0 (t:ℝ))
  have hP (v : ℝ) (hv : v∈Icc 0 (t:ℝ)) : (fun z => K (v,z))=r.poisson (s+v.toNNReal) :=
    funext (hKe v ⟨hv.1,hv.2.trans ht.le⟩)
  have hEq (f g : DiskTest) (v : ℝ) (hv : v∈Icc 0 (t:ℝ)) :
      against (fun z => K (v,z)) f*against (fun z => K (v,z)) g=
      against (r.poisson (s+v.toNNReal)) f*against (r.poisson (s+v.toNNReal)) g := by rw [hP v hv]
  have hSupported (f g : DiskTest) (hf : tsupport f⊆U) (hg : tsupport g⊆U) :
      Integrable (fun v => against (fun z => K (v,z)) f*against (fun z => K (v,z)) g) μ ∧
      ∫ v,against (fun z => K (v,z)) f*against (fun z => K (v,z)) g ∂μ=greenCov (U:Set ℂ) f g-greenCov O f g := by
    have h := window_sewn_green_supported hc hv hs hst hvr hw hc0 hη hηc ht f g hf hg
    refine ⟨((intervalIntegrable_iff_integrableOn_Icc_of_le ht0).1 h.1).congr_fun (fun v hv => (hEq f g v hv).symm) measurableSet_Icc,?_⟩
    change ∫ v in Icc 0 (t:ℝ),against (fun z => K (v,z)) f*against (fun z => K (v,z)) g = _
    rw [setIntegral_congr_fun measurableSet_Icc (hEq f g),integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht0,h.2]
    exact radial_covariance_sew hc hv hs hst hvr f g
  have hFinite (f : DiskTest) (hf : tsupport f⊆U) (hf0 : ∀ z,0≤f z) :
      ∫⁻ v,(∫⁻ z,ENNReal.ofReal (K (v,z)*f z))^2 ∂μ<⊤ := by
    refine lt_of_eq_of_lt ?_ (window_sewn_lintegral_square_lt_top hc hw hc0 hη hηc ht f hf hf0)
    apply setLIntegral_congr_fun measurableSet_Icc
    intro v hv
    simp only [hKe v ⟨hv.1,hv.2.trans ht.le⟩]
  have h := disk_bracket_extend hU hO hOsub μ K hKm hK0 hKz hSupported hFinite φ ψ
  have hi : IntegrableOn (fun v => against (fun z => K (v,z)) φ*against (fun z => K (v,z)) ψ) (Icc 0 (t:ℝ)) := h.1
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht0).2 (hi.congr_fun (hEq φ ψ) measurableSet_Icc),?_⟩
  rw [intervalIntegral.integral_of_le ht0,← integral_Icc_eq_integral_Ioc,
    ← setIntegral_congr_fun measurableSet_Icc (hEq φ ψ),h.2]
  exact (radial_covariance_sew hc hv hs hst hvr φ ψ).symm

end IGBlueprint.Lib.N21_1Pair
