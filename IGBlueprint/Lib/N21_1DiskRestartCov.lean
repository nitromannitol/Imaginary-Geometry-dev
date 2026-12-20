import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1DiskVCovLimit
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito

/-- For positive shifted clocks the exact Poisson-test sewing also
holds for the certified integrands clipped at their own lifetimes. -/
theorem diskIntegrand_rest_eq {r : Radial} (hc : Continuous r.W) {N : ℕ}
    (hg : radialValidityEvent N r) {s : ℝ≥0} (hs : (s:ℝ≥0∞)<r.life)
    (hgr : radialValidityEvent N (r.rest s)) {φ ψ : DiskTest}
    (hP : ∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ)
    {u : ℝ} (hu : 0<u) : diskIntegrand N id ψ r ((s:ℝ)+u)=diskIntegrand N id φ (r.rest s) u := by
  have he : ENNReal.ofReal ((s:ℝ)+u)<r.life ↔ ENNReal.ofReal u<(r.rest s).life := by
    change _ ↔ ENNReal.ofReal u<r.life-(s:ℝ≥0∞)
    rw [lt_tsub_iff_left]
    have he' : ENNReal.ofReal ((s:ℝ)+u)=(s:ℝ≥0∞)+ENNReal.ofReal u := by
      exact (ENNReal.ofReal_add s.2 hu.le).trans (congrArg (fun x : ℝ≥0∞ => x+ENNReal.ofReal u) (show ENNReal.ofReal (s:ℝ)=(s:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal))
    exact Iff.of_eq (congrArg (fun v : ℝ≥0∞ => v<r.life) he')
  by_cases h : ENNReal.ofReal u<(r.rest s).life
  · have hc' : Continuous (r.rest s).W := hc.comp (continuous_const.add continuous_id)
    have h1 := diskIntegrand_eq (X := id) (ω := r) hc hg (he.2 h) ψ
    have h2 := diskIntegrand_eq (X := id) (ω := r.rest s) hc' hgr h φ
    rw [h1,h2]
    change against (r.poisson ((s:ℝ)+u).toNNReal) ψ=against ((r.rest s).poisson u.toNNReal) φ
    have htime : ((s:ℝ)+u).toNNReal=s+u.toNNReal := by
      exact (Real.toNNReal_add s.2 hu.le).trans (congrArg (fun x : ℝ≥0 => x+u.toNNReal) (show (s:ℝ).toNNReal=s from Real.toNNReal_coe))
    exact (congrArg (fun t => against (r.poisson t) ψ) htime).trans (hP u.toNNReal)
  · simp only [diskIntegrand,id_eq,if_neg (show ¬(radialValidityEvent N r ∧ ENNReal.ofReal ((s:ℝ)+u)<r.life) from fun hh => h (he.1 hh.2)),
      if_neg (show ¬(radialValidityEvent N (r.rest s) ∧ ENNReal.ofReal u<(r.rest s).life) from fun hh => h hh.2)]

/-- The terminal covariance is its initial variance minus the complete
half-line integrand energy. -/
theorem diskVCov_life_eq_energy {r : Radial} (N : ℕ) (φ : DiskTest) :
    diskVCov N id Radial.life φ φ r=greenCov D φ φ-∫ u in Ioi (0:ℝ),diskIntegrand N id φ r u^2 := by
  unfold diskVCov
  congr 1
  simp only [pow_two]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet inter_subset_right
  exact ae_of_all _ fun u hu => by
    have hn : ¬ENNReal.ofReal u<r.life := fun h => hu.2 ⟨h,hu.1⟩
    simp [diskIntegrand,hn]

/-- Terminal covariance in a recharted test agrees exactly with the
continuation terminal covariance. -/
theorem diskVCov_rest_eq {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) {N : ℕ}
    (hg : radialValidityEvent N r) {s : ℝ≥0} (hs : (s:ℝ≥0∞)<r.life)
    (hgr : radialValidityEvent N (r.rest s)) {φ ψ : DiskTest} (hS : tsupport ψ⊆r.dom s)
    (hP : ∀ t : ℝ≥0,against (r.poisson (s+t)) ψ=against ((r.rest s).poisson t) φ)
    (hCov : greenCov (r.dom s) ψ ψ=greenCov D φ φ)
    (hInt : MemLp (diskIntegrand N id ψ r) 2 (volume.restrict (Ioi 0))) :
    diskVCov N id Radial.life ψ ψ r=diskVCov N id Radial.life φ φ (r.rest s) := by
  let f (u : ℝ) := diskIntegrand N id ψ r u^2
  let g (u : ℝ) := diskIntegrand N id φ (r.rest s) u^2
  have hfi : IntegrableOn f (Ioi 0) := hInt.integrable_sq
  have hcut := diskVCov_eq_greenCov (X := id) hc hg (fun _ => (s:ℝ≥0∞)) hs ψ ψ
  have hv := radialValidityEvent_valid hc hg
  have hsub : r.dom s⊆r.residual s := by
    change radialDomain r.W s⊆D\r.trace s
    rw [(hv.2 s hs).2.2.2.2.2]
    exact connectedComponentIn_subset _ _
  have hG : greenCov (r.residual s) ψ ψ=greenCov D φ φ :=
    (InteractingSLE.Theorem14.GW3Joint.zeroGFFTestCov_eq_of_split
      (RadGen.isOpen_radialDomain (IGBlueprint.Lib.RadSew.contW hc.1 s)) (radial_residual_open hv hs).2.1 hsub hS hS).trans hCov
  have hpre : greenCov D ψ ψ-(∫ u in Ioc (0:ℝ) s,f u)=greenCov D φ φ := by
    rw [integral_Ioc_eq_integral_Ioo]
    have he : below (fun _ : Radial => (s:ℝ≥0∞)) r∩Ioi 0=Ioo (0:ℝ) s := by
      ext u
      simp only [below,mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
      by_cases h : 0<u
      · rw [ENNReal.ofReal_lt_iff_lt_toReal h.le ENNReal.coe_ne_top,ENNReal.coe_toReal]
        tauto
      · simp [h]
    unfold diskVCov at hcut
    rw [he,ENNReal.toNNReal_coe] at hcut
    change _ = greenCov (r.residual s) ψ ψ at hcut
    rw [hG] at hcut
    simpa only [f,pow_two] using hcut
  have htail : (∫ u in Ioi (s:ℝ),f u)=∫ u in Ioi (0:ℝ),g u := by
    have hpres : MeasurePreserving (fun u : ℝ => (s:ℝ)+u) volume volume := measurePreserving_add_left (volume : Measure ℝ) (s:ℝ)
    have hme : MeasurableEmbedding (fun u : ℝ => (s:ℝ)+u) := (Homeomorph.addLeft (s:ℝ)).measurableEmbedding
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,← hpres.integral_comp hme]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      by_cases hu : 0<u
      · simp only [Function.comp_apply,indicator_of_mem (show (s:ℝ)+u∈Ioi (s:ℝ) by simp [hu]),indicator_of_mem (show u∈Ioi (0:ℝ) from hu)]
        exact congrArg (fun x : ℝ => x^2) (diskIntegrand_rest_eq hc.1 hg hs hgr hP hu)
      · simp [indicator_of_notMem (show (s:ℝ)+u∉Ioi (s:ℝ) by simpa using hu),indicator_of_notMem (show u∉Ioi (0:ℝ) from hu)]
  rw [diskVCov_life_eq_energy,diskVCov_life_eq_energy]
  change greenCov D ψ ψ-(∫ u in Ioi (0:ℝ),f u)=greenCov D φ φ-∫ u in Ioi (0:ℝ),g u
  have hU : Ioc (0:ℝ) s∪Ioi (s:ℝ)=Ioi 0 := Ioc_union_Ioi_eq_Ioi s.2
  have hdis : Disjoint (Ioc (0:ℝ) (s:ℝ)) (Ioi (s:ℝ)) := Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hsplit : (∫ u in Ioi (0:ℝ),f u)=(∫ u in Ioc (0:ℝ) (s:ℝ),f u)+∫ u in Ioi (s:ℝ),f u := by
    calc _ = ∫ u in Ioc (0:ℝ) (s:ℝ)∪Ioi (s:ℝ),f u := congrArg (fun U : Set ℝ => ∫ u in U,f u) hU.symm
      _ = _ := setIntegral_union hdis measurableSet_Ioi (hfi.mono_set (fun _ hu => hu.1)) (hfi.mono_set (Ioi_subset_Ioi s.2))
  rw [hsplit,htail]
  linarith

end IGBlueprint.Lib.N21_1Pair
