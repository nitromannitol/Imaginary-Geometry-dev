import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N21_1DiskForwardStep
import IGBlueprint.Lib.N21_1DiskDyadStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (dyad exists_dyad_btwn)
open IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N21_3 (norm_diskSol_le radialMap_toNNReal continuousOn_radialMap2)

theorem exists_nnreal_dyad_btwn {s t : ℝ≥0} (h : s<t) : ∃ j k : ℕ,s<dyad j k ∧ dyad j k<t := by
  obtain ⟨j,k,hs,ht⟩ := exists_dyad_btwn (ζ := (t:ℝ≥0∞)) (by exact_mod_cast h)
  exact ⟨j,k,hs,by exact_mod_cast ht⟩

/-- Failure of one of the compact survivor bounds at a sampled clock. -/
def diskPointBad (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (z : ℂ) (ρ n : ℝ) (t : ℝ≥0) : Prop :=
  r.life≤(t:ℝ≥0∞) ∨ z∉r.dom t ∨ ρ<‖r.g t z‖ ∨ n < |B t| ∨ n<∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖

def diskPointStop (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (z : ℂ) (ρ n : ℝ) (T : ℝ≥0) : ℝ≥0 :=
  diskDyadStop T (diskPointBad a q b r B z ρ n)

/-- The stopped time has a surviving image within the compact disk and
lies through the true lifetime. -/
theorem diskPointStop_survives {q b : ℝ} (a : CircleWord) (r : Radial) (B : Angle)
    (hc : Continuous r.W) {z : ℂ} {ρ n : ℝ} (hz : z∈D) (hρ : ρ<1) (hzn : ‖z‖≤ρ) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    (σ:ℝ≥0∞)≤r.life ∧ z∈r.dom σ ∧ ‖r.g σ z‖≤ρ := by
  let σ := diskPointStop a q b r B z ρ n T
  have hGood (j k : ℕ) (h : dyad j k<σ) : ¬diskPointBad a q b r B z ρ n (dyad j k) :=
    diskDyadStop_good_before _ _ j k h
  have hLife : (σ:ℝ≥0∞)≤r.life := by
    by_contra! hn
    have hfin : r.life≠∞ := ne_top_of_lt hn
    have hlt : r.life.toNNReal<σ := by exact_mod_cast (show (r.life.toNNReal:ℝ≥0∞)<(σ:ℝ≥0∞) by rwa [ENNReal.coe_toNNReal hfin])
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hlt
    apply hGood j k h2
    exact Or.inl (by rw [← ENNReal.coe_toNNReal hfin]; exact_mod_cast h1.le)
  have hBefore (s : ℝ≥0) (hs : s<σ) : z∈r.dom s ∧ ‖r.g s z‖≤ρ := by
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hs
    have h := hGood j k h2
    unfold diskPointBad at h
    have hz' : z∈r.dom (dyad j k) := Classical.not_not.1 (fun hh => h (Or.inr (Or.inl hh)))
    have hn : ‖r.g (dyad j k) z‖≤ρ := le_of_not_gt (fun hh => h (Or.inr (Or.inr (Or.inl hh))))
    have hz'' := radial_dom_subset_before h1.le hz'
    obtain ⟨y,hy⟩ := hz'
    have hy1 := radialMap_toNNReal hy (u := (s:ℝ)) ⟨s.2,by exact_mod_cast h1.le⟩
    have hy2 := radialMap_eq hy
    refine ⟨hz'',?_⟩
    change ‖radialMap r.W s z‖≤ρ
    have hey : radialMap r.W s z=y (s:ℝ) := by simpa only [Real.toNNReal_coe] using hy1
    rw [hey]
    exact (norm_diskSol_le hy ⟨s.2,by exact_mod_cast h1.le⟩).trans (hy2 ▸ hn)
  have hzσ : z∈r.dom σ := radialDomain_of_bounded_before hc hz hρ hBefore
  refine ⟨hLife,hzσ,?_⟩
  change ‖r.g σ z‖≤ρ
  by_cases hσ : σ=0
  · rw [hσ] at hzσ ⊢
    have h0 := radial_image_eq_integral hc hzσ
    simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at h0
    rwa [h0]
  · have hW := contW hc σ
    have hcont : ContinuousOn (fun s : ℝ≥0 => ‖r.g s z‖) (Icc 0 σ) := by
      apply continuous_norm.comp_continuousOn
      have hg : ContinuousOn (fun u : ℝ => r.g u.toNNReal z) (Icc 0 (σ:ℝ)) :=
        (continuousOn_radialMap2 (RadGen.isOpen_radialDomain hW) (RadGen.continuousOn_radialMap hW)).comp
          (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hzσ⟩)
      have hm : MapsTo (fun s : ℝ≥0 => (s:ℝ)) (Icc 0 σ) (Icc 0 (σ:ℝ)) := fun s hs => ⟨s.2,by exact_mod_cast hs.2⟩
      have h := hg.comp NNReal.continuous_coe.continuousOn hm
      simpa only [Function.comp_def,Real.toNNReal_coe] using h
    have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)]; exact right_mem_Icc.2 zero_le
    exact ContinuousWithinAt.closure_le hm ((hcont σ (right_mem_Icc.2 zero_le)).mono Ico_subset_Icc_self) continuousWithinAt_const (fun s (hs : s∈Ico 0 σ) => (hBefore s hs.2).2)

end IGBlueprint.Lib.N21_1Pair
