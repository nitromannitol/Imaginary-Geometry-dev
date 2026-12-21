import IGBlueprint.Lib.N4_1PassiveRead
import InteractingSLE.Foundations.Loewner.ConformalImage

/-! The adapted passive read equals the real uncentered Loewner
flow at a surviving anchor. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

theorem passiveRead_eq_gmap {W : ℝ → ℝ} (hW : Continuous W) {a : ℝ} {T : ℝ≥0}
    {u : ℝ → ℂ} (hu : IsForwardSol W (a : ℂ) T u) :
    passiveRead a (fun t => W t) T = (gmap W T a).re := by
  have hWeq : ∀ r ∈ Icc 0 (T : ℝ), (fun s : ℝ => W s.toNNReal) r = W r := fun r hr => by
    change W (r.toNNReal : ℝ) = W r
    rw [Real.coe_toNNReal _ hr.1]
  let step := ZhanGT4.stepC
  have hlim : Tendsto (fun n : ℕ => (a : ℂ) + step n * I) atTop (𝓝[H] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [step,zero_mul,add_zero] using (ZhanGT4.tendsto_stepC.mul_const I).const_add (a : ℂ)
    · change 0 < ((a : ℂ) + step n * I).im
      simp only [step,add_im,ofReal_im,mul_im,ZhanGT4.stepC,ofReal_re,I_im,mul_one,I_re,mul_zero,add_zero,zero_add]
      positivity
  have ht := (tendsto_fwdMap_of_isForwardSol hW T.coe_nonneg hu).comp hlim
  have hre := (continuous_re.tendsto _).comp ht
  have hread : Tendsto (fun n : ℕ => (fwdMap (fun s : ℝ => W s.toNNReal) T ((a : ℂ)+step n*I)).re) atTop (𝓝 (u T).re) :=
    hre.congr' (Eventually.of_forall fun n => by
      change (fwdMap W T ((a : ℂ)+step n*I)).re = (fwdMap (fun s : ℝ => W s.toNNReal) T ((a : ℂ)+step n*I)).re
      rw [InteractingSLE.fwdMap_eq_of_eqOn T.coe_nonneg hWeq])
  unfold passiveRead
  rw [hread.limUnder_eq]
  rw [gmap,fwdMap_eq_of_isForwardSol hW hu ⟨T.coe_nonneg,le_rfl⟩,add_re,ofReal_re,add_comm]

theorem pullData_eq_anchor_gmap {W : ℝ → ℝ} (hW : Continuous W) {a : ℝ} {vk : ℝ≥0 → ℝ}
    {T : ℝ≥0} {S : ℝ≥0∞} (hP : PullData (fun t => W t) vk a S) (hTS : (T : ℝ≥0∞) < S)
    {u : ℝ → ℂ} (hu : IsForwardSol W (a : ℂ) T u) :
    (vk T : ℂ) = gmap W T a := by
  have he := (passiveRead_eq_of_pullData hP (hW.comp NNReal.continuous_coe) hTS).symm.trans (passiveRead_eq_gmap hW hu)
  apply Complex.ext
  · simpa using he
  · rw [ofReal_im,gmap,add_im,ofReal_im,add_zero,fwdMap_eq_of_isForwardSol hW hu ⟨T.coe_nonneg,le_rfl⟩,
      im_eq_zero_of_isForwardSol_real hW hu ⟨T.coe_nonneg,le_rfl⟩]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.passiveRead_eq_gmap
#print axioms IGBlueprint.Lib.N4_1.pullData_eq_anchor_gmap
