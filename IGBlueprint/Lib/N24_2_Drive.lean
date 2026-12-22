import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N24_2_Prefix
import IGBlueprint.Lib.N24_1Assembly
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem drive {W V : Angle} (hc : Continuous W) (hd : Continuous V)
    (h0 : W 0 = V 0) {T : ℝ≥0}
    (hs : ∀ t ≤ T, diskGenerated W t) (ht : ∀ t ≤ T, diskGenerated V t)
    (he : ∀ t ≤ T, EqOn (radialInv W t) (radialInv V t) D) :
    EqOn W V (Iic T) := by
  rcases eq_or_ne T 0 with hT0 | hT0
  · intro t htT
    have : t = 0 := by
      rw [hT0] at htT
      exact nonpos_iff_eq_zero.1 htT
    rw [this, h0]
  have hT : (0:ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT0)
  have hWc : ∀ t : ℝ≥0, ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t:ℝ)) :=
    fun _ => (hc.comp continuous_real_toNNReal).continuousOn
  have h0D : (0:ℂ) ∈ D := mem_ball_self one_pos
  have h2D : (1/2:ℂ) ∈ D := by
    show (1/2:ℂ) ∈ ball (0:ℂ) 1
    rw [mem_ball_zero_iff]
    norm_num
  set z := radialInv W T (1/2) with hzdef
  have hz : z ∈ radialDomain W T := (hs T le_rfl).2.2.1.mapsTo h2D
  have hz0 : z ≠ 0 := fun h => by
    have h1 : radialInv W T (1/2) = radialInv W T 0 := by
      rw [← hzdef, h, radialInv_zero (hWc T)]
    have h2 := (hs T le_rfl).2.2.1.injOn h2D h0D h1
    norm_num at h2
  have hzV := (N24_2.Prefix.radialMap_eq_of_inv (hs T le_rfl) (ht T le_rfl) (he T le_rfl) hz).1
  set y := Classical.epsilon (DiskSol W T z) with hydef
  set y' := Classical.epsilon (DiskSol V T z) with hy'def
  have hy : DiskSol W T z y := Classical.epsilon_spec hz
  have hy' : DiskSol V T z y' := Classical.epsilon_spec hzV
  have hsame : ∀ u ∈ Icc (0:ℝ) T, y u = y' u ∧ y u ≠ 0 := by
    intro u hu
    have huT : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hu.2
    have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu.1
    have hzu : z ∈ radialDomain W u.toNNReal := ⟨y, N21_3.diskSol_restrict hy huT⟩
    have h1 : radialMap W u.toNNReal z = y u := by
      rw [N21_3.radialMap_eq_of_le hy huT, hcoe]
    have h2 : radialMap V u.toNNReal z = y' u := by
      rw [N21_3.radialMap_eq_of_le hy' huT, hcoe]
    have h3 := (N24_2.Prefix.radialMap_eq_of_inv (hs _ huT) (ht _ huT) (he _ huT) hzu).2
    refine ⟨by rw [← h1, ← h2, h3], fun h4 => hz0 ?_⟩
    have h5 := (hs _ huT).2.2.2.1.2 hzu
    rw [h1, h4, radialInv_zero (hWc _)] at h5
    exact h5.symm
  have hcis : ∀ u ∈ Icc (0:ℝ) T, cis (-W u.toNNReal) = cis (-V u.toNNReal) := by
    intro u hu
    obtain ⟨heq, hne⟩ := hsame u hu
    have d1 := hy.2.2 u hu
    have d2 := (hy'.2.2 u hu).congr (fun v hv => (hsame v hv).1) heq
    have h := (uniqueDiffOn_Icc hT u hu).eq_deriv _ d1 d2
    rw [← heq] at h
    have h' := mul_left_cancel₀ hne h
    have hlt : ‖y u‖ < 1 := mem_ball_zero_iff.1 (hy.2.1 hu)
    have hb : ∀ a : ℝ, y u * cis a ≠ 1 := fun a =>
      N24_2.Prefix.ne_one_of_mem_D (by rwa [norm_mul, norm_cis, mul_one])
    exact mul_left_cancel₀ hne (N24_2.Prefix.radQ_inj (hb _) (hb _) h')
  set f : ℝ → ℝ := fun r => -W (min T r.toNNReal) with hf
  set g : ℝ → ℝ := fun r => -V (min T r.toNNReal) with hg
  have hfc : Continuous f := (hc.comp (continuous_const.min continuous_real_toNNReal)).neg
  have hgc : Continuous g := (hd.comp (continuous_const.min continuous_real_toNNReal)).neg
  have hfg : f = g := by
    refine N24_2.Prefix.eq_of_cis_comp hfc hgc (fun r => ?_) ?_
    · have hm : ((min T r.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0:ℝ) T :=
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_left _ _)⟩
      have h := hcis _ hm
      rwa [Real.toNNReal_coe] at h
    · simp only [hf, hg, Real.toNNReal_zero]
      rw [min_eq_right (zero_le), h0]
  intro t htT
  have h := congrFun hfg (t:ℝ)
  simp only [hf, hg, Real.toNNReal_coe] at h
  rw [min_eq_right (show t ≤ T from htT)] at h
  exact neg_injective h

end IGBlueprint.Lib.N24_2
