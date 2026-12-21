import IGBlueprint.Lib.N3_2ActualCornerDerivatives
import InteractingSLE.Spec.ZhanGT4.DualSeedRemoteFlow

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The original remote terminal mark is separated from both the
growing driver and its genuine integrated seed, uniformly throughout
the enclosed exploration. This works in either orientation. -/
theorem exists_original_one_seed_remote_gap {K : Set ℂ} (hK : IsHPHull K)
    {p q r d : ℝ} (hr : 0<r) (hd : 0<d)
    (hpK : Disjoint (ball (p:ℂ) r) K) (hqK : Disjoint (ball (q:ℂ) d) K)
    (hpq : p≠q) (Tm : ℝ) :
    ∃ μ β γ : ℝ,0<μ ∧ 0<β ∧ 0<γ ∧
      ∀ {W V : ℝ→ℝ} {T : ℝ},Continuous W→0≤T→T≤Tm→
        ((W 0:ℝ):ℂ)∈closure K→fwdHull W T⊆K→IsSeedCoordinate W V T→
        (W 0<q ∧ q<p ∨ p<q ∧ q<W 0)→
        ∃ u : ℝ→ℂ,IsForwardSol W (p:ℂ) T u ∧
          ∀ t∈Icc 0 T,
          μ≤(deriv (fwdMap W t) p).re ∧ (deriv (fwdMap W t) p).re≤1 ∧
          β≤|(u t).re| ∧ γ≤|V t-((u t).re+W t)| := by
  obtain ⟨μp,hμp,hderp⟩ := exists_deriv_fwdMap_real_bounds hK hr hpK
  obtain ⟨μq,hμq,hderq⟩ := exists_deriv_fwdMap_real_bounds hK hd hqK
  let βp := r/96*μp
  let βq := d/96*μq
  let β := min βp βq
  have hβp : 0<βp := by dsimp [βp];positivity
  have hβq : 0<βq := by dsimp [βq];positivity
  have hβ : 0<β := lt_min hβp hβq
  let γ := |p-q|*Real.exp (-(2/β^2*|Tm|))
  have hγ : 0<γ := mul_pos (abs_pos.2 (sub_ne_zero.mpr hpq)) (Real.exp_pos _)
  refine ⟨μp,β,γ,hμp,hβ,hγ,?_⟩
  intro W V T hW hT hTm hW0 hsub hV hord
  have hnotp := notMem_ball_of_mem_closure hpK hW0
  have hnotq := notMem_ball_of_mem_closure hqK hW0
  have hnp : ∀ z : ℝ,(z:ℂ)∈ball (p:ℂ) (r/2)→z≠W 0 := by
    intro z hz he
    apply hnotp
    rw [←he]
    exact ball_subset_ball (by linarith) hz
  have hnq : ∀ z : ℝ,(z:ℂ)∈ball (q:ℂ) (d/2)→z≠W 0 := by
    intro z hz he
    apply hnotq
    rw [←he]
    exact ball_subset_ball (by linarith) hz
  have hpn : p≠W 0 := by rcases hord with h|h <;> linarith [h.1,h.2]
  have hqn : q≠W 0 := by rcases hord with h|h <;> linarith [h.1,h.2]
  obtain ⟨u,hu⟩ := exists_isForwardSol_of_disjoint_ball_gen hW hpn hT hr (hpK.mono_right hsub)
  obtain ⟨v,hv⟩ := exists_isForwardSol_of_disjoint_ball_gen hW hqn hT hd (hqK.mono_right hsub)
  have hdp (t : ℝ) (ht : t∈Icc 0 T) :=
    (hderp W hW t ht.1 (((fwdHull_mono).1 ht.2).trans hsub) hnp).2
  have hgap₁ (t : ℝ) (ht : t∈Icc 0 T) : β≤‖u t‖ := by
    have hle := le_norm_fwdMap_real hW ht.1 hr (hpK.mono_right (((fwdHull_mono).1 ht.2).trans hsub)) hnp
    rw [fwdMap_eq_of_isForwardSol hW hu ht] at hle
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left
      ((hdp t ht).1.trans (Complex.re_le_norm _)) (by positivity)).trans hle)
  have hgap₂ (t : ℝ) (ht : t∈Icc 0 T) : β≤‖v t‖ := by
    have hle := le_norm_fwdMap_real hW ht.1 hd (hqK.mono_right (((fwdHull_mono).1 ht.2).trans hsub)) hnq
    rw [fwdMap_eq_of_isForwardSol hW hv ht] at hle
    have hμ := (hderq W hW t ht.1 (((fwdHull_mono).1 ht.2).trans hsub) hnq).2.1
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (hμ.trans (Complex.re_le_norm _)) (by positivity)).trans hle)
  refine ⟨u,hu,fun t ht=>⟨(hdp t ht).1,(hdp t ht).2,?_,?_⟩⟩
  · rw [abs_re_eq_norm.2 (im_eq_zero_of_isForwardSol_real hW hu ht)]
    exact hgap₁ t ht
  · have hdist := (norm_sol_sub_bounds hv hu hβ hgap₂ hgap₁ ht).1
    have he : u t-v t=(((u t).re-(v t).re:ℝ):ℂ) := Complex.ext rfl
      (by simp [im_eq_zero_of_isForwardSol_real hW hu ht,im_eq_zero_of_isForwardSol_real hW hv ht])
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,he,Complex.norm_real,Real.norm_eq_abs] at hdist
    have htime : t≤|Tm| := (ht.2.trans hTm).trans (le_abs_self Tm)
    have hc : γ≤|(u t).re-(v t).re| := by
      apply le_trans _ hdist
      dsimp [γ]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
      exact neg_le_neg (mul_le_mul_of_nonneg_left htime (by positivity))
    rcases hord with h|h
    · have hvq := hV.lt_gmap hW h.1 hv ht
      have hvp := QuantumZipper.F1.isForwardSol_lt_of_lt hT h.2 hv hu t ht
      rw [abs_of_nonneg (sub_nonneg.2 hvp.le)] at hc
      rw [abs_of_nonpos (by linarith : V t-((u t).re+W t)≤0)]
      linarith
    · have hvq := hV.gmap_lt hW h.2 hv ht
      have hvp := QuantumZipper.F1.isForwardSol_lt_of_lt hT h.1 hu hv t ht
      rw [abs_of_nonpos (sub_nonpos.2 hvp.le)] at hc
      rw [abs_of_nonneg (by linarith : 0≤V t-((u t).re+W t))]
      linarith

end IGBlueprint.Lib.N3_2
