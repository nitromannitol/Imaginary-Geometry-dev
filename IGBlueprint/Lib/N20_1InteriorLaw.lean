import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N20_1RestartEvent

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1Z OneRad OneLaw RadTransfer

/-- The one-force path has continuous force angle, zero collision occupation and
the original integrated equation for the force angle. -/
theorem ae_force_regularity {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x,
      Continuous (r.V 0) ∧ Continuous r.oneGap ∧
      ∀ t, noCollisionTime r.oneGap t ∧ r.V 0 t = r.V 0 0 + cotInt r.oneGap t := by
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  apply ae_radial_of_ae hq hρ hx hB hP0
  filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx]
    with f h
  obtain ⟨hfin, heq⟩ := h
  have hg := goodGap_gapPath continuous_canonBM0 hρ hfin heq
  have hbuild : radProc q ρ μ w x canonBM0 f =
      build w x (gapPath q ρ μ x canonBM0 f) := by unfold radProc; rw [if_pos hfin]
  rw [hbuild, funext (N20_1G.oneGap_build _)]
  refine ⟨(continuous_build hg.1 hg.2.2.1).2 0, hg.1, fun t => ⟨hg.2.2.1 t, ?_⟩⟩
  simp [build, cotInt_zero]

/-- For a continuous generated curve, the interior tip and the interior force gap
occur simultaneously at a positive rational time. -/
theorem exists_rational_interior {r : Radial} (hW : Continuous r.W) (hv : r.valid) (hl : r.life = ⊤)
    (hc : Continuous r.oneGap) (hocc : noCollisionTime r.oneGap 2) :
    ∃ p : ℚ, 0 < p ∧ r.tip (p : ℝ).toNNReal ∈ D ∧
      r.oneGap (p : ℝ).toNNReal ∈ Ioo 0 (2 * π) := by
  have htc : Continuous r.tip := by
    have ht := hv.1
    rw [hl] at ht
    have hus : {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤} = univ := by ext v; simp
    rwa [hus, continuousOn_univ] at ht
  obtain ⟨s, hs, htip⟩ := exists_interior_tip hW (show 0 < (1 : ℝ≥0) by norm_num)
    (hv.2 1 (by rw [hl]; exact ENNReal.coe_lt_top))
  let E : Set ℝ := (fun t : ℝ => r.tip t.toNNReal) ⁻¹' D
  let O := Ioo (0 : ℝ) 2 ∩ E
  have hE : IsOpen E := Metric.isOpen_ball.preimage (htc.comp continuous_real_toNNReal)
  have hO : IsOpen O := isOpen_Ioo.inter hE
  have hsE : (s : ℝ) ∈ E := by simpa [E, Radial.tip] using htip
  have hs2 : (s : ℝ) < 2 := by exact (show (s : ℝ) ≤ 1 by exact_mod_cast hs.2).trans_lt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hE.mem_nhds hsE)
  let t : ℝ := s + min δ (2 - (s : ℝ)) / 2
  have hm : 0 < min δ (2 - (s : ℝ)) := lt_min hδ (sub_pos.2 hs2)
  have ht : t ∈ O := by
    refine ⟨⟨?_, ?_⟩, hball ?_⟩
    · dsimp [t]
      linarith [s.coe_nonneg]
    · dsimp [t]
      linarith [min_le_right δ (2 - (s : ℝ))]
    · rw [Metric.mem_ball, Real.dist_eq]
      have heq : t - (s : ℝ) = min δ (2 - (s : ℝ)) / 2 := by dsimp [t]; ring
      rw [heq, abs_of_pos (half_pos hm)]
      linarith [min_le_left δ (2 - (s : ℝ))]
  have hsubset : O ⊆ Icc (0 : ℝ) 2 := inter_subset_left.trans Ioo_subset_Icc_self
  have hpos : 0 < (volume.restrict (Icc (0 : ℝ) 2)) O := by
    rw [Measure.restrict_apply hO.measurableSet, inter_eq_left.2 hsubset]
    exact hO.measure_pos volume ⟨t, ht⟩
  have hnot : ¬ ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), t ∉ O :=
    fun h => (ne_of_gt hpos) (measure_eq_zero_iff_ae_notMem.2 h)
  have hreal : ∃ u ∈ O, r.oneGap u.toNNReal ∈ Ioo 0 (2 * π) := by
    by_contra! hn
    exact hnot (hocc.1.mono fun u hu huO => hn u huO hu)
  obtain ⟨u, hu, hgap⟩ := hreal
  let F := O ∩ (fun t : ℝ => r.oneGap t.toNNReal) ⁻¹' Ioo 0 (2 * π)
  have hF : IsOpen F :=
    hO.inter (isOpen_Ioo.preimage (hc.comp continuous_real_toNNReal))
  have huF : u ∈ F := ⟨hu, hgap⟩
  have hRat : Dense (range fun p : ℚ => (p : ℝ)) := Rat.denseRange_cast
  obtain ⟨v, ⟨q, rfl⟩, hv⟩ := hRat.exists_mem_open hF ⟨u, huF⟩
  have hq' : (0 : ℝ) < q := hv.1.1.1
  exact ⟨q, by exact_mod_cast hq', hv.1.2, hv.2⟩

/-- There is a deterministic time with positive probability of an interior tip and a
separated force point on the same radial path. -/
theorem exists_pos_interior_separated {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∃ s : ℝ≥0, 0 < s ∧ 0 < OneRadial q ρ μ w x
      {r | N20_1T.tipM s r.W ∈ D ∧ r.oneGap s ∈ Ioo 0 (2 * π)} := by
  let P := OneRadial q ρ μ w x
  haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  let E (p : ℚ) := {r : Radial | 0 < p ∧ N20_1T.tipM (p : ℝ).toNNReal r.W ∈ D ∧
    r.oneGap (p : ℝ).toNNReal ∈ Ioo 0 (2 * π)}
  have hae : ∀ᵐ r ∂P, r ∈ ⋃ p : ℚ, E p := by
    filter_upwards [N20_1G.good hq (μ := μ) (w := w) hρ hx, ae_force_regularity hq (w := w) (μ := μ) hρ hx]
      with r hr hg
    obtain ⟨p, hp, ht, hxg⟩ := exists_rational_interior hr.2.2.1 hr.2.1 hr.1 hg.2.1 (hg.2.2 2).1
    refine mem_iUnion.2 ⟨p, hp, ?_, hxg⟩
    rwa [N20_1T.tipM_eq hr.2.2.1 (hr.2.1.2 _ (by rw [hr.1]; exact ENNReal.coe_lt_top))]
  have he : ∃ p : ℚ, 0 < P (E p) := by
    by_contra! h
    have hn : P (⋃ p : ℚ, E p) = 0 := measure_iUnion_null_iff.2 fun p => le_antisymm (h p) bot_le
    have he : ∀ᵐ _r ∂P, False := by
      filter_upwards [hae, measure_eq_zero_iff_ae_notMem.1 hn] with r h₁ h₂
      exact h₂ h₁
    have hzero : P univ = 0 := by simpa using ae_iff.1 he
    exact one_ne_zero (measure_univ.symm.trans hzero)
  obtain ⟨p, hp⟩ := he
  have hp₀ : 0 < p := by
    by_contra! hh
    have h : E p = ∅ := eq_empty_iff_forall_notMem.2 fun _ hr => (not_lt_of_ge hh hr.1)
    rw [h, measure_empty] at hp
    exact (lt_irrefl 0) hp
  exact ⟨(p : ℝ).toNNReal, Real.toNNReal_pos.2 (by exact_mod_cast hp₀),
    hp.trans_le (measure_mono fun _ hr => hr.2)⟩

end IGBlueprint.Lib.N20_1
