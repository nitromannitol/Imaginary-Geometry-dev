import IGBlueprint.Lib.N72_3FinRooTrn
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N27_3FinReaderB

/-!
# Node 72.3: from the plane ray to the path from the root

`restStep`: for almost every initial gap `x` the rest at each collision has a band (`N56_4Fin.gapStep`). The gap reaches zero; the path after the first time at
zero, turned to the angle `0`, has the law of the path from the root. So a property of the first gives the property of the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N56_1Fin (tn Tn Tn_tn Tn_of measurable_Tn ae_W_zero)
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {q ρ μ w x : ℝ}

section hit
open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbHit

/-- **The gap reaches zero** from every positive start (as `N20_2.ae_gap_hits_zero`, for the start `π`). -/
theorem ae_hits (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) (hx : x ∈ Icc 0 (2 * π)) (hx0 : 0 < x) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∃ t, r.oneGap t = 0 := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  have hH := lbHyp (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 RadTransfer.canonBM0_zero hρ hx
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ x RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact hnull
  have hhit := hH.ae_hit (μ := μ) hq rfl (by rw [neg_sq, Real.sq_sqrt hq.le])
    (by unfold avoid at hav; linarith) hx0
  filter_upwards [hae, hhit] with f hf hhf
  obtain ⟨t, ht⟩ := hhf hf
  refine ⟨t, ?_⟩
  have hgap : (radProc q ρ μ w x RadTransfer.canonBM0 f).oneGap =
      fun t => Xg q ρ μ x RadTransfer.canonBM0 P t f := by
    funext t
    rw [radProc_of_mem hf, oneGap_build, Xg_of_mem hf]
  rw [hgap]; exact ht

end hit

theorem std_rad {P : Measure Radial} (h : ∀ᵐ r ∂P, r ∈ N21_3.Cset) : StdAe P :=
  ⟨RadialCode, inferInstance, inferInstance, encodeRadial, decodeRadial, measurable_encodeRadial, measurable_decodeRadial,
    h.mono fun _ hx => decodeRadial_encode hx⟩

theorem ae_Cset (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) : ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ N21_3.Cset :=
  RepDisk.ae_cont hq (N35_2Fin.one_legal hx hρ).1

/-- The law from another start angle, turned to zero. -/
theorem law_Tn (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (w : ℝ) {B : Set Radial} (hB : MeasurableSet B) :
    OneRadial q ρ μ w x (Tn ⁻¹' B) = OneRadial q ρ μ 0 x B := by
  have h1 : RadialLaw q μ (.one 0 (0 + x) ρ) (OneRadial q ρ μ 0 x) := OneUnique.radialLaw_radial hρ hx
  have h2 : RadialLaw q μ (.one (0 + w) (0 + x + w) ρ) _ := N21_2Fin.radialLaw_turnR w h1
  have h3 : RadialLaw q μ (.one w (w + x) ρ) (OneRadial q ρ μ w x) := OneUnique.radialLaw_radial hρ hx
  have h4 : RadialLaw q μ (.one w (w + x) ρ) ((OneRadial q ρ μ 0 x).map (N21_2Fin.turnR w)) := by
    rw [zero_add, zero_add, add_comm x w] at h2; exact h2
  rw [OneUnique.radialLaw_unique hρ hx h3 h4, Measure.map_apply (N21_2Fin.measurable_turnR w) (measurable_Tn hB)]
  refine measure_congr ?_
  filter_upwards [ae_W_zero (w := 0) (μ := μ) hq hρ hx] with r hr
  have e : N21_2Fin.turnR w r = tn w r := by
    simp only [N21_2Fin.turnR, tn, add_comm]
  show (Tn (N21_2Fin.turnR w r) ∈ B) = (r ∈ B)
  rw [e, Tn_tn, Tn_of hr]

/-- **The path after the first time at the gap zero.** -/
theorem root_of_rest (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q) (hx : x ∈ Icc 0 (2 * π)) (hx0 : 0 < x) {p : Radial → Prop}
    (h : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t, r.oneGap t = 0 → (∀ s < t, r.oneGap s ≠ 0) → p (Tn (r.rest t))) :
    ∀ᵐ r ∂OneRadial q ρ μ 0 0, p r := by
  have h00 : (0:ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hc : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap := (N38_6Fin.gap_moves hq hρ hx).mono fun r h => h.1
  have hprob : IsProbabilityMeasure (OneRadial q ρ μ w x) := N20_1G.prob (w := w) (μ := μ) hρ hx
  -- a time before which zero is reached with positive probability
  obtain ⟨N, hN⟩ : ∃ N : ℕ, OneRadial q ρ μ w x {r | N20_1.levelStop 0 0 N r < N} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ N : ℕ, ¬ N20_1.levelStop 0 0 N r < N := ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1 (hcon N)
    obtain ⟨r, h2, ⟨t, ht⟩, h4⟩ := (h1.and ((ae_hits (w := w) (μ := μ) hq hρ hav hx hx0).and hc)).exists
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact h2 N (((N20_1.levelStop_le_iff h4 hN).2 ⟨t, ⟨zero_le, le_rfl⟩, ht⟩).trans_lt hN)
  set τ : Radial → ℝ≥0 := N20_1.levelStop 0 0 N with hτd
  have hτ := N20_1.recordStop_levelStop hc 0 (zero_le : (0 : ℝ≥0) ≤ N)
  have hG := RMk.markov_given (w := w) (μ := μ) hq hρ hx _ hτ
  rw [Measure.restrict_eq_self_of_ae_mem] at hG
  swap
  · filter_upwards [N20_1G.good (w := w) (μ := μ) hq hρ hx] with r hr
    show (τ r : ℝ≥0∞) < r.life
    rw [hr.1]; exact ENNReal.coe_lt_top
  set F : Radial → _ := fun r => r.record (CircleWord.one w (w + x) ρ) (τ r) with hF
  set A : Set (ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord) := {z | z.1 < N} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_fst measurable_const
  have hE : F ⁻¹' A = {r | τ r < N} := rfl
  have hEn : NullMeasurableSet {r | τ r < N} (OneRadial q ρ μ w x) := hG.1.nullMeasurable hAm
  have hRm : AEMeasurable (fun r => Tn (r.rest (τ r))) (OneRadial q ρ μ w x) := measurable_Tn.comp_aemeasurable hG.2.1
  have hgap : ∀ r : Radial, Continuous r.oneGap → τ r < N → r.oneGap (τ r) = 0 ∧ ∀ s < τ r, r.oneGap s ≠ 0 := fun r hr hlt => by
    obtain ⟨u, hu, hub⟩ := (N20_1.levelStop_le_iff hr hlt).1 le_rfl
    have h1 : τ r ≤ u := (N20_1.levelStop_le_iff hr (hu.2.trans_lt hlt)).2 ⟨u, ⟨hu.1, le_rfl⟩, hub⟩
    refine ⟨by rw [le_antisymm h1 hu.2]; exact hub, fun s hs h2 => ?_⟩
    exact absurd ((N20_1.levelStop_le_iff hr (hs.trans hlt)).2 ⟨s, ⟨zero_le, le_rfl⟩, h2⟩) (not_le.2 hs)
  have hmap : ((OneRadial q ρ μ w x).restrict {r | τ r < N}).map (fun r => Tn (r.rest (τ r))) =
      OneRadial q ρ μ w x {r | τ r < N} • OneRadial q ρ μ 0 0 := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hRm.restrict hB, Measure.restrict_apply₀' hEn, inter_comm]
    have h1 := hG.2.2.2.2 A (Tn ⁻¹' B) hAm (measurable_Tn hB)
    have h2 : {r | τ r < N} ∩ (fun r => Tn (r.rest (τ r))) ⁻¹' B = {r | F r ∈ A ∧ r.rest (τ r) ∈ Tn ⁻¹' B} := rfl
    rw [h2]
    refine h1.trans ?_
    rw [hE]
    have h3 : ∀ᵐ r ∂(OneRadial q ρ μ w x).restrict {r | τ r < N}, radial q μ (F r).2.2 (Tn ⁻¹' B) = OneRadial q ρ μ 0 0 B := by
      refine (ae_restrict_iff'₀ hEn).2 ?_
      filter_upwards [hc] with r hr hlt
      have e : (F r).2.2 = CircleWord.one (r.W (τ r)) (r.W (τ r) + 0) ρ := by
        have h2 := N20_1Z.atCut_one w (w + x) ρ r (τ r)
        rw [(hgap r hr hlt).1] at h2
        exact h2
      rw [e]
      exact law_Tn hq hρ h00 _ hB
    refine (lintegral_congr_ae h3).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]; rfl
  have hstd : StdAe ((OneRadial q ρ μ w x).restrict {r | τ r < N}) := std_rad (ae_restrict_of_ae (ae_Cset hq hρ hx))
  have hstd' : StdAe (((OneRadial q ρ μ w x).restrict {r | τ r < N}).map (fun r => Tn (r.rest (τ r)))) := by
    rw [hmap]; exact std_rad (Measure.ae_smul_measure (ae_Cset hq hρ h00) _)
  have hp : ∀ᵐ r ∂(OneRadial q ρ μ w x).restrict {r | τ r < N}, p (Tn (r.rest (τ r))) := by
    refine (ae_restrict_iff'₀ hEn).2 ?_
    filter_upwards [h, hc] with r h1 h2 h3
    exact h1 _ (hgap r h2 h3).1 (hgap r h2 h3).2
  have h5 := N27_3Fin.ae_map_std' hstd hRm.restrict hstd' hp
  rw [hmap] at h5
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h5
  exact ae_iff.2 (h5.resolve_left hN)

/-- **Step 4.** -/
theorem restStep : RestStep := by
  intro K c μ hK h1 h2 h3 h4
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have h5 := N56_4Fin.gapStep (Rp K c) (rp_inv K c) K c (-μ) hK0 hc h3
  rw [neg_neg] at h5
  have hne : (ae ((volume : Measure ℝ).restrict (Ioo 0 (2 * π)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith [Real.two_pi_pos]
  obtain ⟨x, h6, hx⟩ := (h5.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hxI : x ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hx
  have h00 : (0:ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h7 : ∀ᵐ r ∂OneRadial K c μ 0 0, Nr r → Has K c r := by
    refine root_of_rest (w := 0) hK0 hc h2 hxI hx.1 ?_
    filter_upwards [h6 0, N20_1G.good (w := 0) (μ := μ) hK0 hc hxI, N38_6Fin.gap_moves (w := 0) (μ := μ) hK0 hc hxI,
      N23_1Fin.ae_allGen (w := 0) (μ := μ) hK0 hc hxI] with r a1 a2 a3 hA t ht hf hn
    have hB : AllGen (r.rest t).W := N28_1Fin.allGen_shift hA t
    have hB' : AllGen (Tn (r.rest t)).W := hn.gen
    have e : (Tn (r.rest t)).W = fun u => -(r.rest t).W 0 + (r.rest t).W u := rfl
    have e' : (r.rest t).W = fun u => (r.rest t).W 0 + (Tn (r.rest t)).W u := by funext u; rw [e]; ring
    have hn' : Nr (r.rest t) := hn.turn hB' hB e'
    have hcl : Cl r t := by
      have h8 : r.V 0 t = r.W t := by have : r.V 0 t - r.W t = 0 := ht; linarith
      refine ⟨by rw [h8], ?_⟩
      have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => by
        rw [h0] at ht; rw [a3.2.1] at ht; exact hx.1.ne' ht
      -- before `t` the gap is positive and at last below `π`
      have h9 : ∀ᶠ u in 𝓝 t, r.oneGap u < π := a3.1.continuousAt.eventually_lt continuousAt_const (by rw [ht]; exact Real.pi_pos)
      obtain ⟨s, hs, h10⟩ := exists_Ioc_subset_of_mem_nhds h9 ⟨0, ht0⟩
      refine ⟨s, hs, fun u hu => ?_⟩
      have h11 : r.oneGap u < π := h10 ⟨hu.1, hu.2.le⟩
      have h12 : 0 < r.oneGap u := lt_of_le_of_ne (a2.2.2.2 u).1 (hf u hu.2).symm
      show 0 < (cis (r.oneGap u)).im
      unfold cis; rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi h12 h11
    exact (a1 t hcl hn').turn hB' hn.lim e'
  have e : OneRadial K c μ 0 0 = radial K μ (.one 0 0 c) := by unfold OneRadial; rw [add_zero]
  rw [← e]
  filter_upwards [h7, h4 0] with r h8 h9 using h8 h9

end IGBlueprint.Lib.N72_3Fin.Roo
