import IGBlueprint.Lib.N56_4FinDsk
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_1FinRst
import IGBlueprint.Lib.N38_6FinIn
import IGBlueprint.Lib.N24_5D

/-!
# Node 56.4: an almost surely empty level

`exists_rim_set`: that a level is empty is a measurable property of the driver. `hitStep`: the first visit of a point of the level is a collision, so
all but one of the points are visited after the first collision only; the restart there is a sided start. `plnStep`: from all starts to the plane ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N38_6Fin (Vis exists_vis_set)
open IGBlueprint.Lib.N73_1Fin (fut measurable_fut fut_radial wp_given stP st word stP_past)

/-- **A level is empty on a measurable set of drivers.** -/
theorem exists_rim_set (m : ℕ) : ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ Lv W m = ∅) := by
  rcases m with _ | m
  · refine ⟨∅, .empty, fun W _ => ⟨fun h => absurd h (notMem_empty _), fun h => ?_⟩⟩
    have h1 : -cis (W 0) ∈ Lv W 0 := by
      refine ⟨mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_cis]), fun e => N56_1Fin.cis_ne (W 0) (self_eq_neg.1 e.symm), Fin.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    rw [h] at h1; exact h1.elim
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  let c₂ : ℕ → Angle → ℂ → ℝ := fun n W z => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
  have hW0 : Measurable fun p : Angle × ℂ => cis (p.1 0) :=
    N38_6Fin.continuous_cis'.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
  have h2 : ∀ n, ∃ S : Set Angle, MeasurableSet S ∧ ∀ W, AllGen W → (W ∈ S ↔ ∃ z, c₂ n W z ≤ 0 ∧ Vis W (m + 1) z) :=
    fun n => exists_vis_set m (c₂ n) (by
      show Measurable fun p : Angle × ℂ => |‖p.2‖ - 1| + max 0 (e n - ‖p.2 - cis (p.1 0)‖)
      exact ((measurable_snd.norm.sub_const 1).abs).add
        (measurable_const.max (measurable_const.sub (measurable_snd.sub hW0).norm))) (fun W z => by positivity) (fun W => by
      show Continuous fun z : ℂ => |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖)
      fun_prop)
  choose S₂ hm₂ hS₂ using h2
  have g2 : ∀ (W : Angle) (z : ℂ), (∃ n, |‖z‖ - 1| + max 0 (e n - ‖z - cis (W 0)‖) ≤ 0) ↔ z ∈ circle ∧ z ≠ cis (W 0) :=
    fun W z => by
    constructor
    · rintro ⟨n, hn⟩
      have a1 := abs_nonneg (‖z‖ - 1)
      have a2 := le_max_left (0 : ℝ) (e n - ‖z - cis (W 0)‖)
      have a3 := le_max_right (0 : ℝ) (e n - ‖z - cis (W 0)‖)
      have := he n
      refine ⟨mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))), fun h => ?_⟩
      have a4 : (0 : ℝ) < ‖z - cis (W 0)‖ := by linarith
      rw [h, sub_self, norm_zero] at a4
      exact lt_irrefl _ a4
    · rintro ⟨h3, h4⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 h4))
      have h6 : e n < ‖z - cis (W 0)‖ := hn
      refine ⟨n, ?_⟩
      rw [mem_sphere_zero_iff_norm.1 h3, sub_self, abs_zero, max_eq_left (by linarith), add_zero]
  refine ⟨(⋃ n, S₂ n)ᶜ, (MeasurableSet.iUnion fun n => hm₂ n).compl, fun W hA => ?_⟩
  rw [mem_compl_iff, eq_empty_iff_forall_notMem]
  simp only [mem_iUnion, hS₂ _ W hA]
  constructor
  · rintro h z ⟨h3, h4, h5⟩
    obtain ⟨n, hn⟩ := (g2 W z).2 ⟨h3, h4⟩
    exact h ⟨n, z, hn, h5⟩
  · rintro h ⟨n, z, h3, h4⟩
    have h5 := (g2 W z).1 ⟨n, h3⟩
    exact h z ⟨h5.1, h5.2, h4⟩

/-- The first collision. -/
theorem first_col {r : Radial} (hc : Continuous r.oneGap) {t : ℝ≥0} (ht : r.oneGap t = 0 ∨ r.oneGap t = fullTurn) :
    ∃ b, sidedStart b ∧ ∃ τ, r.oneGap τ = b ∧ (∀ s < τ, ¬ (r.oneGap s = 0 ∨ r.oneGap s = fullTurn)) ∧
      ∃ N : ℕ, N20_1.levelStop b 0 N r = τ ∧ τ < N := by
  set C : Set ℝ≥0 := {t | r.oneGap t = 0 ∨ r.oneGap t = fullTurn} with hC
  have hcl : IsClosed C := (isClosed_singleton.preimage hc).union (isClosed_singleton.preimage hc)
  have hmem : sInf C ∈ C := hcl.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _)
  have hlow : ∀ s < sInf C, s ∉ C := fun s hs h => notMem_of_lt_csInf hs (OrderBot.bddBelow _) h
  obtain ⟨N, hN⟩ := exists_nat_gt (sInf C)
  refine ⟨r.oneGap (sInf C), hmem.symm, _, rfl, hlow, N, ?_, hN⟩
  have h1 : N20_1.levelStop (r.oneGap (sInf C)) 0 N r ≤ sInf C := (N20_1.levelStop_le_iff hc hN).2 ⟨_, ⟨zero_le, le_rfl⟩, rfl⟩
  refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
  obtain ⟨u, hu, hub⟩ := (N20_1.levelStop_le_iff hc (h1.trans_lt hN)).1 le_rfl
  exact hlow u (hu.2.trans_lt h2) (by show _ ∨ _; rw [hub]; exact hmem)

/-- **Step 11.** -/
theorem hitStep : HitStep := by
  intro K ρ μ m hK hρ hm hmJ hd h w x hx hD
  obtain ⟨S, hS, hSm⟩ := exists_rim_set m
  have hS' : MeasurableSet {r : Radial | r.W ∈ S} := N20_1T.measurable_W hS
  have hrest : ∀ b, sidedStart b → ∀ᵐ r ∂OneRadial K ρ μ w x, ∀ N : ℕ, N20_1.levelStop b 0 N r < N →
      (r.rest (N20_1.levelStop b 0 N r)).W ∈ S := fun b hb => ae_all_iff.2 fun N => by
    have hbI : b ∈ Icc (0:ℝ) (2 * π) := by
      rcases hb with rfl | rfl
      · exact ⟨by unfold fullTurn; positivity, le_rfl⟩
      · exact ⟨le_rfl, by positivity⟩
    exact N56_1Fin.restart_mem hS' hK hρ hx (fun w => by
      filter_upwards [h b hb w, N23_1Fin.ae_allGen (w := w) (μ := μ) hK hρ hbI] with r a1 a2
      exact (hSm _ a2).2 a1) N
  filter_upwards [hrest _ (.inl rfl), hrest _ (.inr rfl), hD, N23_1Fin.ae_allGen (w := w) (μ := μ) hK hρ hx,
    N38_6Fin.gap_moves (w := w) (μ := μ) hK hρ hx] with r a1 a2 a3 a4 a5
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
  have hcol : ∀ s, r.tip s ∈ Lv r.W m → r.oneGap s = 0 ∨ r.oneGap s = fullTurn := fun s hs =>
    (gap_of_col (a5.2.2.1 s)).1 (a3.col s (lv_mono hm hs))
  obtain ⟨t, -, ht⟩ := hz.2.2
  obtain ⟨b, hb, τ, hτ, hlow, N, hN, hNτ⟩ := first_col a5.1 (hcol (t ⟨0, by omega⟩) (by rw [show r.tip (t ⟨0, by omega⟩) = z from ht _]; exact hz))
  have hin : (r.rest τ).W ∈ S := by
    rw [← hN] at hNτ ⊢
    rcases hb with rfl | rfl
    · exact a1 N hNτ
    · exact a2 N hNτ
  have hAr : AllGen (r.rest τ).W := N28_1Fin.allGen_shift a4 τ
  have hemp := (hSm _ hAr).1 hin
  have hsub : Lv r.W m ⊆ {r.tip τ} := fun z' hz' => by
    by_contra hz0
    have hz0 : z' ≠ r.tip τ := hz0
    have hmiss : ∀ s ≤ τ, radialTip r.W s ≠ z' := fun s hs e => by
      rcases hs.lt_or_eq with h1 | h1
      · exact hlow s h1 (hcol s (by rw [show r.tip s = z' from e]; exact hz'))
      · rw [h1] at e; exact hz0 e.symm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨z'', h1, -, h3, h4⟩ := N38_6Fin.vis_pull a4 hmiss hz'.2.2
    have h5 : z'' ∈ Lv (r.rest τ).W (k + 1) := by
      refine ⟨h3 hz'.1, fun e => hz0 ?_, h4⟩
      rw [← h1, e]
      show radialInv r.W τ (cis (r.W (τ + 0))) = radialTip r.W τ
      rw [add_zero]; rfl
    rw [hemp] at h5; exact h5
  have h1 := a3.dim m hm hmJ univ isOpen_univ (by rw [inter_univ]; exact ⟨z, hz⟩)
  rw [inter_univ] at h1
  have h2 : dimH (Lv r.W m) = 0 := (Set.subsingleton_singleton.anti hsub).dimH_zero
  rw [h2] at h1
  exact (ENNReal.ofReal_pos.2 hd).ne h1

/-- **Step 12.** -/
theorem plnStep : PlnStep := by
  intro q ρ μ m hq hρ h
  have hP := N73_1Fin.wp_law μ hq hρ
  have := hP.1
  have hgen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated := hP.2.1.mono fun _ h => h.1
  obtain ⟨S, hS, hSm⟩ := exists_rim_set m
  have hS' : MeasurableSet {r : Radial | r.W ∈ S} := N20_1T.measurable_W hS
  have hG := wp_given (μ := μ) hq hρ 0
  have h1 := hG.2.2.2.2 univ _ MeasurableSet.univ hS'.compl
  have h3 : ∀ᵐ a ∂wpLaw q ρ μ, fut q ρ μ (stP 0 (a.past 0)) {r : Radial | r.W ∈ S}ᶜ = 0 := by
    filter_upwards [hgen] with a hg
    rw [stP_past a le_rfl]
    have hX : a.X 0 ∈ Icc 0 (2 * π) := N73_1Fin.mem_Icc_of_generated hg 0
    set v : ℝ := -(st 0 a).1.arg with hv
    have hx' : 2 * π - a.X 0 ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    have e : v - a.X 0 + 2 * π - v = 2 * π - a.X 0 := by ring
    have h6 := N28_1Fin.radial_reciprocal_map (q := q) (μ := -μ) (w := v) (v := v - a.X 0) hρ (by rw [e]; exact hx')
    rw [e] at h6
    rw [fut_radial hq hρ hX]
    have h7 : ∀ᵐ r ∂OneRadial q ρ (-μ) v (2 * π - a.X 0), r.W ∈ S := by
      filter_upwards [h v _ hx', N23_1Fin.ae_allGen (w := v) (μ := -μ) hq hρ hx'] with r b1 b2
      exact (hSm _ b2).2 b1
    rw [← h6] at h7
    exact measure_eq_zero_iff_ae_notMem.2 ((ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable h7).mono fun r hr => not_not.2 hr)
  have h4 : wpLaw q ρ μ {a | (a.inward 0).W ∉ S} = 0 := by
    have h5 : wpLaw q ρ μ {a | a.past 0 ∈ univ ∧ a.inward 0 ∈ {r : Radial | r.W ∈ S}ᶜ} = 0 := by
      rw [h1, preimage_univ, Measure.restrict_univ, lintegral_congr_ae h3, lintegral_zero]
    refine measure_mono_null ?_ h5
    exact fun a ha => ⟨mem_univ _, ha⟩
  have h5 : ∀ᵐ a ∂wpLaw q ρ μ, Lv (a.inward 0).W m = ∅ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4, hgen] with a b1 b2
    exact (hSm _ (N28_1Fin.inward_allGen b2 0)).1 (not_not.1 b1)
  refine ae_all_iff.2 fun s => ?_
  exact ae_of_ae_map (N24_5.measurable_viewedAt s).aemeasurable (by rw [(hP.2.2 s).1]; exact h5)

end IGBlueprint.Lib.N56_4Fin
