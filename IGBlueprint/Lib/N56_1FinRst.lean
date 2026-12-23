import IGBlueprint.Lib.N56_1FinTrn
import IGBlueprint.Lib.N38_6FinStart
import IGBlueprint.Lib.LbFin

/-!
# Node 56.1: early restarts from a good gap

As in 38.6 (`startStep`), but `Dk` is not known to be measurable: for each good gap `b` there is a measurable set of paths from the start
angle `0` with `Dk`, and a path from any start angle is in this set after the turn `Tn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N38_6Fin (gap_moves early)

variable {q ρ μ w x : ℝ}

/-- **The restart at the first time at a good gap**, for a set of paths. -/
theorem restart_mem {S : Set Radial} (hS : MeasurableSet S) (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {b : ℝ}
    (hb : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, r ∈ S) (T : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, N20_1.levelStop b 0 T r < T → r.rest (N20_1.levelStop b 0 T r) ∈ S := by
  have hc : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap := (gap_moves hq hρ hx).mono fun r h => h.1
  have hτ := N20_1.recordStop_levelStop hc b (zero_le : (0 : ℝ≥0) ≤ T)
  have hG := RMk.markov_given (w := w) (μ := μ) hq hρ hx _ hτ
  have hprob : IsProbabilityMeasure (radial q μ (CircleWord.one w (w + x) ρ)) := N20_1G.prob (w := w) (μ := μ) hρ hx
  rw [Measure.restrict_eq_self_of_ae_mem] at hG
  swap
  · filter_upwards [N20_1G.good (w := w) (μ := μ) hq hρ hx] with r hr
    show (N20_1.levelStop b 0 T r : ℝ≥0∞) < r.life
    rw [hr.1]; exact ENNReal.coe_lt_top
  have h := N8_1Fin.ae_of_given hG (E := {p | p.1.1 < T → p.2 ∈ S}) (by
    refine measurableSet_setOfPred.2 (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
    · exact measurableSet_setOfPred.1 (measurable_snd hS)) (by
    filter_upwards [hc] with r hr
    by_cases hlt : N20_1.levelStop b 0 T r < T
    · obtain ⟨u, hu, hub⟩ := (N20_1.levelStop_le_iff hr hlt).1 le_rfl
      have hgap : r.oneGap (N20_1.levelStop b 0 T r) = b := by
        have h1 : N20_1.levelStop b 0 T r ≤ u :=
          (N20_1.levelStop_le_iff hr (hu.2.trans_lt hlt)).2 ⟨u, ⟨hu.1, le_rfl⟩, hub⟩
        rw [le_antisymm h1 hu.2, hub]
      have e : (r.record (CircleWord.one w (w + x) ρ) (N20_1.levelStop b 0 T r)).2.2 =
          CircleWord.one (r.W (N20_1.levelStop b 0 T r)) (r.W (N20_1.levelStop b 0 T r) + b) ρ := by
        have h2 := N20_1Z.atCut_one w (w + x) ρ r (N20_1.levelStop b 0 T r)
        rw [hgap] at h2
        exact h2
      show ∀ᵐ y ∂radial q μ (r.record (CircleWord.one w (w + x) ρ) (N20_1.levelStop b 0 T r)).2.2, _
      rw [e]
      exact (hb _).mono fun y hy _ => hy
    · exact .of_forall fun y h => absurd h hlt)
  exact h.mono fun r hr => hr

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- The driver starts at `w`. -/
theorem ae_W_zero (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) : ∀ᵐ r ∂OneRadial q ρ μ w x, r.W 0 = w := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0 ?_
  filter_upwards [ae_iff.2 (measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 hρ hx)] with f hf
  have hG0 := goodGap_zero (goodGap_of_mem (P := P) (μ := μ) RadTransfer.continuous_canonBM0 hρ hf) (RadTransfer.canonBM0_zero f)
  rw [radProc_of_mem hf]
  simp only [build, cotInt_zero, hG0]
  ring

/-- The good set of a good gap. -/
theorem good_set (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (h : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, Dk r) :
    ∃ S, MeasurableSet S ∧ (∀ r ∈ S, AllGen r.W → Dk r) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ S := by
  have h0 : ∀ᵐ r ∂OneRadial q ρ μ 0 x, r.W 0 = 0 ∧ Dk r ∧ AllGen r.W := by
    filter_upwards [h 0, N23_1Fin.ae_allGen (w := 0) (μ := μ) hq hρ hx, ae_W_zero (w := 0) (μ := μ) hq hρ hx] with r h1 h2 h3
    exact ⟨h3, h1, h2⟩
  obtain ⟨M, hM, hMD, hM0⟩ := exists_full h0
  refine ⟨Tn ⁻¹' M, measurable_Tn hM, fun r hr hA => ?_, fun w => ?_⟩
  · obtain ⟨-, h2, h3⟩ := hMD _ hr
    exact dk_tn hA h3 h2
  · refine ae_turn (w := 0) hq hρ hx (p := fun r => r ∈ Tn ⁻¹' M) (fun c r _ _ hr => ?_) ?_ w
    · show Tn (tn c r) ∈ M
      rw [Tn_tn]; exact hr
    · refine (measure_eq_zero_iff_ae_notMem.1 hM0).mono fun r hr => ?_
      have hr' := not_not.1 hr
      show Tn r ∈ M
      rw [Tn_of (hMD _ hr').1]; exact hr'

/-- **`StartStep` holds.** -/
theorem startStep : StartStep := by
  intro q ρ μ hq hρ hgood w x hx
  let A : Set ℝ := {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, Dk r}
  have hdense : ∀ a b : ℝ, a < b → a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → ∃ c ∈ A, a < c ∧ c < b := by
    intro a b hab ha hb
    have hsub : Ioo a b ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo ha.1 hb.2
    have h2 : ∀ᵐ c ∂volume.restrict (Ioo a b), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w c, Dk r :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hgood
    have hne : volume.restrict (Ioo a b) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 hab
    have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.2 hne
    obtain ⟨c, hc, hcm⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨c, ⟨hsub hcm, hc⟩, hcm.1, hcm.2⟩
  have hsel : ∀ p : ℚ × ℚ, ∃ c : ℝ, (∃ c' ∈ A, (p.1 : ℝ) < c' ∧ c' < p.2) → c ∈ A ∧ (p.1 : ℝ) < c ∧ c < p.2 := fun p => by
    by_cases h : ∃ c' ∈ A, (p.1 : ℝ) < c' ∧ c' < p.2
    · obtain ⟨c, h1, h2⟩ := h
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hsel
  have hrest : ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ p : ℚ × ℚ, c p ∈ A → ∀ N : ℕ,
      N20_1.levelStop (c p) 0 N r < N → AllGen (r.rest (N20_1.levelStop (c p) 0 N r)).W → Dk (r.rest (N20_1.levelStop (c p) 0 N r)) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : c p ∈ A
    · obtain ⟨S, hS, hSD, hS1⟩ := good_set hq hρ (Ioo_subset_Icc_self hp.1) hp.2
      exact (ae_all_iff.2 fun N : ℕ => restart_mem (w := w) hS hq hρ hx hS1 N).mono fun r h _ N hN hA => hSD _ (h N hN) hA
    · exact .of_forall fun r h => absurd h hp
  filter_upwards [hrest, gap_moves (w := w) (μ := μ) hq hρ hx, N23_1Fin.ae_allGen (w := w) (μ := μ) hq hρ hx]
    with r h1 h2 hA ε hε
  obtain ⟨hcont, h0, hI, hmv⟩ := h2
  -- a good value before `ε`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 from half_pos (NNReal.coe_pos.2 hε))
  obtain ⟨t, ht, hne⟩ := hmv n
  have htε : t < ε := by
    refine ht.trans_lt (NNReal.coe_lt_coe.1 ?_)
    unfold early
    push_cast
    linarith
  have hval : ∃ p : ℚ × ℚ, c p ∈ A ∧ ∃ u ≤ t, r.oneGap u = c p := by
    have hpick : ∀ a b : ℝ, a < b → a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → ∃ p : ℚ × ℚ, c p ∈ A ∧ c p ∈ Icc a b := by
      intro a b hab ha hb
      obtain ⟨p1, hp1, hp1'⟩ := exists_rat_btwn hab
      obtain ⟨p2, hp2, hp2'⟩ := exists_rat_btwn hp1'
      obtain ⟨d, hd, hd1, hd2⟩ := hdense p1 p2 hp2 ⟨ha.1.trans hp1.le, hp1'.le.trans hb.2⟩
        ⟨(ha.1.trans hp1.le).trans hp2.le, hp2'.le.trans hb.2⟩
      have := hc (p1, p2) ⟨d, hd, hd1, hd2⟩
      exact ⟨(p1, p2), this.1, (hp1.trans this.2.1).le, (this.2.2.trans hp2').le⟩
    have hx0 : r.oneGap 0 ∈ Icc 0 (2 * π) := hI 0
    rcases lt_or_gt_of_ne (show r.oneGap t ≠ r.oneGap 0 by rw [h0]; exact hne) with h | h
    · obtain ⟨p, hp, hm⟩ := hpick _ _ h (hI t) hx0
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ t) hcont.continuousOn hm
      exact ⟨p, hp, u, hu.2, he⟩
    · obtain ⟨p, hp, hm⟩ := hpick _ _ h hx0 (hI t)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hcont.continuousOn hm
      exact ⟨p, hp, u, hu.2, he⟩
  obtain ⟨p, hp, u, hut, hu⟩ := hval
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hle : N20_1.levelStop (c p) 0 N r ≤ t := (N20_1.levelStop_le_iff hcont hN).2 ⟨u, ⟨zero_le, hut⟩, hu⟩
  exact ⟨_, hle.trans_lt htε, h1 p hp N (hle.trans_lt hN) (N28_1Fin.allGen_shift hA _)⟩

end IGBlueprint.Lib.N56_1Fin
