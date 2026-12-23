import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_1FinRst
import IGBlueprint.Lib.N38_6FinStart

/-!
# Node 56.6: from the plane ray to early restarts from every start (`AllStep`)

As in 38.6 and 56.1, for each property of the driver which is invariant under turns; no measurability is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N73_1Fin (fut measurable_fut fut_radial wp_given stP st word stP_past)
open IGBlueprint.Lib.N56_1Fin (ae_inward gap_law ae_turn exists_full tn Tn measurable_Tn restart_mem ae_W_zero Tn_of Tn_tn)
open IGBlueprint.Lib.N38_6Fin (early gap_moves)
open IGBlueprint.Lib.RadSew (shiftW)

variable {q ρ μ : ℝ}

/-- **Almost every initial gap.** -/
theorem all_gaps {p : Angle → Prop} (hp : Inv p) (hq : 0 < q) (hρ : -2 < ρ) (h : ∀ᵐ a ∂wpLaw q ρ μ, p (a.inward 0).W) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w x, p r.W := by
  have hpi := Real.pi_pos
  have hP := N73_1Fin.wp_law μ hq hρ
  have := hP.1
  have hgen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated := hP.2.1.mono fun _ h => h.1
  obtain ⟨S, hS, hSD, hS0⟩ := exists_full (ae_inward (p := fun r => p r.W) hq hρ h)
  have hG := wp_given (μ := μ) hq hρ 0
  have h1 := hG.2.2.2.2 univ _ MeasurableSet.univ hS.compl
  have h2 : wpLaw q ρ μ {a | a.past 0 ∈ univ ∧ a.inward 0 ∈ Sᶜ} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hG.2.1 hS.compl] at hS0
    exact measure_mono_null (fun a ha => ha.2) hS0
  rw [h2, preimage_univ, Measure.restrict_univ] at h1
  have hst0 : Measurable fun a : PlaneRay => st 0 a := N73_1Fin.measurable_st 0
  have hkm : Measurable fun z : ℂ × ℝ => fut q ρ μ z Sᶜ := (Measure.measurable_coe hS.compl).comp (measurable_fut hq hρ)
  have h3 : ∀ᵐ a ∂wpLaw q ρ μ, fut q ρ μ (st 0 a) Sᶜ = 0 := by
    have h4 : ∫⁻ a, fut q ρ μ (st 0 a) Sᶜ ∂wpLaw q ρ μ = 0 := by
      rw [h1]
      refine lintegral_congr fun a => ?_
      show _ = fut q ρ μ (stP 0 (a.past 0)) _
      rw [stP_past a le_rfl]
    exact (lintegral_eq_zero_iff (hkm.comp hst0)).1 h4
  -- from the state to the gap
  have h5 : ∀ᵐ a ∂wpLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - a.X 0), p r.W := by
    filter_upwards [h3, hgen] with a ha hg
    have hX : a.X 0 ∈ Icc 0 (2 * π) := N73_1Fin.mem_Icc_of_generated hg 0
    set v : ℝ := -(st 0 a).1.arg with hv
    have hx' : 2 * π - a.X 0 ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    have e : v - a.X 0 + 2 * π - v = 2 * π - a.X 0 := by ring
    have h6 := N28_1Fin.radial_reciprocal_map (q := q) (μ := -μ) (w := v) (v := v - a.X 0) hρ (by rw [e]; exact hx')
    rw [e] at h6
    rw [fut_radial hq hρ hX] at ha
    refine ae_turn hq hρ hx' (w := v) (p := fun r => p r.W) (fun c r h1 h2 h3 => hp r.W c h1 h2 h3) ?_
    have hS' : MeasurableSet (N20_1R.Sh (-(2 * π)) ⁻¹' S) := N20_1R.measurable_Sh _ hS
    have h7 : ∀ᵐ r ∂OneRadial q ρ (-μ) v (2 * π - a.X 0), r ∈ N20_1R.Sh (-(2 * π)) ⁻¹' S := by
      rw [← h6]
      refine (ae_map_iff (N20_1R.measurable_Sh _).aemeasurable hS').2 ?_
      refine (measure_eq_zero_iff_ae_notMem.1 ha).mono fun r hr => ?_
      show N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) r) ∈ S
      rw [N20_1R.Sh_Sh]; exact not_not.1 hr
    filter_upwards [h7, N23_1Fin.ae_allGen (w := v) (μ := -μ) hq hρ hx'] with r h8 h9
    exact hSD (N20_1R.Sh (-(2 * π)) r) h8
  have hXm : Measurable fun a : PlaneRay => a.X 0 := measurable_snd.comp hst0
  have h6 : ∀ᵐ y ∂gapLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - y), p r.W := by
    obtain ⟨-, -, -, -, S, mS, bS, Q, hQ, f, hf, he⟩ := N73_1Fin.exists_disint μ hq hρ
    rw [← gap_law hq hρ]
    rw [he] at h5 ⊢
    rw [Measure.map_map hXm hf]
    exact N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std Q) (hXm.comp hf).aemeasurable (N24_2Fin.stdAe_std _)
      (ae_of_ae_map hf.aemeasurable h5)
  have h7 := (N38_6Fin.restrict_ac_gapLaw μ hq hρ).ae_le h6
  rw [ae_restrict_iff' measurableSet_Ioo]
  have h7' := (ae_restrict_iff' measurableSet_Ioo).1 h7
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume (2 * π)).ae h7'] with x hx hxm
  have h9 := hx ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
  rwa [sub_sub_cancel] at h9

/-- A measurable set of good paths, for all start angles. -/
theorem full_set {pr : Angle → Prop} (hp : Inv pr) (hq : 0 < q) (hρ : -2 < ρ) {x : ℝ} (hx : x ∈ Icc 0 (2 * π))
    (h : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, pr r.W) :
    ∃ S : Set Radial, MeasurableSet S ∧ (∀ r ∈ S, AllGen r.W → pr r.W) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ S := by
  have h0 : ∀ᵐ r ∂OneRadial q ρ μ 0 x, r.W 0 = 0 ∧ pr r.W ∧ AllGen r.W := by
    filter_upwards [h 0, N23_1Fin.ae_allGen (w := 0) (μ := μ) hq hρ hx, ae_W_zero (w := 0) (μ := μ) hq hρ hx] with r h1 h2 h3
    exact ⟨h3, h1, h2⟩
  obtain ⟨M, hM, hMD, hM0⟩ := exists_full h0
  refine ⟨Tn ⁻¹' M, measurable_Tn hM, fun r hr hA => ?_, fun w => ?_⟩
  · obtain ⟨-, h2, h3⟩ := hMD _ hr
    have h4 := hp (Tn r).W (r.W 0) h3
    have e : (fun t => r.W 0 + (Tn r).W t) = r.W := funext fun t => by simp only [Tn, tn]; ring
    rw [e] at h4
    exact h4 hA h2
  · refine ae_turn (p := fun r => r ∈ Tn ⁻¹' M) hq hρ hx (w := 0) (fun c r _ _ h => ?_) ?_ w
    · show Tn (tn c r) ∈ M; rw [Tn_tn]; exact h
    · filter_upwards [h0, measure_eq_zero_iff_ae_notMem.1 hM0] with r h1 h2
      show Tn r ∈ M
      rw [Tn_of h1.1]; exact not_not.1 h2

/-- **`AllStep` holds.** -/
theorem allStep : AllStep := by
  intro pr hpr q ρ μ₀ hq hρ hgood₀ w x hx
  have hgood := all_gaps hpr hq hρ hgood₀
  clear hgood₀
  generalize -μ₀ = μ at hgood ⊢
  have hS0 : ∀ b : ℝ, ∃ S : Set Radial, (b ∈ {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, pr r.W}) →
      MeasurableSet S ∧ (∀ r ∈ S, AllGen r.W → pr r.W) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, r ∈ S := fun b => by
    by_cases hb : b ∈ {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, pr r.W}
    · obtain ⟨S, h⟩ := full_set hpr hq hρ (Ioo_subset_Icc_self hb.1) hb.2
      exact ⟨S, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hb⟩
  choose S hS using hS0
  let A : Set ℝ := {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, pr r.W}
  have hdense : ∀ a b : ℝ, a < b → a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → ∃ c ∈ A, a < c ∧ c < b := by
    intro a b hab ha hb
    have hsub : Ioo a b ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo ha.1 hb.2
    have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hgood
    have h2 : ∀ᵐ c ∂volume.restrict (Ioo a b), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w c, pr r.W := h1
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
      N20_1.levelStop (c p) 0 N r < N → r.rest (N20_1.levelStop (c p) 0 N r) ∈ S (c p) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : c p ∈ A
    · exact (ae_all_iff.2 fun N : ℕ => restart_mem (w := w) (hS _ hp).1 hq hρ hx (b := c p) (hS _ hp).2.2 N).mono fun r h _ => h
    · exact .of_forall fun r h => absurd h hp
  filter_upwards [hrest, N38_6Fin.gap_moves (w := w) (μ := μ) hq hρ hx, N23_1Fin.ae_allGen (w := w) (μ := μ) hq hρ hx]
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
  exact ⟨_, hle.trans_lt htε, (hS _ hp).2.1 _ (h1 p hp N (hle.trans_lt hN)) (N28_1Fin.allGen_shift hA _)⟩

end IGBlueprint.Lib.N56_6Fin
