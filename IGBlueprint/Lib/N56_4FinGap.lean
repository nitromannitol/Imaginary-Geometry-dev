import IGBlueprint.Lib.N56_4FinDefs
import IGBlueprint.Lib.N56_1FinGap
import IGBlueprint.Lib.N56_1FinRst

/-!
# Node 56.4: from the ray to all starts

`GapStep` and `DenStep`: the proofs of 56.1 (`N56_1FinGap`, `N56_1FinRst`) for every property `p` with `Inv p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N73_1Fin (fut measurable_fut fut_radial wp_given stP st word stP_past)
open IGBlueprint.Lib.N56_1Fin
open IGBlueprint.Lib.N38_6Fin (gap_moves early cis_mul)

variable {q ρ μ w x : ℝ} {p : Radial → Prop}

theorem inv_tn (hp : Inv p) {r : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen (tn c r).W) (h : p (tn c r)) : p r :=
  hp r _ c hA hA' rfl (fun t => by simp only [tn, ite_true]; exact cis_mul _ _) h

theorem tn_inv (hp : Inv p) {r : Radial} {c : ℝ} (hA : AllGen r.W) (hA' : AllGen (tn c r).W) (h : p r) : p (tn c r) := by
  have e : tn (-c) (tn c r) = r := by rw [tn_tn, neg_add_cancel, tn_zero]
  exact inv_tn hp (c := -c) hA' (by rw [e]; exact hA) (by rw [e]; exact h)

theorem sh_inv (hp : Inv p) {r : Radial} (hA : AllGen r.W) (h : p (N20_1R.Sh (-(2 * π)) r)) : p r := by
  refine hp r (N20_1R.Sh (-(2 * π)) r) 0 hA hA (funext fun t => (zero_add _).symm) (fun t => ?_) h
  have e : (N20_1R.Sh (-(2 * π)) r).V 0 t = r.V 0 t + -(2 * π) := by simp [N20_1R.Sh]
  have e1 : cis (-(2 * π)) = 1 := by
    have h1 := N38_6Fin.cis_mul (2 * π) (-(2 * π))
    have h2 : cis (2 * π) = 1 := by
      unfold cis; push_cast
      exact Complex.exp_two_pi_mul_I
    rw [add_neg_cancel, cis_zero', h2, one_mul] at h1
    exact h1.symm
  rw [e, N38_6Fin.cis_mul, e1, cis_zero', one_mul, mul_one]

/-- **Step 5.** -/
theorem gapStep : N56_4Fin.GapStep := by
  intro p hp q ρ μ hq hρ h
  have hpi := Real.pi_pos
  have hP := N73_1Fin.wp_law μ hq hρ
  have := hP.1
  have hgen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated := hP.2.1.mono fun _ h => h.1
  obtain ⟨S, hS, hSD, hS0⟩ := exists_full (ae_inward hq hρ h)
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
  have h5 : ∀ᵐ a ∂wpLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - a.X 0), p r := by
    filter_upwards [h3, hgen] with a ha hg
    have hX : a.X 0 ∈ Icc 0 (2 * π) := N73_1Fin.mem_Icc_of_generated hg 0
    set v : ℝ := -(st 0 a).1.arg with hv
    have hx' : 2 * π - a.X 0 ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    have e : v - a.X 0 + 2 * π - v = 2 * π - a.X 0 := by ring
    have h6 := N28_1Fin.radial_reciprocal_map (q := q) (μ := -μ) (w := v) (v := v - a.X 0) hρ (by rw [e]; exact hx')
    rw [e] at h6
    rw [fut_radial hq hρ hX] at ha
    refine ae_turn hq hρ hx' (w := v) (fun c r => tn_inv hp) ?_
    have hS' : MeasurableSet (N20_1R.Sh (-(2 * π)) ⁻¹' S) := N20_1R.measurable_Sh _ hS
    have h7 : ∀ᵐ r ∂OneRadial q ρ (-μ) v (2 * π - a.X 0), r ∈ N20_1R.Sh (-(2 * π)) ⁻¹' S := by
      rw [← h6]
      refine (ae_map_iff (N20_1R.measurable_Sh _).aemeasurable hS').2 ?_
      refine (measure_eq_zero_iff_ae_notMem.1 ha).mono fun r hr => ?_
      show N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) r) ∈ S
      rw [N20_1R.Sh_Sh]; exact not_not.1 hr
    filter_upwards [h7, N23_1Fin.ae_allGen (w := v) (μ := -μ) hq hρ hx'] with r h8 h9
    exact sh_inv hp h9 (hSD _ h8)
  have hXm : Measurable fun a : PlaneRay => a.X 0 := measurable_snd.comp hst0
  have h6 : ∀ᵐ y ∂gapLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - y), p r := by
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

/-- The good set of a good gap. -/
theorem good_set {p : Radial → Prop} (hp : Inv p) (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (h : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, p r) :
    ∃ S, MeasurableSet S ∧ (∀ r ∈ S, AllGen r.W → p r) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w x, r ∈ S := by
  have h0 : ∀ᵐ r ∂OneRadial q ρ μ 0 x, r.W 0 = 0 ∧ p r ∧ AllGen r.W := by
    filter_upwards [h 0, N23_1Fin.ae_allGen (w := 0) (μ := μ) hq hρ hx, ae_W_zero (w := 0) (μ := μ) hq hρ hx] with r h1 h2 h3
    exact ⟨h3, h1, h2⟩
  obtain ⟨M, hM, hMD, hM0⟩ := exists_full h0
  refine ⟨Tn ⁻¹' M, measurable_Tn hM, fun r hr hA => ?_, fun w => ?_⟩
  · obtain ⟨-, h2, h3⟩ := hMD _ hr
    exact inv_tn hp hA h3 h2
  · refine ae_turn (w := 0) hq hρ hx (p := fun r => r ∈ Tn ⁻¹' M) (fun c r _ _ hr => ?_) ?_ w
    · show Tn (tn c r) ∈ M
      rw [Tn_tn]; exact hr
    · refine (measure_eq_zero_iff_ae_notMem.1 hM0).mono fun r hr => ?_
      have hr' := not_not.1 hr
      show Tn r ∈ M
      rw [Tn_of (hMD _ hr').1]; exact hr'

/-- **Step 6.** -/
theorem denStep : DenStep := by
  intro P hP q ρ μ hq hρ hgood w x hx
  let A : Set ℝ := {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, P r}
  have hdense : ∀ a b : ℝ, a < b → a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → ∃ c ∈ A, a < c ∧ c < b := by
    intro a b hab ha hb
    have hsub : Ioo a b ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo ha.1 hb.2
    have h2 : ∀ᵐ c ∂volume.restrict (Ioo a b), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w c, P r :=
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
      N20_1.levelStop (c p) 0 N r < N → AllGen (r.rest (N20_1.levelStop (c p) 0 N r)).W → P (r.rest (N20_1.levelStop (c p) 0 N r)) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : c p ∈ A
    · obtain ⟨S, hS, hSD, hS1⟩ := good_set hP hq hρ (Ioo_subset_Icc_self hp.1) hp.2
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

end IGBlueprint.Lib.N56_4Fin
