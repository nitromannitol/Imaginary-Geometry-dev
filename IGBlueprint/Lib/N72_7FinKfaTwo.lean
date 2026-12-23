import IGBlueprint.Lib.N72_7FinKfaDefs
import IGBlueprint.Lib.N72_3FinRooRst
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N72_7FinFlkTrn

/-!
# Node 72.7, `FlankA`: `LeaveStep`

`full_ret`: with force at the gap `2π` the path does not come back to its root (reflection of `Nr.ret` of 72.3). `leaveStep`: the strong Markov property at the first time with gap `2π`
after a rational time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop obs_oneGap visitStop_val visitStop_le_iff)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr nearStep law_Tn)
open IGBlueprint.Lib.N56_1Fin (Tn measurable_Tn)
open IGBlueprint.Lib.RadSew (shiftW)

/-- The path does not come back to its root. -/
def Ner (W : Angle) : Prop := ∀ v : ℝ≥0, 0 < v → radialTip W v ≠ cis (W 0)

/-- **Force at the gap `2π`: no return to the root.** -/
theorem full_ret {K c μ w : ℝ} (hK : 4 < K) (h1 : crit K ≤ c) (h2 : c < avoid K) : ∀ᵐ r ∂OneRadial K c μ w (2 * π), Ner r.W := by
  have hK0 : 0 < K := by linarith
  have hc : -2 < c := by unfold crit at h1; linarith
  have hx : (2 * π : ℝ) ∈ Icc 0 (2 * π) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have h3 : ∀ᵐ r ∂OneRadial K c μ w (2 * π), Ner (fun t => -r.W t) ∧ AllGen fun t => -r.W t := by
    refine N56_1Fin.ae_reflect_gap (p := fun W _ => Ner W ∧ AllGen W) hK0 hc hx ?_
    rw [sub_self]
    exact (nearStep K c (-μ) (-w) hK h1 h2).mono fun r h => ⟨h.ret, h.gen⟩
  filter_upwards [h3] with r ⟨h4, h5⟩ v hv he
  have h6 : AllGen r.W := by simpa using N66_2Fin.allGen_neg h5
  refine h4 v hv ?_
  rw [N20_2.radialTip_neg (h6.gen0 v) (h5.gen0 v), he, N20_2.cis_neg_eq_conj]

theorem ner_turn {W : Angle} (hA : AllGen W) (c : ℝ) (h : Ner fun s => c + W s) : Ner W := fun v hv he => by
  refine h v hv ?_
  rw [N61_2Fin.tip_rot hA.cont (hA.gen0 v) c, he, ← N61_2Fin.cis_add]

/-- **`LeaveStep`.** -/
theorem leaveStep : LeaveStep := by
  intro K μ hK
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have h2 : crit K < avoid K := by unfold crit avoid; linarith
  have h00 : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have hx : (2 * π : ℝ) ∈ Icc 0 (2 * π) := ⟨Real.two_pi_pos.le, le_rfl⟩
  have hl : (CircleWord.one 0 0 (crit K)).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) h00 hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have ho := hcl.ord
  have hk := hcl.not_killed he
  have hP : IsProbabilityMeasure (radial K μ (.one 0 0 (crit K))) := N24_2Fin.prob_radial hK0 ho
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 (full_ret (μ := μ) (w := 0) hK le_rfl h2))
  have hcuts := ae_radial_live_cuts (μ := μ) hK0 ho hk
  let R : Set Rec := {z | ∃ w, z.2.2 = .one w (w + 2 * π) (crit K)}
  let N : Set (Rec × Radial) := {x | Tn x.2 ∈ N₀}
  have hN : MeasurableSet N := (measurable_Tn.comp measurable_snd) hN₂
  have h0 : ∀ z ∈ R, ∀ᵐ f ∂radial K μ z.2.2, (z, f) ∉ N := fun z ⟨w, hw⟩ => by
    rw [hw]
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    have := law_Tn (μ := μ) hK0 hc hx w hN₂
    rw [hN₃] at this; exact this
  have hM : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), ∀ (u : ℚ) (n : ℕ), (visitStop Radial.oneGap (2 * π) (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r : ℝ≥0∞) < r.life →
      r.record (.one 0 0 (crit K)) (visitStop Radial.oneGap (2 * π) (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r) ∈ R →
      (r.record (.one 0 0 (crit K)) (visitStop Radial.oneGap (2 * π) (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r),
        r.rest (visitStop Radial.oneGap (2 * π) (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r)) ∉ N := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro n
    have hτ : RecordStop (radial K μ (.one 0 0 (crit K))) Radial.past (visitStop Radial.oneGap (2 * π) (u : ℝ).toNNReal (max (u : ℝ).toNNReal n)) :=
      recordStop_visitStop obs_oneGap (hcuts.mono fun r h => (h.1.2 0).sub h.1.1) _ (le_max_left _ _)
    exact ae_imp_of_ae_restrict (giv_out (radialMarkov_all (μ := μ) hK0 ho _ hτ).2 hN h0)
  have hw : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), N47_2Fin.Whole r ∧ AllGen r.W := by
    have := Roo.ae_whole (μ := μ) (w := 0) hK0 hc h00
    unfold OneRadial at this; rwa [add_zero] at this
  filter_upwards [hM, hcuts, hw] with r a4 a5 ⟨a3, hA⟩ u σ hu hne hσ
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hu)
  have hvc : (((v : ℝ).toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ (u.2.trans hv1.le)
  have huv : u ≤ (v : ℝ).toNNReal := NNReal.coe_le_coe.1 (by rw [hvc]; exact hv1.le)
  have hvσ : (v : ℝ).toNNReal < σ := NNReal.coe_lt_coe.1 (by rw [hvc]; exact hv2)
  obtain ⟨n, hn⟩ := exists_nat_gt σ
  have hc' : Continuous r.oneGap := (a5.1.2 0).sub a5.1.1
  have e : visitStop Radial.oneGap (2 * π) (v : ℝ).toNNReal (max (v : ℝ).toNNReal n) r = σ := by
    have hnm : σ < max (v : ℝ).toNNReal n := hn.trans_le (le_max_right _ _)
    refine le_antisymm ((visitStop_le_iff hc' hnm).2 ⟨σ, ⟨hvσ.le, le_rfl⟩, hσ⟩) (not_lt.1 fun hlt => ?_)
    exact hne _ ⟨huv.trans (N35_2Fin.le_visitStop (le_max_left _ _)), hlt⟩ (visitStop_val hc' (hlt.trans hnm))
  have a6 := a4 v n (by rw [a3.life]; exact ENNReal.coe_lt_top)
  rw [e] at a6
  have h7 : Ner (Tn (r.rest σ)).W := by
    by_contra h1
    refine a6 ⟨r.W σ, ?_⟩ (hN₁ h1)
    have h8 : r.V 0 σ = r.W σ + 2 * π := by have : r.V 0 σ - r.W σ = 2 * π := hσ; linarith
    rw [← h8]; exact RMk.atCut_one r 0 0 (crit K) σ
  have hA' : AllGen (r.rest σ).W := N28_1Fin.allGen_shift hA _
  have h9 := ner_turn hA' (-(r.rest σ).W 0) h7
  intro v hv
  have h10 := h9 v hv
  rwa [show (r.rest σ).W 0 = r.W σ from by show r.W (σ + 0) = _; rw [add_zero]] at h10

end IGBlueprint.Lib.N72_7Fin.Kfa
