import IGBlueprint.Lib.N61_3FinRed

/-!
# Node 61.3: the two fields agree near the path

`Ov`: the open set of the half-plane where the correction vanishes. `ag_ov`: the fields agree there. `mem_ov`: the points of the cap are there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric SupercriticalConformalCovariance
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N49_1Fin (hF hd_mem hd_diff lift2)
open IGBlueprint.Lib.N36_2Fin.Rad (rot bij_turn cis_add)

variable {K g m M ρ β c₀ y : ℝ} {q : Prm} {b b' : CircleWord} {v : ℂ}

/-- The correction comes out of the chart. -/
theorem uq_sub (hv : v ∈ H) (c : ℝ) {δ : ℂ → ℝ} (hδ : ContinuousOn δ (points dWin)) (y : DiskField) :
    Uq K v c (y - regular dWin δ) = Uq K v c y - regular hWin fun z => δ (cis (-c) * hd v z) := by
  have hd2 : ContinuousOn (fun z => δ (cis (-c) * z)) (points dWin) := hδ.comp (bij_turn _).1.continuousOn (bij_turn _).2.mapsTo
  unfold Uq rot hF
  rw [pull_sub (bij_turn _) continuousOn_const hδ, pull_sub (N51_1Fin.hd_conf hv) (lift2 K hv) hd2]

/-- The point of the half-plane in the coordinate of the auxiliary pole. -/
def wv (β c₀ : ℝ) (v z : ℂ) : ℂ := cis (-β) * (cis (-c₀) * hd v z)

/-- **The set where the correction vanishes.** -/
def Ov (g β c₀ : ℝ) (q : Prm) (v : ℂ) : Set ℂ := ({z | z ≠ star v} ∩ wv β c₀ v ⁻¹' {ζ | ζ ≠ 1}) ∩ (fun z => ‖gG q (dh (up g) (wv β c₀ v z))‖) ⁻¹' Iio (q.2.2.1 + 1)

theorem ov_open (hq : Ok g m M q) : IsOpen (Ov g β c₀ q v) := by
  have h1 : ContinuousOn (wv β c₀ v) {z | z ≠ star v} := by
    unfold wv hd
    exact continuousOn_const.mul (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn fun z hz => sub_ne_zero.2 hz))
  have h2 : IsOpen ({z | z ≠ star v} ∩ wv β c₀ v ⁻¹' {ζ | ζ ≠ 1}) := h1.isOpen_inter_preimage isOpen_ne isOpen_ne
  have h3 : ContinuousOn (dh (up g)) {ζ | ζ ≠ 1} := by
    unfold dh
    exact ((continuous_const.sub (continuous_id.mul continuous_const)).continuousOn).div (continuous_const.sub continuous_id).continuousOn
      fun z hz => sub_ne_zero.2 (Ne.symm hz)
  have h4 : ContinuousOn (fun z => ‖gG q (dh (up g) (wv β c₀ v z))‖) ({z | z ≠ star v} ∩ wv β c₀ v ⁻¹' {ζ | ζ ≠ 1}) :=
    ((gG_smooth hq).continuous.comp_continuousOn (h3.comp (h1.mono inter_subset_left) fun z hz => hz.2)).norm
  exact h4.isOpen_inter_preimage h2 isOpen_Iio

/-- **The two fields agree there.** -/
theorem ag_ov (hv : v ∈ H) (hg : g ∈ Ioo 0 (2 * π)) (hq : Ok g m M q) (hβ : β = b.w + g) (y : DiskField) :
    Ag (Ov g β c₀ q v) (Uq K v c₀ y) (Uq K v c₀ (y - regular dWin (dlt K g b b' q))) := by
  intro ψ hψ
  have hδ : ContinuousOn (dlt K g b b' q) (points dWin) := by rw [N33_1Fin.points_dWin]; exact dlt_cont hg hq
  rw [uq_sub hv c₀ hδ]
  have hc : ContinuousOn (fun z => dlt K g b b' q (cis (-c₀) * hd v z)) (points hWin) := by
    refine hδ.comp (continuousOn_const.mul (hd_diff hv).continuousOn) fun z hz => ?_
    rw [N33_1Fin.points_dWin]
    exact N36_2Fin.Rad.turn_mem _ (hd_mem hv hz)
  show _ = Uq K v c₀ y ψ - regular hWin _ ψ
  rw [N25_2.regular_apply (hc.locallyIntegrableOn hWin.isOpen.measurableSet)]
  have h0 : ∀ z, dlt K g b b' q (cis (-c₀) * hd v z) * ψ z = 0 := fun z => by
    by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
    · have h1 : ‖gG q (dh (up g) (wv β c₀ v z))‖ < q.2.2.1 + 1 := (hψ hz).2
      unfold dlt
      rw [← hβ, show cis (-β) * (cis (-c₀) * hd v z) = wv β c₀ v z from rfl, psi_one h1.le, sub_self, zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  simp only [h0, integral_zero, sub_zero]

/-- **The cap is there.** -/
theorem mem_ov (hv : v ∈ H) (hg : g ∈ Ioo m M) (hm : 0 < m) (hM : M < 2 * π) (hq : Ok g m M q) (hρ : ρ ≤ q.2.2.1) (hy : y ∈ Icc m M)
    (hc : c₀ = 2 * π - (β - g + y)) {ζ : ℂ} (hζ : ζ ∈ chO g β '' Reg q ρ) :
    diskToHalf v (trn c₀ (pt ζ)) = pt (dh v (cis c₀ * ζ)) ∧ dh v (cis c₀ * ζ) ∈ Ov g β c₀ q v := by
  obtain ⟨ω, hω, rfl⟩ := hζ
  have hg' : g ∈ Ioo 0 (2 * π) := ⟨hm.trans hg.1, hg.2.trans hM⟩
  have hinv : ∀ x : ℝ, ∀ z : ℂ, cis x * z = 1 → z = cis (-x) := fun x z h => by
    have h1 := congrArg (fun a => cis (-x) * a) h
    simpa only [← mul_assoc, N36_2Fin.Rad.cis_neg_mul, one_mul, mul_one] using h1
  have h1 : cis c₀ * chO g β ω ≠ 1 := fun h => by
    refine arc_avoid (β := β) hg hm hM hq hρ hω (θ := β - g + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_
    rw [hinv _ _ h, hc, show -(2 * π - (β - g + y)) = β - g + y + -(2 * π) by ring, cis_add, N49_1Fin.cis_neg, N49_1Fin.cis_two_pi, inv_one, mul_one]
  have h2 : cis (-β) * chO g β ω ≠ 1 := fun h => by
    refine arc_avoid (β := β) hg hm hM hq hρ hω (θ := β) ⟨by linarith [hg.1], by linarith [hg.2]⟩ ?_
    rw [hinv _ _ h, neg_neg]
  have h3 : hd v (dh v (cis c₀ * chO g β ω)) = cis c₀ * chO g β ω := N33_1Fin.hd_dh hv (sub_ne_zero.2 h1.symm)
  have h4 : wv β c₀ v (dh v (cis c₀ * chO g β ω)) = cis (-β) * chO g β ω := by
    unfold wv; rw [h3, ← mul_assoc (cis (-c₀)), N36_2Fin.Rad.cis_neg_mul, one_mul]
  refine ⟨by rw [trn_pt, N33_1Fin.diskToHalf_pt h1], ⟨?_, ?_⟩, ?_⟩
  · intro h
    have h5 : ‖chO g β ω‖ ≤ 1 := by
      rcases hω.1.eq_or_lt with h0 | h0
      · have h6 : ω = ((ω.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h0])
        rw [h6, chO_real hg', norm_cis]
      · exact (norm_chO hg' h0).le
    have h6 : 0 ≤ (dh v (cis c₀ * chO g β ω)).im := by
      rw [N33_1Fin.dh_im]
      refine div_nonneg (mul_nonneg (le_of_lt hv) ?_) (Complex.normSq_nonneg _)
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_cis, one_mul]
      nlinarith [norm_nonneg (chO g β ω)]
    have h7 : 0 < v.im := hv
    rw [h, show (star v).im = -v.im from Complex.conj_im v] at h6
    linarith
  · show wv β c₀ v _ ≠ 1
    rw [h4]; exact h2
  · show ‖gG q (dh (up g) (wv β c₀ v _))‖ < _
    rw [h4, dh_chO hg' hω.1]
    linarith [hω.2]

end IGBlueprint.Lib.N61_3Fin
