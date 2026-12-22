import IGBlueprint.Lib.N9_3FinJoin
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N14_1Between

/-!
# Node 9.3: one piece near an outside point

`piece_bound`: the image of a chord under an injective chart is unlikely to come close to a real point,
when the bank whose cumulative weight has no lower bound is kept away from that point. The ratio of the
two distances does not depend on the word, on the chart or on the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N9_3Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem prob_chordal {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1

/-- **The boundary estimate on either side.** -/
theorem cap_side {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (w : Word) (s : Side), w.ready → (∀ z, 0 ≤ z → w.cum s z ≤ B) →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → ∀ x : ℝ, 0 < x → ∀ h ∈ Ioo (0 : ℝ) (1 / 8),
        (chordal k w).real {c | (c.finiteTrace ∩ ball ((s.opp.sign * x : ℝ) : ℂ) (h * x)).Nonempty} ≤
          C * h ^ a := by
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  obtain ⟨a, ha, h1⟩ := N10_1.uniform_cap_estimate k (avoid k) (avoid k) hk hav
  obtain ⟨C, hC, hcap⟩ := h1 B hB
  refine ⟨a, C, ha, hC, fun w s hw hout hin x hx h hh => ?_⟩
  have e0 : ∀ t : ℝ, N9_2.approaches x t = {c | (c.finiteTrace ∩ ball (x : ℂ) (t * x)).Nonempty} :=
    fun t => by rw [N9_2.approaches, abs_of_pos hx]
  cases s
  · have h2 := hcap w hw hout x hx (fun z hz => hin z hz.1)
      (fun z hz => hin z (by linarith)) h hh
    rw [e0] at h2
    simpa [Side.opp, Side.sign] using h2
  · have h2 := hcap w.swap (N5_4.swap_ready w hw)
      (fun z hz => by rw [N5_4.cum_swap_left]; exact hout z hz) x hx
      (fun z hz => by rw [N15_3.cum_swap_right]; exact hin z hz.1)
      (fun z hz => by rw [N15_3.cum_swap_right]; exact hin z (by linarith)) h hh
    have hm : MeasurableSet (N9_2.approaches x h) := N10_1.measurableSet_approaches x h
    rw [N15_3.chordal_swap hk.1 hw.1, map_measureReal_apply
      (N1_1.measurable_cmap N1_1.iso_mirror) hm, e0] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 1
    ext c
    have key : ∀ z : ℂ, z ∈ (N1_1.cmap N1_1.iso_mirror c).finiteTrace ↔ -(star z) ∈ c.finiteTrace := by
      intro z
      constructor
      · rintro ⟨t, ht, e⟩
        rw [N1_3.run_cmap] at e
        refine ⟨t, ht, ?_⟩
        rw [← N1_1.mirror_mirror (c.run t), e, N1_1.mirror_pt]
      · rintro ⟨t, ht, e⟩
        refine ⟨t, ht, ?_⟩
        rw [N1_3.run_cmap, e, N1_1.mirror_pt]
        congr 1
        simp
    have hb : ∀ z : ℂ, z ∈ ball (x : ℂ) (h * x) ↔ -(star z) ∈ ball ((-1 * x : ℝ) : ℂ) (h * x) := by
      intro z
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
      have e : -(star z) - ((-1 * x : ℝ) : ℂ) = -(star (z - (x : ℂ))) := by
        simp
        ring
      rw [e, norm_neg, norm_star]
    show (c.finiteTrace ∩ ball ((-1 * x : ℝ) : ℂ) (h * x)).Nonempty ↔
      ((N1_1.cmap N1_1.iso_mirror c).finiteTrace ∩ ball (x : ℂ) (h * x)).Nonempty
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have e : -(star (-(star z))) = z := by simp
      exact ⟨-(star z), (key _).2 (by rw [e]; exact hz1), (hb _).2 (by rw [e]; exact hz2)⟩
    · rintro ⟨z, hz1, hz2⟩
      exact ⟨-(star z), (key z).1 hz1, (hb z).1 hz2⟩

/-- **The small disks at the bank.** -/
theorem disk_side {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) : ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (w : Word) (s : Side), w.ready → (∀ z, 0 ≤ z → w.cum s z ≤ B) →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → ∀ x : ℂ, x.im = bankCoord s.opp →
        ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C * h ^ a := by
  obtain ⟨a, C, ha, hC, hcap⟩ := cap_side hk hB
  refine ⟨a, C * 2 ^ a + 16 ^ a, ha, by positivity, fun w s hw hout hin x hx h hh => ?_⟩
  have hP := prob_chordal hk hw
  have hha : 0 < h ^ a := Real.rpow_pos_of_pos hh.1 a
  by_cases hs : 2 * h < 1 / 8
  · have h1 := hcap w s hw hout hin (Real.exp x.re) (Real.exp_pos _) (2 * h) ⟨by linarith [hh.1], hs⟩
    calc (chordal k w).real {c | enters c (ball x h)} ≤ _ := measureReal_mono ?_
      _ ≤ _ := h1
      _ ≤ _ := ?_
    · rintro c ⟨z, ⟨-, hz⟩, hzb⟩
      refine ⟨Complex.exp z, hz, ?_⟩
      rw [← exp_bank hx, mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hzb
      have e : Complex.exp z - Complex.exp x = Complex.exp x * (Complex.exp (z - x) - 1) := by
        rw [mul_sub, ← Complex.exp_add, mul_one]
        congr 2
        ring
      have h2 := Complex.norm_exp_sub_one_le (x := z - x) (by linarith [hh.2])
      rw [e, norm_mul, Complex.norm_exp]
      have h3 := Real.exp_pos x.re
      nlinarith
    · rw [Real.mul_rpow (by norm_num) hh.1.le]
      have : 0 ≤ (16 : ℝ) ^ a * h ^ a := by positivity
      nlinarith
  · have h1 : (1 : ℝ) ≤ 16 ^ a * h ^ a := by
      rw [← Real.mul_rpow (by norm_num) hh.1.le]
      exact Real.one_le_rpow (by linarith) ha.le
    have h2 : 0 ≤ C * 2 ^ a * h ^ a := by positivity
    calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ _ := by linarith [add_mul (C * 2 ^ a) (16 ^ a) (h ^ a)]

/-- A continuous compactly supported function extended by `0` at the pole. -/
def ext (u : ℂ → ℝ) (p : Sph) : ℝ := p.elim 0 u

theorem continuous_ext {u : ℂ → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) :
    Continuous (ext u) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    rw [Filter.coclosedCompact_eq_cocompact]
    exact hc.is_zero_at_infty
  | coe z => exact OnePoint.continuousAt_coe.2 hu.continuousAt

theorem exp_inj : InjOn Complex.exp Sopen := by
  intro z hz w hw h
  have h1 := congrArg Complex.log h
  rwa [Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le,
    Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2.le] at h1

/-- **The test of a piece.** -/
theorem exists_test {E : ℝ} (hE : 0 < E) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ {Φ : SphereMap} {s : Side} {x r : ℝ}, Cht Φ → 0 < r →
      (∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) →
        Φ p ∉ pt '' ball (x : ℂ) r) →
      ∃ R : StripTest, R.valid ∧ R.atBank = s.opp ∧ R.cost = E ∧ R.area = nearArea Φ x (η * r) := by
  obtain ⟨η, h0, h1, hu⟩ := exists_cut hE
  refine ⟨η / 2, by positivity, by linarith, fun {Φ s x r} hΦ hr hout => ?_⟩
  obtain ⟨u, us, uc, u1, u0, uE⟩ := hu (x : ℂ) (r / 2) (by positivity)
  have hv : η / 2 * r < r := by nlinarith
  have hfc : ContinuousOn (fun z => ext u (Φ (logPoint z))) Sclosed :=
    (continuous_ext us.continuous uc).comp_continuousOn (continuousOn_read hΦ)
  have h00 : ∀ p : Sph, p ∉ pt '' ball (x : ℂ) (r / 2) → ext u p = 0 := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact u0 z fun h => hp ⟨z, h, rfl⟩
  have hb2 : pt '' ball (x : ℂ) (r / 2) ⊆ pt '' ball (x : ℂ) r :=
    image_mono (ball_subset_ball (by linarith))
  refine ⟨⟨nearArea Φ x (η / 2 * r), univ, fun z => ext u (Φ (logPoint z)), E, s.opp⟩,
    ⟨isOpen_univ, fun z hz => hz.1, isClosed_nearArea hΦ x _, hfc, ?_, ?_,
      fun z _ hz => absurd (mem_univ z) hz, ?_, joining hΦ hv hout, hE.le, ?_⟩, rfl, rfl, rfl⟩
  · rintro z ⟨-, ζ, hζ, e⟩
    show ext u (Φ (logPoint z)) = 1
    rw [← e]
    refine u1 ζ ?_
    rwa [show η * (r / 2) = η / 2 * r by ring]
  · intro z hz hzb
    refine h00 _ fun h => ?_
    rw [opp_opp] at hzb
    exact hout _ (logPoint_mem hz) (Or.inr (Or.inr (logPoint_bank hzb))) (hb2 h)
  · have hcl : IsClosed (pt '' closedBall (x : ℂ) (r / 2)) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hcb : pt '' closedBall (x : ℂ) (r / 2) ⊆ pt '' ball (x : ℂ) r :=
      image_mono (closedBall_subset_ball (by linarith))
    have near : ∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) →
        ∀ᶠ q in 𝓝[closure half] p, ext u (Φ q) = 0 := fun p hp hp' => by
      have h2 := (hΦ.cont p hp).eventually (hcl.isOpen_compl.mem_nhds fun h =>
        hout p hp hp' (hcb h))
      filter_upwards [h2] with q hq
      exact h00 _ fun h => hq (image_mono ball_subset_closedBall h)
    have n0 := near _ N17_2Chart.pt_zero_mem (Or.inl rfl)
    have n1 := near _ N17_2Chart.pole_mem (Or.inr (Or.inl rfl))
    obtain ⟨O0, hO0, hO0'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n0
    obtain ⟨O1, hO1, hO1'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
    have t0 : Tendsto (fun a : ℝ => Real.exp a) atBot (𝓝 0) := Real.tendsto_exp_atBot
    have g0 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O0 := by
      obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1
        (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0 : ℂ)) hO0)
      filter_upwards [gt_mem_nhds hδ] with ρ hρ z hz
      exact h2 (by rwa [mem_ball_zero_iff, hz])
    have g1 : ∀ᶠ ρ in atTop, ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O1 := by
      have h2 := (N9_3Fin.tendsto_pt_pole_norm).eventually hO1
      rw [eventually_comap] at h2
      filter_upwards [h2] with ρ hρ z hz using hρ z hz
    obtain ⟨b0, hb0⟩ := eventually_atBot.1 (t0.eventually g0)
    obtain ⟨b1, hb1⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually g1)
    refine ⟨max |b0| |b1|, fun z hz hzB => ?_⟩
    have hzc := logPoint_mem hz
    rcases le_total 0 z.re with h2 | h2
    · rw [abs_of_nonneg h2] at hzB
      have h3 : b1 ≤ z.re := ((le_abs_self _).trans (le_max_right _ _)).trans hzB.le
      exact hO1' ⟨hb1 _ h3 _ (Complex.norm_exp z), hzc⟩
    · rw [abs_of_nonpos h2] at hzB
      have h3 : z.re ≤ b0 := by
        have := (neg_abs_le b0)
        have := (le_max_left |b0| |b1|)
        linarith
      exact hO0' ⟨hb0 _ h3 _ (Complex.norm_exp z), hzc⟩
  · refine cut_energy (G := localCoord Φ ∘ Complex.exp) ?_ ?_ us uc ?_ uE
    · exact hΦ.diff.comp Complex.differentiable_exp.differentiableOn fun z hz => logPoint_half hz
    · exact hΦ.injH.comp exp_inj fun z hz => logPoint_half hz
    · intro z hz
      show ext u (Φ (pt (Complex.exp z))) = u (localCoord Φ (Complex.exp z))
      rw [hΦ.pt_eq (logPoint_half hz)]
      rfl

/-- **One piece near an outside point.** -/
theorem piece_bound {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ {w : Word} {s : Side} {Φ : SphereMap} {x r : ℝ}, w.ready →
      (∀ z, 0 ≤ z → w.cum s z ≤ B) → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → Cht Φ → 0 < r →
      (∀ p ∈ closure half, (p = pt 0 ∨ p = pole ∨ p ∈ s.physicalRay) →
        Φ p ∉ pt '' ball (x : ℂ) r) →
      chordal k w {c | ∃ p ∈ c.trace, Φ p ∈ pt '' closedBall (x : ℂ) (η * r)} ≤ ENNReal.ofReal ε := by
  obtain ⟨a, C, ha, hC, hdisk⟩ := disk_side hk hB
  obtain ⟨C₀, hC₀, hext⟩ := N10_2Ext.exists_ext
  obtain ⟨K, c, hK, hc, hest⟩ := N10_2.n10_2_of_ext hC₀ hext C a hC ha
  obtain ⟨E, hE0, hE1, hE⟩ : ∃ E : ℝ, 0 < E ∧ E ≤ 1 ∧ K * Real.exp (-c / E) ≤ ε := by
    have h1 : Tendsto (fun E : ℝ => K * Real.exp (-c / E)) (𝓝[>] 0) (𝓝 (K * 0)) := by
      refine (Real.tendsto_exp_atBot.comp ?_).const_mul K
      have h2 : Tendsto (fun E : ℝ => -(c * E⁻¹)) (𝓝[>] 0) atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
      refine h2.congr fun E => ?_
      rw [neg_div, div_eq_mul_inv]
    rw [mul_zero] at h1
    have h2 : ∀ᶠ E : ℝ in 𝓝[>] 0, E ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with E hE using hE.2
    obtain ⟨E, ⟨h3, h4⟩, h5⟩ := ((h1.eventually (gt_mem_nhds hε)).and h2).and self_mem_nhdsWithin
      |>.exists
    exact ⟨E, h5, h4, h3.le⟩
  obtain ⟨η, h0, h1, htest⟩ := exists_test hE0
  refine ⟨η, h0, h1, fun {w s Φ x r} hw hout hin hΦ hr hrest => ?_⟩
  have hP := prob_chordal hk hw
  obtain ⟨R, hR, hb, hcost, harea⟩ := htest hΦ hr hrest
  have h2 := (hest k w hk hw (ι := Unit) (fun _ => R) E hE0.le hE1 (fun _ => ⟨hR, ?_⟩)
    (fun i j h => absurd rfl h) (fun F => ?_)).2 hE0
  · have h3 : (chordal k w).real {c | ∃ p ∈ c.trace, Φ p ∈ pt '' closedBall (x : ℂ) (η * r)} ≤ ε := by
      refine le_trans ?_ (h2.trans hE)
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [N3_2.ae_trace hk.1 hw.1] with c hc
      rintro ⟨p, hp, hpx⟩
      have hpc := hc hp
      have hsb : pt '' closedBall (x : ℂ) (η * r) ⊆ pt '' ball (x : ℂ) r :=
        image_mono (closedBall_subset_ball (by nlinarith))
      have hp0 : p ≠ pt 0 := fun e => hrest p hpc (Or.inl e) (hsb hpx)
      have hp1 : p ≠ pole := fun e => hrest p hpc (Or.inr (Or.inl e)) (hsb hpx)
      obtain ⟨h4, h5⟩ := lg_spec hpc hp0 hp1
      refine ⟨(), lg p, ⟨h4, by show logPoint (lg p) ∈ c.trace; rwa [h5]⟩, ?_⟩
      rw [harea]
      exact ⟨h4, by rwa [h5]⟩
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h3
  · intro y _ hyb
    rw [hb] at hyb
    exact hdisk w s hw hout hin y hyb
  · calc ∑ i ∈ F, R.cost ≤ ∑ i : Unit, R.cost :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            rw [hcost]; exact hE0.le
      _ = E := by simp [hcost]

end IGBlueprint.Lib.N9_3Fin
