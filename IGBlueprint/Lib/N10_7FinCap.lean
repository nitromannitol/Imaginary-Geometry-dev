import IGBlueprint.Lib.N10_7FinSep
import IGBlueprint.Lib.N10_7FinRst

/-!
# Node 10.7: small disks at a bank with bounded partial sums

`disk_gen`: the estimate for small disks at a bank point, when the partial sums are at least `r > -2` up to
twice the distance of the point and bounded elsewhere. `no_real`: such a point is almost surely not hit.
`ae_ready_at`: the restarted words at a random time before the end are ready.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_6Fin
open IGBlueprint.Lib.N9_3Fin (prob_chordal exp_bank)

theorem cap_gen {k : ℝ} (hk : ordinary k) {r B : ℝ} (hr : -2 < r) (hB : 0 ≤ B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (w : Word) (s : Side), w.ready →
      (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → ∀ x : ℝ, 0 < x → (∀ z ∈ Ico 0 (2 * x), r ≤ w.cum s z) →
        ∀ h ∈ Ioo (0 : ℝ) (1 / 8), (chordal k w).real
          {c | (c.finiteTrace ∩ ball ((s.sign * x : ℝ) : ℂ) (h * x)).Nonempty} ≤ C * h ^ a := by
  obtain ⟨a, ha, h1⟩ := N10_1.uniform_cap_estimate k r (-B) hk hr
  obtain ⟨C, hC, hcap⟩ := h1 B hB
  refine ⟨a, C, ha, hC, fun w s hw hb x hx hin h hh => ?_⟩
  have e0 : ∀ t : ℝ, N9_2.approaches x t = {c | (c.finiteTrace ∩ ball (x : ℂ) (t * x)).Nonempty} :=
    fun t => by rw [N9_2.approaches, abs_of_pos hx]
  cases s
  · have h2 := hcap w.swap (N5_4.swap_ready w hw)
      (fun z hz => by rw [N5_4.cum_swap_left]; exact (abs_le.1 (hb _ z hz)).2) x hx
      (fun z hz => by rw [N15_3.cum_swap_right]; exact hin z hz)
      (fun z hz => by rw [N15_3.cum_swap_right]; exact (abs_le.1 (hb _ z (by linarith))).1) h hh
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
    have hb' : ∀ z : ℂ, z ∈ ball (x : ℂ) (h * x) ↔ -(star z) ∈ ball ((-1 * x : ℝ) : ℂ) (h * x) := by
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
      exact ⟨-(star z), (key _).2 (by rw [e]; exact hz1), (hb' _).2 (by rw [e]; exact hz2)⟩
    · rintro ⟨z, hz1, hz2⟩
      exact ⟨-(star z), (key z).1 hz1, (hb' z).1 hz2⟩
  · have h2 := hcap w hw (fun z hz => (abs_le.1 (hb _ z hz)).2) x hx (fun z hz => hin z hz)
      (fun z hz => (abs_le.1 (hb _ z (by linarith))).1) h hh
    rw [e0] at h2
    simpa [Side.sign] using h2

/-- **The small disks at a bank point.** -/
theorem disk_gen {k : ℝ} (hk : ordinary k) {r B : ℝ} (hr : -2 < r) (hB : 0 ≤ B) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (w : Word) (s : Side), w.ready →
      (∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) → ∀ x : ℂ, x.im = bankCoord s →
        (∀ z ∈ Ico 0 (2 * Real.exp x.re), r ≤ w.cum s z) →
        ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C * h ^ a := by
  obtain ⟨a, C, ha, hC, hcap⟩ := cap_gen hk hr hB
  refine ⟨a, C * 2 ^ a + 16 ^ a, ha, by positivity, fun w s hw hb x hx hin h hh => ?_⟩
  have hP := prob_chordal hk hw
  have hha : 0 < h ^ a := Real.rpow_pos_of_pos hh.1 a
  by_cases hs : 2 * h < 1 / 8
  · have h1 := hcap w s hw hb (Real.exp x.re) (Real.exp_pos _) hin (2 * h) ⟨by linarith [hh.1], hs⟩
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

/-- **A bank point is almost surely not hit.** -/
theorem no_real {k : ℝ} (hk : ordinary k) {r B : ℝ} (hr : -2 < r) (hB : 0 ≤ B) {w : Word} {s : Side}
    (hw : w.ready) (hb : ∀ σ z, 0 ≤ z → |w.cum σ z| ≤ B) {x : ℝ} (hx : 0 < x)
    (hin : ∀ z ∈ Ico 0 (2 * x), r ≤ w.cum s z) :
    ∀ᵐ c ∂chordal k w, realPt (s.sign * x) ∉ c.trace := by
  obtain ⟨a, C, ha, hC, hcap⟩ := cap_gen hk hr hB
  have hP := prob_chordal hk hw
  rw [ae_iff]
  have h1 : ∀ h ∈ Ioo (0 : ℝ) (1 / 8),
      (chordal k w).real {c | ¬ realPt (s.sign * x) ∉ c.trace} ≤ C * h ^ a := fun h hh => by
    refine (measureReal_mono ?_).trans (hcap w s hw hb x hx hin h hh)
    exact fun c hc => ⟨((s.sign * x : ℝ) : ℂ), not_not.1 hc, mem_ball_self (mul_pos hh.1 hx)⟩
  have h2 : Tendsto (fun h : ℝ => C * h ^ a) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h3
    simpa using (h3.mono_left nhdsWithin_le_nhds).const_mul C
  have h4 : (chordal k w).real {c | ¬ realPt (s.sign * x) ∉ c.trace} ≤ 0 :=
    ge_of_tendsto h2 (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with h hh using h1 h hh)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h4 measureReal_nonneg)

/-- **The restarted words are ready.** -/
theorem ae_ready_at {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) {T : Stage → ℝ≥0}
    (hT : Measurable T) {E : Set Stage} (hE : MeasurableSet E) (hTE : ∀ a ∈ E, (T a : ℝ≥0∞) < a.life) :
    ∀ᵐ a ∂stageLaw k w, a ∈ E → (a.reword w (T a)).ready := by
  set Q : Set ((Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)) :=
    {p | InteractingSLE.IsOrderedForceWord p.1 p.2 ∧
      ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 p.1 p.2} with hQ
  have hQm : MeasurableSet Q :=
    N15_1M.measurableSet_ordered.inter (N15_1M.measurableSet_threshold w.ρL w.ρR).compl
  have key : ∀ᵐ a ∂stageLaw k w, a ∈ ContStage ∧ (a ∈ E → cSt w T a ∈ Q) := by
    obtain ⟨e, X, ⟨hXm, ⟨F, Bm, hEv⟩, hfrz⟩, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
      Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
    have hGm : MeasurableSet {a : Stage | a ∈ ContStage ∧ (a ∈ E → cSt w T a ∈ Q)} := by
      have e1 : {a : Stage | a ∈ ContStage ∧ (a ∈ E → cSt w T a ∈ Q)} =
          ContStage ∩ (Eᶜ ∪ cSt w T ⁻¹' Q) := by
        ext a
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [e1]
      exact measurableSet_contStage.inter (hE.compl.union (measurable_cSt w hT hQm))
    rw [← hlaw, ae_map_iff hXm.aemeasurable hGm]
    filter_upwards [hfrz, hEv.2.2.2.2.2] with ω h1 h2
    have hc : X ω ∈ ContStage := ⟨h1.1.1, h1.1.2.1⟩
    refine ⟨hc, fun ha => ?_⟩
    rw [cSt_eq w T hc]
    exact N15_1M.ready_reword_iff.1 (N15_1M.ready_reword_of_path h2 (hTE _ ha))
  filter_upwards [key] with a ha haE
  have h1 := ha.2 haE
  rw [cSt_eq w T ha.1] at h1
  exact N15_1M.ready_reword_iff.2 h1

end IGBlueprint.Lib.N10_7Fin
