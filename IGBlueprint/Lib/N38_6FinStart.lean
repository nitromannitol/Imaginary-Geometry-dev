import IGBlueprint.Lib.N38_6FinGap
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.RMkMarkov
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.N20_1LevelStop
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# Node 38.6: early restarts from a good gap

The gap is not constant near the start (`gap_moves`): at an end since it does not stay there, inside since the Brownian path
is not linear. So it takes the values of an interval before any `ε > 0`, among them good ones. At the first time at a good
value the path restarts from a good gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw IGBlueprint.Lib.LbFin
open IGBlueprint.Lib.RadSew (shiftW)

variable {q ρ μ w x : ℝ}

/-- The Brownian path is not linear near the start. -/
theorem brownian_double {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {δ : ℝ≥0} (hδ : 0 < δ) : ∀ᵐ ω ∂P, B (δ + δ) ω ≠ 2 * B δ ω := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hi := hB.toIsPreBrownianReal.indepFun_shift δ
  have hi' : IndepFun (fun ω => B (δ + δ) ω - B δ ω) (B δ) P :=
    hi.comp (measurable_pi_apply δ) (measurable_pi_apply (⟨δ, mem_Iic.2 le_rfl⟩ : Iic δ))
  have hm1 : AEMeasurable (fun ω => B (δ + δ) ω - B δ ω) P := (hB.toIsPreBrownianReal.aemeasurable _).sub (hB.toIsPreBrownianReal.aemeasurable _)
  have hm2 : AEMeasurable (B δ) P := hB.toIsPreBrownianReal.aemeasurable _
  have hlaw := (hB.hasLaw_eval δ).map_eq
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hm1 hm2).1 hi'
  have hna : NullSingletonClass (P.map (B δ)) := by rw [hlaw]; exact nullSingletonClass_gaussianReal hδ.ne'
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h1 : ∀ᵐ p ∂(P.map fun ω => (B (δ + δ) ω - B δ ω, B δ ω)), p.1 ≠ p.2 := by
    rw [hprod]
    refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2) hS.compl).2 (.of_forall fun u => ?_)
    rw [ae_iff]
    refine measure_mono_null (t := {u}) (fun v hv => ?_) (measure_singleton _)
    exact (not_not.1 hv).symm
  filter_upwards [ae_of_ae_map (hm1.prodMk hm2) h1] with ω hω he
  exact hω (by show B (δ + δ) ω - B δ ω = B δ ω; rw [he]; ring)

/-- The times used below. -/
def early (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem early_pos (n : ℕ) : 0 < early n := by unfold early; positivity

/-- **The gap is not constant near the start.** -/
theorem gap_moves (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap ∧ r.oneGap 0 = x ∧ (∀ t, r.oneGap t ∈ Icc 0 (2 * π)) ∧
      ∀ n, ∃ t ≤ early n + early n, r.oneGap t ≠ x := by
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  have hBc := RadTransfer.continuous_canonBM0
  refine RadTransfer.ae_radial_of_ae hq hρ hx hB hP0
    (p := fun r => Continuous r.oneGap ∧ r.oneGap 0 = x ∧ (∀ t, r.oneGap t ∈ Icc 0 (2 * π)) ∧
      ∀ n, ∃ t ≤ early n + early n, r.oneGap t ≠ x) ?_
  filter_upwards [ae_iff.2 (measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0 hBc hρ hx),
    ae_all_iff.2 fun n => brownian_double hB (early_pos n)] with f hf hbf
  have hg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf
  have e : (radProc q ρ μ w x RadTransfer.canonBM0 f).oneGap = gapPath q ρ μ x RadTransfer.canonBM0 f := by
    funext t; rw [radProc_of_mem hf, LbFin.oneGap_build]
  rw [e]
  set G := gapPath q ρ μ x RadTransfer.canonBM0 f with hG
  obtain ⟨hc, hI, hno, heq⟩ := hg
  refine ⟨hc, ?_, hI, fun n => ?_⟩
  · have := heq 0
    rw [cotInt_zero] at this
    simpa [RadTransfer.canonBM0_zero] using this
  by_contra! hcon
  set d := early n with hd
  have hd0 : (0 : ℝ) < d := early_pos n
  have hx' : x ∈ Ioo 0 (2 * π) := by
    have h1 := (hno (d + d)).1
    rw [ae_restrict_iff' measurableSet_Icc] at h1
    by_contra hxn
    have h2 : volume (Icc (0 : ℝ) ((d + d : ℝ≥0) : ℝ)) = 0 := by
      refine measure_mono_null (fun u hu => ?_) (ae_iff.1 h1)
      intro h3
      have h4 := h3 hu
      rw [hcon u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)] at h4
      exact hxn h4
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h2
    push_cast at h2
    linarith
  have hcot : ∀ t ≤ d + d, cotInt G t = t * Real.cot (x / 2) := fun t ht => by
    unfold cotInt
    have h1 : ∫ u in (0 : ℝ)..t, Real.cot (G u.toNNReal / 2) = ∫ _ in (0 : ℝ)..t, Real.cot (x / 2) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      show Real.cot (G u.toNNReal / 2) = Real.cot (x / 2)
      rw [hcon u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)]
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h1 := heq d
  have h2 := heq (d + d)
  rw [hcot d le_self_add, hcon d le_self_add] at h1
  rw [hcot (d + d) le_rfl, hcon (d + d) le_rfl] at h2
  push_cast at h2
  have h3 : Real.sqrt q * (RadTransfer.canonBM0 (d + d) f - 2 * RadTransfer.canonBM0 d f) = 0 := by linarith
  exact hbf n (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Real.sqrt_pos.2 hq).ne'))

/-- **The restart at the first time at a good gap.** -/
theorem restart_at {S : Set Angle} (hS : MeasurableSet S) (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {b : ℝ}
    (hb : ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, r.W ∈ S) (T : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, N20_1.levelStop b 0 T r < T → shiftW r.W (N20_1.levelStop b 0 T r) ∈ S := by
  have hc : ∀ᵐ r ∂OneRadial q ρ μ w x, Continuous r.oneGap := (gap_moves hq hρ hx).mono fun r h => h.1
  have hτ := N20_1.recordStop_levelStop hc b (zero_le : (0 : ℝ≥0) ≤ T)
  have hG := RMk.markov_given (w := w) (μ := μ) hq hρ hx _ hτ
  have hprob : IsProbabilityMeasure (radial q μ (CircleWord.one w (w + x) ρ)) := N20_1G.prob (w := w) (μ := μ) hρ hx
  rw [Measure.restrict_eq_self_of_ae_mem] at hG
  swap
  · filter_upwards [N20_1G.good (w := w) (μ := μ) hq hρ hx] with r hr
    show (N20_1.levelStop b 0 T r : ℝ≥0∞) < r.life
    rw [hr.1]; exact ENNReal.coe_lt_top
  have h := N8_1Fin.ae_of_given hG (E := {p | p.1.1 < T → p.2.W ∈ S}) (by
    refine measurableSet_setOfPred.2 (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const)
    · exact measurableSet_setOfPred.1 ((N20_1R.measurable_W.comp measurable_snd) hS)) (by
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

/-- **`StartStep` holds.** -/
theorem startStep : StartStep := by
  intro q ρ μ m hq hρ hgood w x hx
  obtain ⟨S, hS, hSm⟩ := exists_mul_set m
  let A : Set ℝ := {b | b ∈ Ioo 0 (2 * π) ∧ ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w b, Mul r.W m}
  have hdense : ∀ a b : ℝ, a < b → a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) → ∃ c ∈ A, a < c ∧ c < b := by
    intro a b hab ha hb
    have hsub : Ioo a b ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo ha.1 hb.2
    have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hgood
    have h2 : ∀ᵐ c ∂volume.restrict (Ioo a b), ∀ w, ∀ᵐ r ∂OneRadial q ρ μ w c, Mul r.W m := h1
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
      N20_1.levelStop (c p) 0 N r < N → shiftW r.W (N20_1.levelStop (c p) 0 N r) ∈ S := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : c p ∈ A
    · refine (ae_all_iff.2 fun N : ℕ => restart_at (w := w) hS hq hρ hx (b := c p) (fun w' => ?_) N).mono fun r h _ => h
      filter_upwards [hp.2 w', N23_1Fin.ae_allGen (w := w') (μ := μ) hq hρ (Ioo_subset_Icc_self hp.1)] with r h1 h2
      exact (hSm _ h2).2 h1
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
  exact ⟨_, hle.trans_lt htε, (hSm _ (N28_1Fin.allGen_shift hA _)).1 (h1 p hp N (hle.trans_lt hN))⟩

end IGBlueprint.Lib.N38_6Fin
