import IGBlueprint.Lib.N80_3FinAll
import IGBlueprint.Lib.N80_3FinRad

/-!
# Node 80.3: the step for the gaps

`gap_of`: `GapStep` from `CollarStep`, `RadialGapStep` and `ClockStep`. The clock (capacity used until the level `u` is reached) is Lipschitz
and covers the times in `(0,1)`, so a set of times of length `l` gives a set of levels of length at least `c₀ l`; then Fubini.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

/-- The field of a cut with large modulus is a probability law. -/
theorem prob_gauss (h801 : Open80_1) (h802 : Open80_2) {p : PairParameters} (hp : p.good) {M : OuterObservation} (hM : M.good)
    (hm : M.matched p) : ∃ s₀ : ℝ, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → s₀ ≤ I.modulus →
      IsProbabilityMeasure (I.gaussian p) := by
  obtain ⟨⟨c₁, s₁, -, h1⟩, -⟩ := h801 p hp M hM hm
  obtain ⟨s₂, hs₂, h3⟩ := h802 p hp M hM hm (1 / 2) ⟨by norm_num, by norm_num⟩
  set l := Real.log (1 / 2 : ℝ)⁻¹
  have hl : 0 < l := Real.log_pos (by norm_num)
  refine ⟨max s₁ (max s₂ 4), fun I i1 i2 i3 hs => ?_⟩
  have m1 := (le_max_left _ _).trans hs
  have m2 := ((le_max_left _ _).trans (le_max_right s₁ _)).trans hs
  have m3 := ((le_max_right _ _).trans (le_max_right s₁ _)).trans hs
  have h7 := (h1 I i1 i3 m1).2.1
  rw [← i3] at h7
  refine (prob_of_normal (h3 I i1 i2 i3 m2 (testCircle_of_diam i1 (h7.trans_lt (exp_small m3)))).1 ?_).2
  have h10 : l ^ 2 / I.modulus < l := by
    rw [div_lt_iff₀ (by linarith), sq]; exact mul_lt_mul_of_pos_left (by linarith) hl
  linarith

variable {p : PairParameters} {I : AnnularCut}

/-- Capacity used by the cut grown to the level `u`. -/
def used (p : PairParameters) (I : AnnularCut) (u : ℝ) (h : Fld I.window) : ℝ := (I.unselectedGrowth p u h).time - I.time

theorem used_meas {u : ℝ} (hg : I.grows p u (I.unselectedGrowth p u)) : AEMeasurable (used p I u) (I.gaussian p) := by
  have h : Measurable fun J : AnnularCut => (J.outer,J.stub,J.time,J.modulus,J.driver,J.force) := comap_measurable _
  exact (h.snd.snd.fst.comp_aemeasurable hg.1).sub_const _

/-- Measurable versions of the clock at the rational levels. -/
def usedQ (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (q : ℚ) : ℝ :=
  if hq : AEMeasurable (used p I q) (I.gaussian p) then hq.mk _ h else 0

theorem usedQ_meas (q : ℚ) : Measurable fun h => usedQ p I h q := by
  unfold usedQ
  by_cases hq : AEMeasurable (used p I q) (I.gaussian p)
  · simp only [hq, dite_true]; exact hq.measurable_mk
  · simp only [hq, dite_false]; exact measurable_const

theorem usedQ_eq {q : ℚ} (hq : AEMeasurable (used p I q) (I.gaussian p)) : ∀ᵐ h ∂I.gaussian p, usedQ p I h q = used p I q h := by
  filter_upwards [hq.ae_eq_mk] with h h1
  unfold usedQ
  simp only [hq, dite_true]
  exact h1.symm

/-- The clock facts for two levels, from the common ray and `ClockStep`. -/
theorem used_pair {s₁ c₀ w x : ℝ} {R : Fld I.window → Radial} (hD : Drives p I w x R) (hI : I.marked) (hs : s₁ + 2 ≤ I.modulus) (hs2 : 2 ≤ I.modulus)
    (hg : ∀ u ∈ Ioo 0 I.modulus, I.grows p u (I.unselectedGrowth p u))
    (hk : ∀ (I' J : AnnularCut) (e : PlaneRay), I'.marked → J.marked → I'.outer = I.outer → J.outer = I.outer → e.generated →
      I'.stub = e.prefixTo I'.time → J.stub = e.prefixTo J.time → I'.time < J.time → s₁ ≤ J.modulus →
        c₀ * (J.time - I'.time) ≤ I'.modulus - J.modulus ∧ I'.modulus - J.modulus ≤ J.time - I'.time + 1)
    {u v : ℝ} (hu : u ∈ Ioo (I.modulus - 2) I.modulus) (hv : v ∈ Ioo (I.modulus - 2) I.modulus) (huv : u < v) :
    ∀ᵐ h ∂I.gaussian p, c₀ * (used p I u h - used p I v h) ≤ v - u ∧ used p I v h < used p I u h ∧
      c₀ * used p I u h ≤ I.modulus - u ∧ I.modulus - u - 1 ≤ used p I u h := by
  have hu0 : u ∈ Ioo 0 I.modulus := ⟨by linarith [hu.1], hu.2⟩
  have hv0 : v ∈ Ioo 0 I.modulus := ⟨by linarith [hv.1], hv.2⟩
  filter_upwards [hD.2.2.2.2 u hu0 v ⟨huv.le, hv.2⟩, (hg u hu0).2.1, (hg v hv0).2.1] with h ⟨e, e1, e2, _, e3, e4, e5, _⟩ ⟨A, _, a1⟩ ⟨B, _, b1⟩
  obtain ⟨a2, a3, a4, a5, -⟩ := a1
  obtain ⟨b2, b3, b4, b5, -⟩ := b1
  have h1 := (hk _ _ e b3 a3 b2 a2 e1 e4 e3 (e5 huv) (by rw [a4]; linarith [hu.1])).1
  have h2 := hk _ _ e hI a3 rfl a2 e1 e2 e3 a5 (by rw [a4]; linarith [hu.1])
  rw [a4, b4] at h1
  rw [a4] at h2
  unfold used
  refine ⟨?_, by linarith [e5 huv], h2.1, by linarith [h2.2]⟩
  convert h1 using 2
  ring

/-- **The step for the gaps.** -/
theorem gap_of (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hC : CollarStep) (hR : RadialGapStep) (hK : ClockStep) : GapStep := by
  intro p hp M hM hm
  have hρ : -2 < p.ρ := by
    have h1 : 0 < p.r / lam p.q := div_pos (r_pos hp) (lam_pos hp)
    have e : p.ρ = p.r / lam p.q - 2 := by unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    linarith
  obtain ⟨s₀, h0⟩ := prob_gauss h801 h802 hp hM hm
  obtain ⟨s₁, c₀, hc₀, k1, k2⟩ := hK M hM
  obtain ⟨s₂, h1⟩ := hC p hp M hM hm
  obtain ⟨δ, c, hδ, hc, h2⟩ := hR p.q p.ρ hp.1.1 hρ
  refine ⟨max (max s₀ (s₁ + 2)) (max s₂ 2), fun a b C ha hab hC0 => ?_⟩
  have m0 : s₀ ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha
  have m1 : s₁ + 2 ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha
  have m2 : s₂ ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have m3 : 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have hl : 0 < c / 2 := by positivity
  obtain ⟨ε, hε, h3⟩ := h1 a b C m2 hab hC0 (ENNReal.ofReal (c / 2)) (by simpa using hc)
  refine ⟨c₀ * δ, by positivity, ENNReal.ofReal c₀ * ENNReal.ofReal (c / 2) * ε,
    ENNReal.mul_pos (ENNReal.mul_pos (by simpa using hc₀) (by simpa using hc)).ne' hε.ne', fun I i1 i2 i3 i4 i5 => ?_⟩
  set s := I.modulus
  have hs2 : 2 ≤ s := m3.trans i4.1
  have hs1 : s₁ + 2 ≤ s := m1.trans i4.1
  have hP : IsProbabilityMeasure (I.gaussian p) := h0 I i1 i2 i3 (m0.trans i4.1)
  have hg : ∀ u ∈ Ioo 0 s, I.grows p u (I.unselectedGrowth p u) := fun u hu =>
    ((h79 p I hp i1 i2 (i3 ▸ hm)).2.2.2.2.2.2.2 u hu).1
  obtain ⟨w, x, R, hD, h4⟩ := h3 I i1 i2 i3 i4 i5
  have hEv := (h4 (gapEvent δ (c / 2)) (measurableSet_gapEvent _ _) (gapEvent_same _ _)).1 (radial_event hp.1.1 hρ hc hD.1 (h2 w x hD.1))
  set P := I.gaussian p
  have hin : ∀ {u : ℝ}, u ∈ Ioo (s - 2) s → u ∈ Ioo 0 s := fun hu => ⟨by linarith [hu.1], hu.2⟩
  have hpair := fun {u v : ℝ} (hu : u ∈ Ioo (s - 2) s) (hv : v ∈ Ioo (s - 2) s) (huv : u < v) =>
    used_pair (c₀ := c₀) hD i1 hs1 hs2 hg (fun I' J e a1 a2 a3 a4 => k1 I' J e a1 a2 (a3.trans i3) (a4.trans i3)) hu hv huv
  -- the clock of almost every field
  have hclk : ∀ᵐ h ∂P, ∃ g : ℝ → ℝ, LipschitzWith (c₀⁻¹).toNNReal g ∧ (∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → usedQ p I h q = g q ∧ used p I q h = g q) ∧
      (∀ u ∈ Ioo (s - 2) s, g u ≤ c₀⁻¹ * (s - u)) ∧ ∀ u ∈ Ioo (s - 2) s, s - u - 1 ≤ g u := by
    have a1 : ∀ᵐ h ∂P, ∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → usedQ p I h q = used p I q h :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun hq => usedQ_eq (used_meas (hg _ (hin hq)))
    have a2 : ∀ᵐ h ∂P, ∀ q q' : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → (q' : ℝ) ∈ Ioo (s - 2) s → q < q' →
        c₀ * (used p I q h - used p I q' h) ≤ q' - q ∧ used p I q' h < used p I q h ∧
          c₀ * used p I q h ≤ s - q ∧ s - q - 1 ≤ used p I q h :=
      ae_all_iff.2 fun q => ae_all_iff.2 fun q' => eventually_imp_distrib_left.2 fun hq => eventually_imp_distrib_left.2 fun hq' =>
        eventually_imp_distrib_left.2 fun hqq => hpair hq hq' (Rat.cast_lt.2 hqq)
    filter_upwards [a1, a2] with h b1 b2
    obtain ⟨g, g1, g2⟩ := extend_rat (s := s) hc₀ (T := fun q => used p I q h) fun u v hu hv huv => by
      obtain ⟨b3, b4, -⟩ := b2 u v hu hv huv
      rw [abs_of_pos (sub_pos.2 b4), inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
      exact b3
    have b5 : ∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → c₀ * used p I q h ≤ s - q ∧ s - q - 1 ≤ used p I q h := fun q hq => by
      obtain ⟨q', h5, h6⟩ := exists_rat_btwn hq.2
      exact (b2 q q' hq ⟨hq.1.trans h5, h6⟩ (Rat.cast_lt.1 h5)).2.2
    refine ⟨g, g1, fun q hq => ⟨(b1 q hq).trans (g2 q hq), g2 q hq⟩, bound_all g1.continuous (by fun_prop) fun q hq => ?_, ?_⟩
    · rw [← g2 q hq, inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
      exact (b5 q hq).1
    · intro u hu
      have := bound_all (s := s) (g := fun u => s - u - 1) (a := g) (by fun_prop) g1.continuous (fun q hq => by
        rw [← g2 q hq]; exact (b5 q hq).2) u hu
      exact this
  -- the clock at one fixed level
  have hfix : ∀ u ∈ Ioo (s - 2) s, ∀ᵐ h ∂P, dens (usedQ p I) h u = used p I u h := fun u hu => by
    have a2 : ∀ᵐ h ∂P, ∀ q : ℚ, (q : ℝ) ∈ Ioo (s - 2) s → |used p I u h - used p I q h| ≤ c₀⁻¹ * |(q : ℝ) - u| :=
      ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun hq => by
        rcases lt_trichotomy u q with hh | hh | hh
        · filter_upwards [hpair hu hq hh] with h b
          rw [abs_of_pos (sub_pos.2 b.2.1), abs_of_pos (sub_pos.2 hh), inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
          exact b.1
        · subst hh; exact ae_of_all _ fun h => by simp
        · filter_upwards [hpair hq hu hh] with h b
          rw [abs_sub_comm, abs_of_pos (sub_pos.2 b.2.1), abs_sub_comm (q : ℝ), abs_of_pos (sub_pos.2 hh), inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
          exact b.1
    filter_upwards [a2, hclk] with h b1 ⟨g, g1, g2, _⟩
    have e1 : dens (usedQ p I) h u = g u := dens_eq g1.continuous.continuousAt (isOpen_Ioo.mem_nhds hu) fun q hq => (g2 q hq).1
    have e2 : Tendsto (fun n => used p I ((frac n u : ℚ) : ℝ) h) atTop (𝓝 (g u)) := by
      refine (g1.continuous.continuousAt.tendsto.comp (tendsto_frac u)).congr' ?_
      filter_upwards [(tendsto_frac u).eventually (isOpen_Ioo.mem_nhds hu)] with n hn
      exact (g2 _ hn).2.symm
    have e3 : Tendsto (fun n => used p I ((frac n u : ℚ) : ℝ) h) atTop (𝓝 (used p I u h)) := by
      have h5 : Tendsto (fun n => c₀⁻¹ * |((frac n u : ℚ) : ℝ) - u|) atTop (𝓝 0) := by
        have := (((tendsto_frac u).sub_const u).abs).const_mul c₀⁻¹
        simpa using this
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ h5
      filter_upwards [(tendsto_frac u).eventually (isOpen_Ioo.mem_nhds hu)] with n hn
      rw [dist_comm, Real.dist_eq]
      exact b1 _ hn
    rw [e1]; exact tendsto_nhds_unique e2 e3
  -- the event in the product
  set R' := hD.2.1.mk R
  have hR' : ∀ᵐ h ∂P, R h = R' h := hD.2.1.ae_eq_mk
  set U : Set (Fld I.window × ℝ) := {z | z.2 ∈ Ioo (s - 2) s ∧ dens (usedQ p I) z.1 z.2 ∈ gapSet δ (R' z.1)}
  have hU : MeasurableSet U := by
    refine (measurable_snd measurableSet_Ioo).inter ?_
    exact ((hD.2.1.measurable_mk.comp measurable_fst).prodMk (measurable_dens usedQ_meas)) (measurable_gapSet δ)
  have low : ENNReal.ofReal c₀ * ENNReal.ofReal (c / 2) * ε ≤ (P.prod volume) U := by
    rw [Measure.prod_apply hU]
    set E' : Set (Fld I.window) := {h | R' h ∈ gapEvent δ (c / 2)}
    have hE' : MeasurableSet E' := hD.2.1.measurable_mk (measurableSet_gapEvent _ _)
    have h5 : ε ≤ P E' := hEv.trans (measure_mono_ae (hR'.mono fun h e h6 => by
      show R' h ∈ gapEvent δ (c / 2)
      rw [← e]; exact h6))
    calc ENNReal.ofReal c₀ * ENNReal.ofReal (c / 2) * ε ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (c / 2) * P E' := by gcongr
      _ = ∫⁻ h, E'.indicator (fun _ => ENNReal.ofReal c₀ * ENNReal.ofReal (c / 2)) h ∂P := by rw [lintegral_indicator_const hE']
      _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hclk] with h ⟨g, g1, g2, g3, g4⟩
          by_cases hh : h ∈ E'
          · rw [indicator_of_mem hh]
            have h6 := level_len hc₀ g1 g3 g4 (S := gapSet δ (R' h)) fun t ht => ht.1
            refine (mul_le_mul_right (show ENNReal.ofReal (c / 2) ≤ volume (gapSet δ (R' h)) from hh) _).trans (h6.trans (measure_mono ?_))
            rintro u ⟨hu, h7⟩
            refine ⟨hu, ?_⟩
            show dens (usedQ p I) h u ∈ _
            rwa [dens_eq g1.continuous.continuousAt (isOpen_Ioo.mem_nhds hu) fun q hq => (g2 q hq).1]
          · rw [indicator_of_notMem hh]; exact zero_le
  refine low.trans ?_
  rw [Measure.prod_apply_symm hU, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ Ioo (s - 2) s
  · rw [indicator_of_mem hu]
    refine measure_mono_ae ?_
    have hu0 := hin hu
    filter_upwards [hfix u hu, hR', hD.2.2.1, hD.2.2.2.2 u hu0 u ⟨le_rfl, hu.2⟩, (hg u hu0).2.1] with h b1 b2 b3 ⟨e, e1, _, _, e3, _, _, e6⟩ ⟨A, _, a2, a3, a4, _⟩ ⟨_, h7, h8⟩
    have h7' : used p I u h ∈ Ioo 0 1 := by rw [← b1]; exact h7
    have h8' : -(R h).oneGap (used p I u h).toNNReal ∈ Icc δ (fullTurn - δ) := by
      rw [← gapRead_eq b3.1 b3.2, ← b1, b2]; exact h8
    obtain ⟨-, r1, r2⟩ := e6 h7'.2.le
    obtain ⟨f1, f2⟩ := k2 _ e _ a3 (a2.trans i3) (by rw [a4]; linarith [hu.1]) e1 e3 r1 r2 ⟨hδ.trans_le h8'.1, h8'.2.trans_lt (by linarith)⟩
    refine ⟨(mul_le_mul_of_nonneg_left h8'.1 hc₀.le).trans f1, ?_⟩
    have h9 := (mul_le_mul_of_nonneg_left (show δ ≤ fullTurn - -(R h).oneGap (used p I u h).toNNReal by linarith [h8'.2]) hc₀.le).trans f2
    linarith
  · rw [indicator_of_notMem hu]
    refine le_of_eq ?_
    have e : (fun h => (h, u)) ⁻¹' U = ∅ := eq_empty_iff_forall_notMem.2 fun h h1 => hu h1.1
    rw [e, measure_empty]

/-- **Node 80.3 from the nodes 79.1, 80.1, 80.2 and the five parts.** -/
theorem n80_3_of (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hE : EdgeStep) (hR : RibbonStep1) (hC : CollarStep)
    (hG : RadialGapStep) (hK : ClockStep) (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p :=
  n80_3_of_gap h79 h801 h802 hE hR (gap_of h79 h801 h802 hC hG hK) p hp M hM hm

end IGBlueprint.Lib.N80_3Fin
