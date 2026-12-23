import IGBlueprint.Lib.N37_4FinBnkAppC
import IGBlueprint.Lib.N20_1X
import InteractingSLE.Stochastic.BrownianSupport

/-!
# Node 37.4, part `Approach`: the radial path follows a good driver

`follow_pos`: if the force point is good for the driver `U`, the driver of the radial path stays close to `U` up to the time `T` with positive
probability. One change of measure removes the drift: the gap cannot leave a compact part of `(0, 2π)` as long as the driver is close to `U`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open IGBlueprint.Lib.N20_1V (clamp continuous_clamp clamp_mem clamp_eq)

theorem follow_pos {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 (2 * Real.pi)) {U : Angle} (hU : Continuous U) (hU0 : U 0 = w)
    {T : ℝ≥0} {d ε : ℝ} (hd : 0 < d) (hε : AppSmall d ε T) (hv : ∀ᶠ y in 𝓝[D] (cis (w + x)), AppGood U T d y) :
    0 < OneRadial q ρ μ w x {r | ∀ t ≤ T, |U t - r.W t| ≤ ε} := by
  have hxI := Ioo_subset_Icc_self hx
  obtain ⟨Ω, mΩ, P, hP, B, hB, hBm, hBc, hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  have hH := lbHyp (q := q) (μ := μ) hB hBm hBc hB0 hρ hxI
  have hnull := measure_compl_Gd (q := q) (μ := μ) hB hBm hBc hρ hxI
  have he : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  -- the start is in the compact part
  have hx1 : x ∈ Icc (d / 2) (2 * Real.pi - d / 2) := gap_off (X := fun _ => x) hd hε hv continuous_const (s := 0) zero_le
    (fun _ _ => hx) fun t ht => by
      rw [le_antisymm ht zero_le, hU0]
      simp only [cotInt, NNReal.coe_zero, intervalIntegral.integral_same]
      rw [show w - (w + x + 0 - x) = 0 by ring, abs_zero]; exact hε.1.le
  set α := d / 4 with hαd
  set β := 2 * Real.pi - d / 4 with hβd
  have hα : 0 < α := by positivity
  have hβ : β < 2 * Real.pi := by rw [hβd]; linarith
  have hαβ : α ≤ β := by linarith [hx1.1, hx1.2]
  set X := Xg q ρ μ x B P with hXd
  -- the change of measure
  set a : ℝ → ℝ := fun z => q * μ - ρ / 2 * Real.cot (z / 2) with had
  have ha : ContinuousOn a (Icc α β) := continuousOn_const.sub (continuousOn_const.mul (N20_1W.continuousOn_cot_half hα hβ))
  set F : ℝ → ℝ := fun z => a (clamp α β z) / Real.sqrt q with hFd
  have hac : Continuous fun z => a (clamp α β z) := ha.comp_continuous (continuous_clamp α β) (clamp_mem hαβ)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn ha
  have hFb : ∀ z, |F z| ≤ M₀ / Real.sqrt q := fun z => by
    simp only [hFd, abs_div, abs_of_pos he]
    exact div_le_div_of_nonneg_right (by simpa using hM₀ _ (clamp_mem hαβ z)) he.le
  obtain ⟨Q, hPQ, βt, hβt, hβtc, hβteq⟩ := IGBlueprint.Lib.ChartGirs.exists_girsanov hH.hB hBc hH.hXm hH.hXc (hac.div_const _) hFb T
  have := hPQ.isProb
  have hβtm : ∀ t, Measurable (βt t) := fun t => (hβt.2.1 t).mono (Filtration.le _ t) le_rfl
  have hsb := BrownianSupport.measure_forall_abs_sub_lt_pos hβt.1 hβtm (f := fun t => (U t - w) / Real.sqrt q)
    ((hU.sub continuous_const).div_const _) (by simp [hU0]) T (div_pos hε.1 he)
  -- the event under the new measure
  have key : ∀ ω ∈ LbFin.Gd q ρ μ x B P, (∀ t ≤ T, |βt t ω - (U t - w) / Real.sqrt q| < ε / Real.sqrt q) →
      ∀ t ≤ T, |U t - (radProc q ρ μ w x B ω).W t| ≤ ε := by
    intro ω hG hS
    have hgg := goodGap_of_mem (P := P) (μ := μ) hBc hρ hG
    have hXG : ∀ t, X t ω = gapPath q ρ μ x B ω t := Xg_of_mem hG
    set G := gapPath q ρ μ x B ω
    have hWt : ∀ t, (radProc q ρ μ w x B ω).W t = w + x + cotInt G t - G t := fun t => by rw [radProc_of_mem hG]; rfl
    have hG0 : G 0 = x := by
      have := hgg.2.2.2 0
      simpa [hB0 ω, cotInt_zero] using this
    -- close as long as the gap is in the compact part
    have hdev : ∀ t ≤ T, (∀ u ≤ t, G u ∈ Icc α β) → |U t - (w + x + cotInt G t - G t)| ≤ ε := by
      intro t ht hin
      have hci := GapContraction.intervalIntegrable_cot hgg.1 (hgg.2.2.1 t)
      have hcl : ∫ u in (0 : ℝ)..t, F (X u.toNNReal ω) = (q * μ * t - ρ / 2 * cotInt G t) / Real.sqrt q := by
        have h1 : ∫ u in (0 : ℝ)..t, F (X u.toNNReal ω) = ∫ u in (0 : ℝ)..t, (q * μ - ρ / 2 * Real.cot (G u.toNNReal / 2)) / Real.sqrt q := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
          simp only [hFd, had, hXG, clamp_eq (hin _ (Real.toNNReal_le_iff_le_coe.2 hu.2))]
        rw [h1, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const (hci.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
        unfold cotInt; ring
      have h2 := hβteq ω t ht
      rw [hcl] at h2
      have h3 := (hS t ht).le
      have h4 : βt t ω - (U t - w) / Real.sqrt q = -(U t - (w + x + cotInt G t - G t)) / Real.sqrt q := by
        rw [h2, hgg.2.2.2 t]; field_simp; ring
      rw [h4, abs_div, abs_neg, abs_of_pos he] at h3
      exact (div_le_div_iff_of_pos_right he).1 h3
    -- the gap does not leave it
    have hstay : ∀ t ≤ T, G t ∈ Ioo α β := by
      by_contra! hn
      obtain ⟨t₁, ht₁, hn₁⟩ := hn
      let C : Set ℝ≥0 := Icc 0 T ∩ G ⁻¹' (Ioo α β)ᶜ
      have hC : IsCompact C := isCompact_Icc.inter_right (isOpen_Ioo.isClosed_compl.preimage hgg.1)
      obtain ⟨t₀, ht₀, hmin⟩ := hC.exists_isLeast ⟨t₁, ⟨zero_le, ht₁⟩, hn₁⟩
      have hbef : ∀ u < t₀, G u ∈ Ioo α β := fun u hu => by
        by_contra h
        exact absurd (hmin ⟨⟨zero_le, hu.le.trans ht₀.1.2⟩, h⟩) (not_le.2 hu)
      have h00 : t₀ ≠ 0 := fun h => by
        refine ht₀.2 ?_
        rw [h, hG0]
        exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      have hat : G t₀ ∈ Icc α β := by
        have : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h00⟩
        exact isClosed_Icc.mem_of_tendsto (b := 𝓝[<] t₀) (hgg.1.continuousAt.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu => Ioo_subset_Icc_self (hbef u hu))
      have hin : ∀ u ≤ t₀, G u ∈ Icc α β := fun u hu => hu.eq_or_lt.elim (fun h => h ▸ hat) fun h => Ioo_subset_Icc_self (hbef u h)
      have h5 := gap_off hd hε hv hgg.1 ht₀.1.2 (fun t ht => ⟨hα.trans_le (hin t ht).1, (hin t ht).2.trans_lt hβ⟩)
        fun t ht => hdev t (ht.trans ht₀.1.2) fun u hu => hin u (hu.trans ht)
      exact ht₀.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
    intro t ht
    rw [hWt]
    exact hdev t ht fun u hu => Ioo_subset_Icc_self (hstay u (hu.trans ht))
  -- back to the radial law
  have hPpos : 0 < P {ω | ω ∈ LbFin.Gd q ρ μ x B P ∧ ∀ t ≤ T, |U t - (radProc q ρ μ w x B ω).W t| ≤ ε} := by
    refine pos_iff_ne_zero.2 fun h0 => (pos_iff_ne_zero.1 hsb) ?_
    refine measure_mono_null (t := (LbFin.Gd q ρ μ x B P)ᶜ ∪ {ω | ω ∈ LbFin.Gd q ρ μ x B P ∧ ∀ t ≤ T, |U t - (radProc q ρ μ w x B ω).W t| ≤ ε}) ?_
      (measure_union_null (hPQ.ac hnull) (hPQ.ac h0))
    intro ω hω
    by_cases hG : ω ∈ LbFin.Gd q ρ μ x B P
    · exact Or.inr ⟨hG, key ω hG hω⟩
    · exact Or.inl hG
  unfold OneRadial
  rw [IGBlueprint.Lib.OneUnique.radial_eq_map hρ hxI hB hBm hBc hB0]
  exact hPpos.trans_le ((measure_mono fun ω hω => hω.2).trans (Measure.le_map_apply
    (measurable_radProc (q := q) (μ := μ) (w := w) (x := x) hBm hBc hρ).aemeasurable _))

end IGBlueprint.Lib.N37_4Fin
