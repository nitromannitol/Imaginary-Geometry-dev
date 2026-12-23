import IGBlueprint.Lib.N72_7FinKfaBas
import IGBlueprint.Lib.N72_7FinFlkTrn
import IGBlueprint.Lib.N72_3FinRooNeb

/-!
# Node 72.7, `FlankA`: `RiseStep`

`stop_ae`: what holds almost surely for the path with its mark at the driver holds at the first zero of the gap after a rational time, for the rest of the path (strong Markov property;
ADAPTED COPY of a part of `fut_ae`). `riseStep`: with `Nr.pos` of 72.3 (the path from its root visits uncountably many points of the line on the side of the mark at once).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfa

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep continuous_coverTip)
open IGBlueprint.Lib.N35_2Fin (visitStop recordStop_visitStop obs_oneGap visitStop_val visitStop_le_iff sib_atCut sib_refl)
open IGBlueprint.Lib.N72_3Fin.Roo (cv Nr nearStep)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

theorem one_gap (c : ℝ) (r : Radial) : r.gap (.one 0 0 c) (0 : Fin 1) = r.oneGap := by
  funext t
  show r.V 0 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = r.V 0 t - r.W t
  simp

/-- The word at a zero of the gap has all its marks at the driver. -/
theorem fsd_one {c : ℝ} {r : Radial} {t : ℝ≥0} (ho : (r.atCut (.one 0 0 c) t).ordered) (hf : r.oneGap t = 0) : Fsd c (r.atCut (.one 0 0 c) t) := by
  have hl := (sib_atCut (sib_refl (.one 0 0 c)) r t).length
  have hp : 0 < (CircleWord.one 0 0 c).data.length := by simp [CircleWord.one]
  refine ⟨ho, fun j => ?_, (sib_atCut (sib_refl _) r t).total_eq.trans (by
    show ∑ i : Fin 1, (CircleWord.one 0 0 c).ρ i = c
    exact (Fintype.sum_subsingleton _ (0 : Fin 1)).trans rfl), by rw [hl]; exact hp, ?_⟩
  · obtain ⟨i, rfl⟩ := (cutLabel r (.one 0 0 c) t).surjective j
    rw [cutLabel_gap]
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi, one_gap]; exact hf
  · have h1 := cutLabel_offset r (.one 0 0 c) t ⟨0, hp⟩
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · unfold CircleWord.offset CircleWord.turns; simp [CircleWord.one]

/-- **The strong Markov property at the first zero of the gap after a rational time.** -/
theorem stop_ae {K c μ : ℝ} (hK : 0 < K) (hc : -2 < c) (hlive : ∀ᵐ r ∂radial K μ (.one 0 0 c), r.life = ⊤) {A : Radial → Prop} (h : ∀ᵐ r ∂radial K μ (.one 0 0 c), A r) :
    ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (u : ℚ) (σ : ℝ≥0), (u : ℝ).toNNReal < σ → (∀ s ∈ Ico (u : ℝ).toNNReal σ, r.oneGap s ≠ 0) → r.oneGap σ = 0 → A (nor c (r.rest σ)) := by
  have hl : (CircleWord.one 0 0 c).legal := by
    have := N35_2Fin.one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ hc
    rwa [add_zero] at this
  obtain ⟨ε, he, hcl⟩ := N35_2Fin.exists_cls hl
  have ho := hcl.ord
  have hk := hcl.not_killed he
  have hP : IsProbabilityMeasure (radial K μ (.one 0 0 c)) := N24_2Fin.prob_radial hK ho
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hcuts := ae_radial_live_cuts (μ := μ) hK ho hk
  let R : Set Rec := {z | Fsd c z.2.2}
  let N : Set (Rec × Radial) := {x | nor c x.2 ∈ N₀}
  have hN : MeasurableSet N := ((measurable_nor _).comp measurable_snd) hN₂
  have h0 : ∀ z ∈ R, ∀ᵐ f ∂radial K μ z.2.2, (z, f) ∉ N := fun z h1 =>
    nor_ae hK hc h1 hN₂.compl (measure_eq_zero_iff_ae_notMem.1 hN₃)
  have hM : ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ (u : ℚ) (n : ℕ), (visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r : ℝ≥0∞) < r.life →
      r.record (.one 0 0 c) (visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r) ∈ R →
      (r.record (.one 0 0 c) (visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r), r.rest (visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r)) ∉ N := by
    rw [ae_all_iff]; intro u; rw [ae_all_iff]; intro n
    have hτ : RecordStop (radial K μ (.one 0 0 c)) Radial.past (visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n)) :=
      recordStop_visitStop obs_oneGap (hcuts.mono fun r h => (h.1.2 0).sub h.1.1) 0 (le_max_left _ _)
    exact ae_imp_of_ae_restrict (giv_out (radialMarkov_all (μ := μ) hK ho _ hτ).2 hN h0)
  filter_upwards [hM, hcuts, hlive] with r a4 a5 a3 u σ hu hne hσ
  obtain ⟨n, hn⟩ := exists_nat_gt σ
  have hc' : Continuous r.oneGap := (a5.1.2 0).sub a5.1.1
  have e : visitStop Radial.oneGap 0 (u : ℝ).toNNReal (max (u : ℝ).toNNReal n) r = σ := by
    have hnm : σ < max (u : ℝ).toNNReal n := hn.trans_le (le_max_right _ _)
    refine le_antisymm ((visitStop_le_iff hc' hnm).2 ⟨σ, ⟨hu.le, le_rfl⟩, hσ⟩) (not_lt.1 fun hlt => ?_)
    exact hne _ ⟨N35_2Fin.le_visitStop (le_max_left _ _), hlt⟩ (visitStop_val hc' (hlt.trans hnm))
  have a6 := a4 u n (by rw [a3]; exact ENNReal.coe_lt_top)
  rw [e] at a6
  by_contra h1
  exact a6 (fsd_one (a5.2.2 _ (by rw [a3]; exact le_top)) hσ) (hN₁ h1)

/-- **Part 2.** -/
theorem riseStep : RiseStep := by
  intro K μ hK
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have h2 : crit K < avoid K := by unfold crit avoid; linarith
  have e1 : OneRadial K (crit K) μ 0 0 = radial K μ (.one 0 0 (crit K)) := by
    show radial K μ (.one 0 (0 + 0) (crit K)) = _
    rw [add_zero]
  have hnr : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), Nr r := by rw [← e1]; exact nearStep K (crit K) μ 0 hK le_rfl h2
  have hw : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), N47_2Fin.Whole r ∧ AllGen r.W := by
    rw [← e1]; exact Roo.ae_whole (μ := μ) (w := 0) hK0 hc ⟨le_rfl, Real.two_pi_pos.le⟩
  filter_upwards [stop_ae hK0 hc (hw.mono fun r h => h.1.life) hnr, hw, one_start (μ := μ) hK0 hc] with r h1 ⟨_, hA⟩ ⟨hC, _, _⟩ u σ hu hne hσ δ hδ
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hu)
  have hv0 : (0 : ℝ) ≤ v := u.2.trans hv1.le
  have hvc : (((v : ℝ).toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv0
  have hn := h1 v σ (NNReal.coe_lt_coe.1 (by rw [hvc]; exact hv2)) (fun s hs => hne s ⟨NNReal.coe_le_coe.1 (hv1.le.trans (by rw [← hvc]; exact NNReal.coe_le_coe.2 hs.1)), hs.2⟩) hσ
  -- back to the rest itself
  have hC' : r.rest σ ∈ Cset := ⟨hC.1.comp (continuous_const.add continuous_id), fun i => (hC.2 i).comp (continuous_const.add continuous_id)⟩
  have hA' : AllGen (r.rest σ).W := N28_1Fin.allGen_shift hA _
  have hW := nor_W (c := crit K) hC'
  have hAn := hn.gen
  have hcv : cv (nor (crit K) (r.rest σ)) = cv (r.rest σ) := by
    funext t; unfold cv
    rw [N57_2Fin.coverTip_turn hA' hAn (c := -(r.rest σ).W 0) (fun t => congrFun hW t) t, hW]; push_cast; ring
  have hcont : Continuous (cv (r.rest σ)) := ((continuous_coverTip hA').sub continuous_const).div_const _
  have h00 : cv (r.rest σ) 0 = 0 := by
    unfold cv; rw [N23_1.radialCoverTip_zero hA'.cont (hA'.gen0 0), sub_self, zero_div]
  have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) (δ / fullTurn) (div_pos hδ hft)
  obtain ⟨x, hx0, s, hs0, hs1, hs⟩ : ∃ x : ℝ, 0 < x ∧ ∃ t : ℝ≥0, 0 < t ∧ t < (min η δ).toNNReal ∧ cv (nor (crit K) (r.rest σ)) t = x := by
    by_contra! hno
    refine hn.pos _ (Real.toNNReal_pos.2 (lt_min hη hδ)) (countable_empty.mono fun x hx => ?_)
    obtain ⟨hx, t, h3, h4, h5⟩ := hx
    exact (hno x hx t h3 h4 h5).elim
  rw [hcv] at hs
  have hs2 : (s : ℝ) < min η δ := by rw [← Real.coe_toNNReal _ (lt_min hη hδ).le]; exact NNReal.coe_lt_coe.2 hs1
  have hx1 := hb (x := s) (by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq]; exact hs2.trans_le (min_le_left _ _))
  rw [h00, hs, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le, lt_div_iff₀ hft] at hx1
  refine ⟨s, hs0, hs2.trans_le (min_le_right _ _), fullTurn * x, ⟨mul_pos hft hx0, by linarith⟩, ?_⟩
  have h5 : coverStep r.W σ (σ + s) (r.W (σ + s) : ℂ) = radialCoverTip (r.rest σ).W s := by
    unfold coverStep; rw [add_tsub_cancel_left]; rfl
  have h6 : radialCoverTip (r.rest σ).W s = (r.rest σ).W 0 + fullTurn * x := by
    unfold cv at hs; rw [div_eq_iff (by exact_mod_cast hft.ne')] at hs; linear_combination hs
  rw [h5, h6, show (r.rest σ).W 0 = r.W σ from by show r.W (σ + 0) = _; rw [add_zero]]; push_cast; rfl

end IGBlueprint.Lib.N72_7Fin.Kfa
