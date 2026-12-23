import IGBlueprint.Lib.N72_7FinAbuRep
import IGBlueprint.Lib.N72_7FinAbuPol
import IGBlueprint.Lib.N72_7FinAbuAcc
import IGBlueprint.Lib.N72_7FinAbtNul
import IGBlueprint.Lib.N72_3FinRooTrn

/-!
# Node 72.7, `AbkNulR`

The rest of the path at the collision, turned to the root `1`, has the law of ONE mark of weight `p.c` at the driver, given the past. The place of a rational point is read from the
past (`acc`), so the one-sided polar rule `ae_esc_one` applies to it (`esc_after`). It speaks of a short window after the collision. In this window the path meets the line on the right
at some level `x₁`; below `x₁` nothing new is met later (`no_late`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv nearStep cv_add)
open IGBlueprint.Lib.N72_7Fin.Abk (GnR)
open _root_.IGBlueprint.Lib.N21_3 (Cset)

/-- What the law gives at the collision. -/
theorem esc_after {p : ConeProfile} (hp : Fit p) (hc : crit p.K < p.c) : ∃ β > (0 : ℝ), ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
    Nr (nor p.c (r.rest (T p r))) ∧ ∀ (v : ℚ≥0) (y : ℚ), ∀ θ ∈ Ioo 0 β, cis (-r.W (T p r)) * acc v y (r.record (markedWord p) (T p r)) = cis θ →
      (cis θ, nor p.c (r.rest (T p r))) ∈ N40_2Rep.Esc := by
  have hP : IsProbabilityMeasure (radial p.K (-p.b / √p.K) (markedWord p)) := prob_rad hp
  have hP' : IsProbabilityMeasure (rad p) := hP
  have ho := marked_ordered hp.1
  have h72 := ae_all used72 hp
  obtain ⟨β, hβ, -, hesc⟩ := ae_esc_one (hK0 hp) (N72_3Fin.low hp) hc
  refine ⟨β, hβ, ?_⟩
  have hR : ∀ᵐ f ∂radial p.K (-p.b / √p.K) (.one 0 0 p.c), Nr f := by
    have := nearStep p.K p.c (-p.b / √p.K) 0 hp.1.1 hc.le hp.2.2
    unfold OneRadial at this
    rwa [add_zero] at this
  have hk : ¬ (markedWord p).killed := fun hk => by
    obtain ⟨r, h2, h3⟩ := (h72.and (N21_1Pair.ae_radial_valid_all (μ := -p.b / √p.K) (hK0 hp) ho)).exists
    have := h3.2.2 hk
    rw [h2.1.life] at this
    exact ENNReal.top_ne_zero this
  have h2 := (N21_1Pair.radialMarkov_all (μ := -p.b / √p.K) (hK0 hp) ho _ (N72_4Fin.recordStop_T used72 hp)).2
  obtain ⟨N₀, hN₁, hN₂, hN₃⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have hM : ∀ᵐ r ∂rad p, (T p r : ℝ≥0∞) < r.life → r.record (markedWord p) (T p r) ∈ {z : Rec | Fsd p.c z.2.2} →
      (r.record (markedWord p) (T p r), r.rest (T p r)) ∉ {x : Rec × Radial | nor p.c x.2 ∈ N₀} := by
    refine ae_imp_of_ae_restrict (giv_out h2 (((measurable_nor _).comp measurable_snd) hN₂) fun z hz => ?_)
    exact nor_ae (hK0 hp) (N72_3Fin.low hp) hz hN₂.compl (measure_eq_zero_iff_ae_notMem.1 hN₃)
  have hE : ∀ (v : ℚ≥0) (y : ℚ), ∀ᵐ r ∂rad p, (T p r : ℝ≥0∞) < r.life →
      r.record (markedWord p) (T p r) ∈ {z : Rec | Fsd p.c z.2.2 ∧ ∃ θ ∈ Ioo 0 β, cis (-z.2.2.w) * acc v y z = cis θ} →
      (r.record (markedWord p) (T p r), r.rest (T p r)) ∉ {x : Rec × Radial | (cis (-x.1.2.2.w) * acc v y x.1, nor p.c x.2) ∉ N40_2Rep.Esc} := fun v y => by
    have hcis : Measurable cis := by unfold cis; fun_prop
    have m1 : Measurable fun x : Rec × Radial => cis (-x.1.2.2.w) * acc v y x.1 :=
      (hcis.comp (N72_4Fin.measurable_w.comp measurable_fst.snd.snd).neg).mul ((measurable_acc v y).comp measurable_fst)
    have m2 : Measurable fun x : Rec × Radial => (cis (-x.1.2.2.w) * acc v y x.1, nor p.c x.2) := m1.prodMk ((measurable_nor _).comp measurable_snd)
    refine ae_imp_of_ae_restrict (giv_out h2 (m2 N40_2Rep.measurableSet_esc).compl ?_)
    rintro z ⟨hz, θ, hθ, e⟩
    have hS : MeasurableSet {f : Radial | (cis θ, f) ∈ N40_2Rep.Esc} := measurable_prodMk_left N40_2Rep.measurableSet_esc
    have h3 : ∀ᵐ f ∂radial p.K (-p.b / √p.K) z.2.2, nor p.c f ∈ {f : Radial | (cis θ, f) ∈ N40_2Rep.Esc} :=
      nor_ae (hK0 hp) (N72_3Fin.low hp) hz hS (hesc _ θ hθ)
    filter_upwards [h3] with f hf hn
    refine hn ?_
    show (cis (-z.2.2.w) * acc v y z, nor p.c f) ∈ N40_2Rep.Esc
    rw [e]; exact hf
  filter_upwards [h72, hM, ae_all_iff.2 fun v => ae_all_iff.2 (hE v), N21_1Parts.ae_live_cut (μ := -p.b / √p.K) (hK0 hp) ho hk] with r ⟨a2, a3⟩ a4 a6 a5 hf
  have hl : (T p r : ℝ≥0∞) < r.life := by rw [a3.life]; exact ENNReal.coe_lt_top
  have hF := fsd_cut (a5 _ hl).1 hf
  refine ⟨?_, fun v y θ hθ e => ?_⟩
  · by_contra h; exact a4 hl hF (hN₁ h)
  · have h4 := not_not.1 (a6 v y hl ⟨hF, θ, hθ, e⟩)
    have h5 : (cis (-r.W (T p r)) * acc v y (r.record (markedWord p) (T p r)), nor p.c (r.rest (T p r))) ∈ N40_2Rep.Esc := h4
    rwa [e] at h5

theorem tip_of_cv {r : Radial} (hA : AllGen r.W) {t : ℝ≥0} {x : ℝ} (h : cv r t = (x : ℂ)) : radialTip r.W t = cis (r.W 0 + 2 * π * x) := by
  have h1 : radialCoverTip r.W t = ((r.W 0 + 2 * π * x : ℝ) : ℂ) := cv_iff.1 h
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), h1, N23_1Fin.cis_eq_exp]

/-- **`AbkNulR`.** -/
theorem abkNulR : AbkNulR := by
  intro p hp hc
  obtain ⟨β, hβ, h0⟩ := esc_after hp hc
  filter_upwards [pairStep p hp _ h0, pairStep p hp _ (ae_all used72 hp)] with x h1 ⟨a2, a3⟩ hf
  obtain ⟨hn, hesc⟩ := h1 hf
  set τ := T p x.1 with hτ
  set r := x.1.rest τ with hr
  have hA : AllGen r.W := N28_1Fin.allGen_shift a3.gen τ
  have hC : r ∈ Cset := ⟨a2.contW.comp (continuous_const.add continuous_id), fun i => (a2.contV i).comp (continuous_const.add continuous_id)⟩
  have hB := hn.gen
  have hW := nor_W (c := p.c) hC
  have hr0 : r.W 0 = x.1.W τ := by show x.1.W (τ + 0) = _; rw [add_zero]
  have hb0 : (nor p.c r).W 0 = 0 := by rw [hW]; ring
  have hcv : cv r = cv (nor p.c r) := (cv_add hA hB hW).symm
  have hnr : Nr r := hn.turn (b := r.W 0) hB hA (by rw [hW]; funext t; ring)
  -- a short calm window
  obtain ⟨d, hd, hdl, hosc⟩ : ∃ d : ℚ, 0 < d ∧ (d : ℝ) < 1/65536 ∧ ∀ u ≤ (d : ℝ).toNNReal, |(nor p.c r).W u - (nor p.c r).W 0| ≤ 1/128 := by
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ≥0), dist ((nor p.c r).W u) ((nor p.c r).W 0) < 1/128 := Metric.tendsto_nhds.1 (hB.cont.tendsto 0) _ (by norm_num)
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show (0 : ℝ) < min δ (1/65536) by positivity)
    refine ⟨d, by exact_mod_cast hd1, hd2.trans_le (min_le_right _ _), fun u hu => (h3 (y := u) ?_).le⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]
    refine lt_of_le_of_lt ?_ (hd2.trans_le (min_le_left _ _))
    rw [← Real.coe_toNNReal _ hd1.le]; exact NNReal.coe_le_coe.2 hu
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  -- a contact on the right in the window
  obtain ⟨x₁, hx₁, t₁, ht₀, ht₁, e₁⟩ : {x : ℝ | 0 < x ∧ ∃ t, 0 < t ∧ t < (d : ℝ).toNNReal ∧ cv (nor p.c r) t = x}.Nonempty := by
    by_contra h
    exact hn.pos _ (Real.toNNReal_pos.2 hdr) (by rw [not_nonempty_iff_eq_empty.1 h]; exact countable_empty)
  refine ⟨hnr, min x₁ (β / (2 * π)), lt_min hx₁ (by positivity), fun v y hv hno η hη he t h => ?_⟩
  have hη1 := hη.2.trans_le (min_le_left _ _)
  have hη2 : 2 * π * η < β := by
    have := hη.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  rw [hcv] at h
  obtain ⟨u, hu, h3⟩ : ∃ u ≤ t₁, cv (nor p.c r) u = (η : ℂ) := by
    rcases le_total t t₁ with h4 | h4
    · exact ⟨t, h4, h⟩
    · exact no_late hB h4 hη.1 hη1 e₁ h
  have h4 := tip_of_cv hB h3
  rw [hb0, zero_add] at h4
  have h5 := acc_eq a3.gen (markedWord p) hv.le hno he
  have h6 := hesc v y (2 * π * η) ⟨by have := hη.1; positivity, hη2⟩ (by
    rw [h5, ← N21_1.cis_add]; congr 1; ring)
  refine N40_2Rep.miss_of_esc hB h6 hd hdl hosc ?_ h4
  have h7 := NNReal.coe_le_coe.2 (hu.trans ht₁.le)
  rwa [Real.coe_toNNReal _ hdr.le] at h7

end IGBlueprint.Lib.N72_7Fin.Abu
