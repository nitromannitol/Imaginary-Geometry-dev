import IGBlueprint.Lib.N7_4FinBU
import IGBlueprint.Lib.N7_4FinZSD
import IGBlueprint.Lib.N7_4FinAW
import IGBlueprint.Lib.N9_3FinRedraw
import IGBlueprint.Lib.N9_4FinCrit

/-!
# Node 9.6: the line stays away from a real point of the required shore

`redraw_far`: a line redrawn beyond a shield of the required side `s` is unlikely to come close to a point of
the ray `s`, for every shield. `tight_one`: by the balance identity of node 7.4 the same bound holds for the
ordinary law of every profile with nonnegative ends which has a wall on the side `s` only. The bound does not
depend on the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N9_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N7_4Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_mem realPt_zero)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N9_3Fin (nearSet measurableSet_hit Rim avoid_low img img_trace measurable_img)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile}

theorem not_opp (h1 : ∀ d, q.required d ↔ d = s) : ¬ q.required s.opp := fun h => by
  have := (h1 _).1 h
  cases s <;> cases this

/-- A point of the closed ray `s.opp` is at distance at least `|x|` from a point `x` of the ray `s`. -/
theorem far_ray {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.opp.ray) : (y : ℂ) ∉ ball (x : ℂ) |x| := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, not_lt]
  have h1 : 0 < s.sign * x := hx
  have h2 : 0 < s.opp.sign * y := hy
  cases s <;> simp only [Side.sign, Side.opp] at h1 h2
  · rw [abs_of_neg (by linarith : x < 0), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith : 0 < x), abs_of_neg (by linarith)]; linarith

/-- **The redraw beyond a shield near a point of the required shore.** -/
theorem redraw_far (hk : ordinary k) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (s : Side) (q : Profile), q.valid → (∀ d, q.required d ↔ d = s) → q.r = r →
      ∀ x ∈ s.ray, ∀ S ∈ D1 s,
        q.redraw k S {d | ¬ Disjoint d.trace (nearSet x (η * |x|))} ≤ ENNReal.ofReal ε := by
  obtain ⟨η, h1, -, hP⟩ := N9_3Fin.piece_bound hk (B := max r 0) (le_max_right _ _) hε
  refine ⟨η, h1, fun s q hq hs hr x hx S hS => ?_⟩
  have hx0 : 0 < |x| := abs_pos.2 (N7_2Fin.ray_ne hx)
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hS
  obtain ⟨-, hsd⟩ := side_of c1 c2 c3
  have hb := btw_ray hsd
  rw [← c4] at hb
  have hch := mk_chords (s := s) c1 (N9_4Fin.ray_chord s.opp)
  rw [← c4] at hch
  rw [btw_redraw hk hq hch.1 hch.2 hb]
  set f := ret s (sel s S) with hfd
  have hf : Emb f := hsd.emb
  have w1 : q.redrawWeight k s = avoid k := ite_eq_left ((hs s).2 rfl)
  have w2 : q.redrawWeight k s.opp = r := (ite_eq_right (not_opp hs)).trans hr
  set l := q.redrawWeight k .left
  set m := q.redrawWeight k .right
  have hlow : -2 < r := hr ▸ hq.2 fun h => not_opp hs (Or.inl h)
  have hcum : ∀ z, 0 ≤ z → (Word.adjacent l m).cum s z = avoid k ∧ (Word.adjacent l m).cum s.opp z = r := by
    intro z hz
    rw [N3_2.cum_adjacent_side _ _ _ hz, N3_2.cum_adjacent_side _ _ _ hz]
    cases s
    · exact ⟨w1, w2⟩
    · exact ⟨w1, w2⟩
  have hready : (Word.adjacent l m).ready :=
    N5_2.ready_of_legal ⟨N3_2.ordered_adj _ _, fun d z hz => by
      rcases N8_1Fin.side_cases s d with rfl | rfl
      · rw [(hcum z hz).1]; exact avoid_low hk
      · rw [(hcum z hz).2]; exact hlow⟩
  have hrim : ∀ p ∈ Rim s.opp, f p ∉ pt '' ball (x : ℂ) |x| := by
    rintro p hp ⟨z, hz, hz'⟩
    rcases hp with rfl | rfl | hp
    · rw [show f (pt 0) = pt 0 from hsd.ends.1] at hz'
      have : z = 0 := OnePoint.coe_injective hz'
      rw [this, mem_ball, Complex.dist_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hz
      exact lt_irrefl _ hz
    · rw [show f pole = pole from hsd.ends.2] at hz'
      exact OnePoint.coe_ne_infty _ hz'
    · have h3 : f p ∈ s.opp.physicalRay := ray_base hsd ▸ mem_image_of_mem f hp
      obtain ⟨y, hy, hy'⟩ := h3
      have : z = (y : ℂ) := OnePoint.coe_injective (hz'.trans hy'.symm)
      exact far_ray hx hy (this ▸ hz)
  have hb' := hP (w := Word.adjacent l m) (s := s.opp) (Φ := f) (x := x) (r := |x|) hready
    (fun z hz => by rw [(hcum z hz).2]; exact le_max_left _ _)
    (fun z hz => by rw [N7_4Fin.opp_opp, (hcum z hz).1]) hf.cht hx0
    (fun p _ hp => hrim p hp)
  have htr := (adj_facts hk hq).2
  have hff : EqOn (fillChart (bk f)) f (closure half) := fill_bk hf.cont
  have hm : Measurable fun c : Curve => img (bk f, c) :=
    measurable_img.comp (measurable_const.prodMk measurable_id)
  have hcc : (fun c : Curve => c.map f) =ᵐ[adjLaw k l m] fun c => img (bk f, c) := by
    filter_upwards [htr] with c hc
    unfold img
    rw [ite_eq_left hc]
    exact (N17_2Chart.map_congr hc hff).symm
  unfold inChart
  rw [Measure.map_congr hcc, Measure.map_apply hm (measurableSet_hit _ _)]
  refine le_trans (measure_mono_ae ?_) hb'
  filter_upwards [htr] with c hc h3
  change ¬ Disjoint (img (bk f, c)).trace _ at h3
  rw [img_trace hc, not_disjoint_iff] at h3
  obtain ⟨_, ⟨p, hp, rfl⟩, h4⟩ := h3
  rw [hff (hc hp)] at h4
  exact ⟨p, hp, h4⟩

/-- The bound for the restricted law, without zero steps. -/
theorem restricted_nz (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : ∀ d, q.required d ↔ d = s)
    (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) {E : Set Curve} (hE : MeasurableSet E) {b : ℝ≥0∞}
    (hb : ∀ S ∈ D1 s, q.redraw k S E ≤ b) : q.restricted k E ≤ b * q.restricted k univ := by
  obtain ⟨R, hR⟩ := rdk_one hk hq s
  have hPL := fun s => hasPair k hk s
  have hG : Measurable fun z : Curve × Walks => E.indicator (fun _ => (1 : ℝ≥0∞)) z.1 :=
    (measurable_const.indicator hE).comp measurable_fst
  have h := bi_one hk hPL hq he hs hz hR hG
  have e1 : ∫⁻ M, ∫⁻ W, E.indicator (fun _ => (1 : ℝ≥0∞)) ((M, W) : Curve × Walks).1 ∂q.K k M ∂q.restricted k =
      q.restricted k E := by
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_indicator_const hE, one_mul]
  rw [← e1, h]
  calc ∫⁻ M, ∫⁻ W, RG R (fun z : Curve × Walks => E.indicator (fun _ => (1 : ℝ≥0∞)) z.1) (M, W) ∂q.K k M ∂q.restricted k
      ≤ ∫⁻ _, b ∂q.restricted k := by
        refine lintegral_mono_ae ?_
        filter_upwards [one_ae hk hPL hq he hs hz hR.meas] with M hM
        calc _ ≤ ∫⁻ _, b ∂q.K k M := by
              refine lintegral_mono_ae ?_
              filter_upwards [hM] with W hW
              show ∫⁻ c, E.indicator (fun _ => (1 : ℝ≥0∞)) c ∂(R (shields W)) ≤ b
              rw [lintegral_indicator_const hE, one_mul, ← hR.eq _ hW]
              exact hb _ hW
          _ = b := by rw [lintegral_const, measure_univ, mul_one]
    _ = _ := lintegral_const _

/-- **The line stays away from a point of the required shore**, uniformly over all walls with nonnegative
ends. -/
theorem tight_one (hk : ordinary k) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (s : Side) (q : Profile), q.valid → q.endsOK → (∀ d, q.required d ↔ d = s) → q.r = r →
      ∀ x ∈ s.ray, q.ordinaryLaw k {d | ¬ Disjoint d.trace (nearSet x (η * |x|))} ≤ ENNReal.ofReal ε := by
  obtain ⟨η, h1, h2⟩ := redraw_far hk r hε
  refine ⟨η, h1, fun s q hq he hs hr x hx => ?_⟩
  have h3 := restricted_nz hk (nzp_valid hq) (nzp_ends he) (s := s) hs (fun d _ => nzw_diff _)
    (measurableSet_hit x (η * |x|)) (h2 s (nzp q) (nzp_valid hq) hs hr x hx)
  rw [nzp_restricted hk hq] at h3
  show (q.restricted k univ)⁻¹ * q.restricted k _ ≤ _
  calc _ ≤ (q.restricted k univ)⁻¹ * (ENNReal.ofReal ε * q.restricted k univ) := mul_le_mul_right h3 _
    _ = ENNReal.ofReal ε * ((q.restricted k univ)⁻¹ * q.restricted k univ) := by ring
    _ ≤ ENNReal.ofReal ε * 1 := mul_le_mul_right (ENNReal.inv_mul_le_one _) _
    _ = _ := mul_one _

end IGBlueprint.Lib.N9_6Fin
