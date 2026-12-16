import IGBlueprint.Lib.N61_1P

/-!
# Node 2.9, target side: from the stopped curve back to the trace

For a generated stage, if the stopped path `a.path.through (box r).union` lies in the curve event
`Cev (box r).union r`, then the trace visits a real point beyond `1 + r` strictly before the
lifetime while staying more than `r` away from `1` (`evG_of_through`). A visit only at a finite
lifetime is excluded: the raw path would then sit at that real point from the visit on, never meet
the box, and the stopped curve would end there (`not_Cev_of_end`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_9

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N61_1 IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

theorem pt_mem_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h : z ∈ closure H := by
    rw [Metric.mem_closure_iff]
    intro e he
    refine ⟨z + ((e / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (z + ((e / 2 : ℝ) : ℂ) * Complex.I).im
      simp
      linarith
    · rw [dist_eq_norm, show z - (z + ((e / 2 : ℝ) : ℂ) * Complex.I) =
          -(((e / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

theorem mem_union_box {r : ℝ} {z : ℂ} (hz : 0 ≤ z.im) (h : ‖z - 1‖ ≤ r) :
    pt z ∈ (box r).union := by
  refine ⟨pt_mem_closure_half hz, fun e => OnePoint.coe_ne_infty z e,
    ⟨0, show 0 < 1 from Nat.one_pos⟩, ?_⟩
  change ‖z - ((1 : ℝ) : ℂ)‖ ≤ r
  rw [Complex.ofReal_one]
  exact h

theorem realPt_not_mem_union {r y : ℝ} (hy : 1 + r < y) : realPt y ∉ (box r).union := by
  refine not_mem_union_box ?_
  rw [show (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem time_mono {u u' : I} (h : u ≤ u') (h1 : (u' : ℝ) < 1) :
    ((u : ℝ) / (1 - u)).toNNReal ≤ ((u' : ℝ) / (1 - u')).toNNReal := by
  have hu : (u : ℝ) ≤ u' := h
  refine Real.toNNReal_le_toNNReal ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [u.2.1]

theorem raw_time {a : Stage} (hg : a.generated) (s : ℝ≥0) :
    ∃ u : I, (u : ℝ) = s / (1 + s) ∧ raw a u = pt (a.η s) := by
  have h1 : (0 : ℝ) < 1 + s := by positivity
  have hs : (0 : ℝ) ≤ s := NNReal.coe_nonneg s
  obtain ⟨u0, hu0⟩ : ∃ u0 : I, (u0 : ℝ) = s / (1 + s) :=
    ⟨⟨s / (1 + s), div_nonneg hs h1.le, (div_le_one h1).2 (by linarith)⟩, rfl⟩
  have hlt0 : (u0 : ℝ) < 1 := by rw [hu0, div_lt_one h1]; linarith
  have e1 : 1 - (s : ℝ) / (1 + s) = 1 / (1 + s) := by
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have e2 : (u0 : ℝ) / (1 - u0) = s := by
    rw [hu0, e1, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1.ne']
  refine ⟨u0, hu0, ?_⟩
  rw [raw_lt hg hlt0, e2, Real.toNNReal_coe]

theorem raw_end {a : Stage} (hg : a.generated) (hl : a.life ≠ ⊤) {u : I}
    (h : (u : ℝ) < 1 → a.life ≤ ((((u : ℝ) / (1 - u)).toNNReal : ℝ≥0) : ℝ≥0∞)) :
    raw a u = pt (a.η a.life.toNNReal) := by
  by_cases hu : (u : ℝ) < 1
  · rw [raw_lt hg hu, hg.2.2.1 _ (h hu)]
  · rw [raw_apply, if_pos (good_of_generated hg), Stage.fromTime, if_neg hu, Stage.endPoint,
      if_neg hl]

/-- A raw path sitting at a real point beyond `1 + r` from some time on, and avoiding the box
before, has its stopped path outside `Cev`. -/
theorem not_Cev_of_end {a : Stage} (hg : a.generated) {r y : ℝ} (hy : 1 + r < y) {u0 : I}
    (hafter : ∀ u : I, u0 ≤ u → raw a u = realPt y)
    (hbefore : ∀ u : I, u ≤ u0 → raw a u ∉ (box r).union) :
    a.path.through (box r).union ∉ Cev (box r).union r := by
  rintro ⟨-, hfin⟩
  have hm1 := matchCost_raw_path hg
  have hno : ∀ u : I, raw a u ∉ (box r).union := fun u => by
    rcases le_total u u0 with h | h
    · exact hbefore u h
    · rw [hafter u h]
      exact realPt_not_mem_union hy
  have hno' : ∀ v : I, a.path.rep v ∉ (box r).union := by
    intro v hv
    have hr : a.path.rep v ∈ range (raw a : I → Sph) := by
      rw [range_rep_eq hm1]
      exact ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hr
    exact hno u (by rw [hu]; exact hv)
  have hτ : tau a.path (box r).union = 1 := Subtype.ext (firstTime_eq_one hno')
  obtain ⟨s, h1, -, hs1⟩ := CurveRepMeasurable.exists_match_point
    (matchCost_through a.path (box r).union) 1
  rw [hs1 rfl, cut_one, hτ] at h1
  obtain ⟨s', h2, -, hs2⟩ := CurveRepMeasurable.exists_match_point
    (show matchCost a.path.rep (raw a) = 0 by rw [matchCost_comm]; exact hm1) 1
  rw [hs2 rfl, hafter 1 unitInterval.le_one'] at h2
  rw [h1, h2] at hfin
  rcases hfin with h | h
  · exact OnePoint.coe_ne_infty _ h
  · exact realPt_not_mem_union hy h

/-- **The target side, deterministic.** -/
theorem evG_of_through {a : Stage} (hg : a.generated) {r : ℝ} (hr : 0 < r)
    (h : a.path.through (box r).union ∈ Cev (box r).union r) : a ∈ evG r := by
  have hC := h
  have hm1 := matchCost_raw_path hg
  have hm2 := matchCost_through a.path (box r).union
  obtain ⟨⟨u, y, hy, hu⟩, hfin⟩ := h
  have hran : realPt y ∈ range (cut.curry (a.path.rep, tau a.path (box r).union) : I → Sph) := by
    rw [← range_rep_eq hm2]
    exact ⟨u, hu⟩
  obtain ⟨s1, hs1⟩ := hran
  have hv : a.path.rep (tmul (tau a.path (box r).union) s1) = realPt y := hs1
  obtain ⟨s, h1, -, hs⟩ := CurveRepMeasurable.exists_match_point hm2 1
  rw [hs rfl, cut_one] at h1
  have hyU := realPt_not_mem_union hy
  have hlt : tmul (tau a.path (box r).union) s1 < tau a.path (box r).union := by
    refine lt_of_le_of_ne (tmul_le _ _) fun he => ?_
    rw [he] at hv
    rw [h1, hv] at hfin
    rcases hfin with h | h
    · exact OnePoint.coe_ne_infty _ h
    · exact hyU h
  have hpre : realPt y ∈ preIn a.path.rep (box r).union :=
    ⟨_, hv, fun v' hv' => rep_not_mem_of_lt a.path _
      (show (v' : ℝ) < a.path.firstTime (box r).union from lt_of_le_of_lt hv' hlt)⟩
  obtain ⟨u0, hu0, hu0'⟩ := preIn_subset
    (show matchCost a.path.rep (raw a) = 0 by rw [matchCost_comm]; exact hm1) _ hpre
  by_cases hu1 : (u0 : ℝ) < 1
  · obtain ⟨t, ht⟩ : ∃ t, t = ((u0 : ℝ) / (1 - u0)).toNNReal := ⟨_, rfl⟩
    rw [raw_lt hg hu1, ← ht] at hu0
    have hη : a.η t = y := OnePoint.coe_injective hu0
    by_cases hlife : (t : ℝ≥0∞) < a.life
    · refine ⟨t, hlife, y, hy, hη, fun s hs => ?_⟩
      obtain ⟨u', hu'eq, hraw⟩ := raw_time hg s
      have hnn : (0 : ℝ) ≤ (u0 : ℝ) / (1 - u0) := div_nonneg u0.2.1 (by linarith)
      have hst : (s : ℝ) ≤ (u0 : ℝ) / (1 - u0) := by
        have := NNReal.coe_le_coe.2 hs
        rw [ht, Real.coe_toNNReal _ hnn] at this
        exact this
      have hs0 : (0 : ℝ) ≤ s := NNReal.coe_nonneg s
      have hle : u' ≤ u0 := by
        show (u' : ℝ) ≤ u0
        rw [le_div_iff₀ (by linarith)] at hst
        rw [hu'eq, div_le_iff₀ (by positivity)]
        nlinarith
      have him : 0 ≤ (a.η s).im :=
        hg.2.1 s ((ENNReal.coe_le_coe.2 hs).trans hlife.le)
      refine lt_of_not_ge fun hle2 => hu0' u' hle ?_
      rw [hraw]
      exact mem_union_box him hle2
    · exfalso
      push_neg at hlife
      have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hlife
      have hend : a.η a.life.toNNReal = y := by
        rw [← hg.2.2.1 t hlife]
        exact hη
      refine not_Cev_of_end hg hy (u0 := u0) (fun u hu => ?_) hu0' hC
      show raw a u = pt (y : ℂ)
      rw [raw_end hg hl fun h1 => by
        have := time_mono hu h1
        rw [← ht] at this
        exact hlife.trans (ENNReal.coe_le_coe.2 this), hend]
  · exfalso
    have hone : u0 = 1 := Subtype.ext (le_antisymm u0.2.2 (not_lt.1 hu1))
    refine not_Cev_of_end hg hy (u0 := u0) (fun u hu => ?_) hu0' hC
    have : u = u0 := le_antisymm (by rw [hone]; exact unitInterval.le_one') hu
    rw [this]
    exact hu0

end IGBlueprint.Lib.N2_9
