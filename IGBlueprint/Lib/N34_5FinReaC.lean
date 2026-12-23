import IGBlueprint.Lib.N34_5FinReaL
import IGBlueprint.Lib.N34_5FinClk
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 34.5, step `ReadStep`: the clock of the spherical area is measurable

`exists_clk`, `exists_unclk`: the clock of the contour up to the mark and its inverse are measurable in the field and the time together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5Fin.Rea

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5FinPrj

section Det

variable {c c₁ : Contour}

theorem past_closed (h : c.atArea) (t : ℝ) : IsClosed (c.η '' Iic t) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨s, -, hs⟩ := past_far h t (Metric.closedBall x 1) (isCompact_closedBall x 1)
  have h1 : x ∈ closure (Metric.ball x 1 ∩ c.η '' Iic t) :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hx⟩
  have h2 : Metric.ball x 1 ∩ c.η '' Iic t ⊆ c.η '' Icc s t := by
    rintro _ ⟨hb, r, hr, rfl⟩
    refine ⟨r, ⟨?_, hr⟩, rfl⟩
    by_contra hc
    exact disjoint_left.1 hs ⟨r, (not_le.1 hc).le, rfl⟩ (Metric.ball_subset_closedBall hb)
  have h3 : IsClosed (c.η '' Icc s t) := (isCompact_Icc.image h.1.1).isClosed
  exact image_mono Icc_subset_Iic_self (h3.closure_subset_iff.2 h2 h1)

theorem mem_past (h : c.atArea) (t : ℝ) (z : ℂ) :
    z ∈ c.η '' Iic t ↔ ∀ n : ℕ, ∃ s : ℚ, ‖c.η (min s t) - z‖ < 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨r, hr, rfl⟩ n
    have h1 : Continuous fun s : ℝ => ‖c.η (min s t) - c.η r‖ := ((h.1.1.comp (continuous_id.min continuous_const)).sub continuous_const).norm
    have h2 : IsOpen {s : ℝ | ‖c.η (min s t) - c.η r‖ < 1 / ((n : ℝ) + 1)} := isOpen_lt h1 continuous_const
    obtain ⟨_, hs, s, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ h2 ⟨r, by
      show ‖c.η (min r t) - c.η r‖ < _
      rw [min_eq_left hr, sub_self, norm_zero]; positivity⟩
    exact ⟨s, hs⟩
  · intro h1
    refine (past_closed h t).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hs⟩ := h1 n
    exact ⟨_, ⟨min s t, show min (s : ℝ) t ≤ t from min_le_right _ _, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hs.trans hn⟩

/-- The inverse clock from the rational times. -/
theorem unclk_rat (h : c.atArea) {x T : ℝ} (hx : x ≤ clk c T) :
    (⨅ t : ℚ, if x ≤ clk c (min t T) then (((t : ℝ)) : EReal) else ⊤).toReal = unclk c x := by
  obtain ⟨s, hs, rfl⟩ := clk_surj h hx
  have h1 : (⨅ t : ℚ, if clk c s ≤ clk c (min t T) then (((t : ℝ)) : EReal) else ⊤) = ((s : ℝ) : EReal) := by
    refine iInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun t => ?_) fun w hw => ?_
    · split_ifs with h2
      · exact EReal.coe_le_coe_iff.2 (((clk_mono h).le_iff_le.1 h2).trans (min_le_left _ _))
      · exact le_top
    · obtain ⟨t, h2, h3⟩ := EReal.lt_iff_exists_rat_btwn.1 hw
      refine ⟨t, ?_⟩
      have h4 : s < t := EReal.coe_lt_coe_iff.1 h2
      rw [ite_eq_left ((clk_mono h).le_iff_le.2 (le_min h4.le hs))]
      exact h3
  rw [h1, EReal.toReal_coe, unclk_clk h]

variable {T a : ℝ}

/-- The clock depends on the past only. -/
theorem clk_shift (h : ∀ t ≤ T, c₁.η (t + a) = c.η t) {t : ℝ} (ht : t ≤ T) : clk c₁ (t + a) = clk c t := by
  have : c₁.η '' Iic (t + a) = c.η '' Iic t := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : r - a ≤ t := by have : r ≤ t + a := hr; linarith
      exact ⟨r - a, h1, by rw [← h _ (h1.trans ht), sub_add_cancel]⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r + a, add_le_add_left (a := a) hr, h r (le_trans hr ht)⟩
  unfold clk
  rw [this]

theorem unclk_shift (hc : c.atArea) (hc₁ : c₁.atArea) (h : ∀ t ≤ T, c₁.η (t + a) = c.η t) {x : ℝ} (hx : x ≤ clk c T) :
    unclk c x ≤ T ∧ unclk c₁ x = unclk c x + a := by
  obtain ⟨s, hs, rfl⟩ := clk_surj hc hx
  rw [unclk_clk hc]
  refine ⟨hs, ?_⟩
  rw [← clk_shift h hs, unclk_clk hc₁]

end Det

section Meas

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {e : PlaneField → Inward} {g : ℕ → PlaneField → ℤ}

theorem Good.area {j : ℕ} {h : PlaneField} (H : Good k u q L R e g j h) : (ctr k h).atArea := by
  obtain ⟨_, _, _, F, _, _⟩ := H.geo.world
  exact F.area

theorem meas_den : Measurable den := by unfold den; fun_prop

/-- **The clock up to the mark.** -/
theorem exists_clk (S : Setup k u q L R e g) (j : ℕ) : ∃ K : PlaneField × ℝ → ℝ, Measurable K ∧
    ∀ᵐ h ∂lawAt k u q j, ∀ t, clk (ctr k h) (min t (tm k q j h)) = K (h, t) := by
  have hT : AEMeasurable (tm k q j) (lawAt k u q j) := (aem_through S.toBase (q j)).mono_ac (law_ac j)
  let J : ((PlaneField × ℝ) × ℂ) → ℝ → ℂ := fun p s => N32_3Fin.cur (min s (min p.1.2 (hT.mk _ p.1.1))) (ctr k p.1.1)
  have hJ : ∀ s, Measurable fun p => J p s := fun s =>
    N32_3Fin.meas_cur.comp ((measurable_const.min ((measurable_snd.comp measurable_fst).min
      (hT.measurable_mk.comp (measurable_fst.comp measurable_fst)))).prodMk
      ((N32_3Fin.measurable_ctr S.flow).comp (measurable_fst.comp measurable_fst)))
  let A : Set ((PlaneField × ℝ) × ℂ) := {p | ∀ n : ℕ, ∃ s : ℚ, ‖J p s - p.2‖ < 1 / ((n : ℝ) + 1)}
  have hA : MeasurableSet A := by
    have : A = ⋂ n : ℕ, ⋃ s : ℚ, {p | ‖J p s - p.2‖ < 1 / ((n : ℝ) + 1)} := by ext p; simp [A]
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s =>
      measurableSet_lt ((hJ s).sub measurable_snd).norm measurable_const
  have h1 : StronglyMeasurable (A.indicator fun p => den p.2) :=
    ((meas_den.comp measurable_snd).indicator hA).stronglyMeasurable
  refine ⟨fun x => Real.log (∫ z, A.indicator (fun p => den p.2) (x, z)), Real.measurable_log.comp h1.integral_prod_right'.measurable, ?_⟩
  filter_upwards [good_ae S j, hT.ae_eq_mk] with h H h2 t
  show Real.log (∫ z in (ctr k h).η '' Iic _, den z) = _
  congr 1
  rw [← integral_indicator (meas_past H.area.1.1 _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h3 : z ∈ (ctr k h).η '' Iic (min t (tm k q j h)) ↔ ((h, t), z) ∈ A := by
    rw [mem_past H.area]
    refine forall_congr' fun n => exists_congr fun s => ?_
    have h4 : J ((h, t), z) s = (ctr k h).η (min s (min t (tm k q j h))) := by
      show N32_3Fin.cur (min s (min t (hT.mk _ h))) (ctr k h) = _
      rw [← h2]
      exact ite_eq_left ⟨H.area.1, H.area.2.1⟩
    rw [h4]
  by_cases h5 : ((h, t), z) ∈ A
  · simp only [indicator_of_mem h5, indicator_of_mem (h3.2 h5)]
  · simp only [indicator_of_notMem h5, indicator_of_notMem (fun h6 => h5 (h3.1 h6))]

/-- **The inverse clock up to the mark.** -/
theorem exists_unclk (S : Setup k u q L R e g) (j : ℕ) : ∃ W : PlaneField × ℝ → ℝ, Measurable W ∧
    ∀ᵐ h ∂lawAt k u q j, ∀ x, unclk (ctr k h) (min (clk (ctr k h) (tm k q j h)) x) = W (h, x) := by
  obtain ⟨K, hK, hKe⟩ := exists_clk S j
  have hT : AEMeasurable (tm k q j) (lawAt k u q j) := (aem_through S.toBase (q j)).mono_ac (law_ac j)
  let r : PlaneField → ℝ := fun h => K (h, hT.mk _ h)
  have hr : Measurable r := hK.comp (measurable_id.prodMk hT.measurable_mk)
  refine ⟨fun p => (⨅ t : ℚ, if min (r p.1) p.2 ≤ K (p.1, t) then (((t : ℝ)) : EReal) else ⊤).toReal,
    (Measurable.iInf fun t => Measurable.ite (measurableSet_le ((hr.comp measurable_fst).min measurable_snd)
      (hK.comp (measurable_fst.prodMk measurable_const))) measurable_const measurable_const).ereal_toReal, ?_⟩
  filter_upwards [good_ae S j, hT.ae_eq_mk, hKe] with h H h1 h2 x
  have h3 : r h = clk (ctr k h) (tm k q j h) := by
    show K (h, hT.mk _ h) = _
    rw [← h1, ← h2, min_self]
  rw [← unclk_rat H.area (min_le_left _ x)]
  simp only [h3, h2]

theorem clk_aem (S : Setup k u q L R e g) (j : ℕ) : AEMeasurable (fun h => clk (ctr k h) (tm k q j h)) (lawAt k u q j) := by
  obtain ⟨K, hK, hKe⟩ := exists_clk S j
  have hT : AEMeasurable (tm k q j) (lawAt k u q j) := (aem_through S.toBase (q j)).mono_ac (law_ac j)
  refine ⟨fun h => K (h, hT.mk _ h), hK.comp (measurable_id.prodMk hT.measurable_mk), ?_⟩
  filter_upwards [hT.ae_eq_mk, hKe] with h h1 h2
  rw [← h1, ← h2, min_self]

end Meas

end IGBlueprint.Lib.N34_5Fin.Rea
