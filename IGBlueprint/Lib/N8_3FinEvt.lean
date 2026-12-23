import IGBlueprint.Lib.N8_3FinSep
import IGBlueprint.Lib.N8_1FinAlign
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 8.3: the measurable events

* `Big N s`: the trace, the driver or one of the two gaps at `s` is large up to time `s`;
* `Back R s`: infinite lifetime, and a visit of the ball of radius `R` after `s`;
* `Ok t R L`: the measurable form of a common part up to `t` with later parts far away.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3Fin

open IGBlueprint IGBlueprint.Lib.PathMeasurable

/-! ### Rational times -/

theorem le_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) {N : ℝ} {s : ℝ≥0}
    (h : ∀ q : ℚ, (q : ℝ).toNNReal ≤ s → f (q : ℝ).toNNReal ≤ N) (r : ℝ≥0) (hr : r ≤ s) :
    f r ≤ N := by
  by_contra hlt
  push Not at hlt
  rcases eq_or_ne r 0 with h0 | h0
  · have := h 0 (by simp)
    rw [h0] at hlt
    simp only [Rat.cast_zero, Real.toNNReal_zero] at this
    exact absurd this (not_le.2 hlt)
  · have h0' : 0 < r := pos_iff_ne_zero.2 h0
    have hev : ∀ᶠ x in 𝓝[<] r, N < f x :=
      ((hf.tendsto r).mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds hlt)
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0').1 hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hb)
    have hq0 : (0 : ℝ) ≤ q := b.coe_nonneg.trans hq1.le
    have e : ((q : ℝ).toNNReal : ℝ) = q := Real.coe_toNNReal _ hq0
    have h1 : b < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, e]; exact hq1
    have h2 : (q : ℝ).toNNReal < r := by rw [← NNReal.coe_lt_coe, e]; exact hq2
    exact absurd (h q (h2.le.trans hr)) (not_le.2 (hbs ⟨h1, h2⟩))

theorem ge_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f) {N : ℝ} {s : ℝ≥0}
    (h : ∀ q : ℚ, s ≤ (q : ℝ).toNNReal → N ≤ f (q : ℝ).toNNReal) (r : ℝ≥0) (hr : s ≤ r) :
    N ≤ f r := by
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ x in 𝓝[>] r, f x < N :=
    ((hf.tendsto r).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hlt)
  obtain ⟨b, hb, hbs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one r)).1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hb)
  have hq0 : (0 : ℝ) ≤ q := r.coe_nonneg.trans hq1.le
  have e : ((q : ℝ).toNNReal : ℝ) = q := Real.coe_toNNReal _ hq0
  have h1 : r < (q : ℝ).toNNReal := by rw [← NNReal.coe_lt_coe, e]; exact hq1
  have h2 : (q : ℝ).toNNReal < b := by rw [← NNReal.coe_lt_coe, e]; exact hq2
  exact absurd (h q (hr.trans h1.le)) (not_le.2 (hbs ⟨h1, h2⟩))

theorem eq_of_rat_le {X : Type*} [MetricSpace X] {f g : ℝ≥0 → X} (hf : Continuous f)
    (hg : Continuous g) {s : ℝ≥0}
    (h : ∀ q : ℚ, (q : ℝ).toNNReal ≤ s → f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) (r : ℝ≥0)
    (hr : r ≤ s) : f r = g r :=
  dist_le_zero.1 (le_of_rat (hf.dist hg) (fun q hq => (dist_eq_zero.2 (h q hq)).le) r hr)

/-! ### Measurability -/

theorem measurable_stage_drive : Measurable fun a : Stage => a.toDrive :=
  measurable_fst.comp N2_6.measurable_stageObs

theorem measurable_W_at (t : ℝ≥0) : Measurable fun a : Stage => a.W t :=
  (measurable_drive_W t).comp measurable_stage_drive

theorem measurable_V_at (s : Side) (i : ℕ) (t : ℝ≥0) : Measurable fun a : Stage => a.V s i t :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
    (measurable_fst.comp (measurable_snd.comp
      (N2_6.measurable_driveObs.comp measurable_stage_drive)))))

/-- The trace and the driver are continuous. -/
def Cont (a : Stage) : Prop := Continuous a.η ∧ Cts a.toDrive

theorem measurableSet_Cont : MeasurableSet {a : Stage | Cont a} :=
  measurableSet_cont.inter (measurable_stage_drive measurableSet_cts)

theorem cont_of {w : Word} {a : Stage} (h : N7_3Fin.Facts w a) : Cont a :=
  ⟨N2_5.continuous_eta_of_generated h.gen, h.frozen.1, h.frozen.2.1⟩

/-! ### Large values -/

/-- Large values up to time `s`. -/
def Big (N : ℝ) (s : ℝ≥0) : Set Stage :=
  (⋃ q : ℚ, {a | (q : ℝ).toNNReal ≤ s ∧
    (N < |a.W (q : ℝ).toNNReal| ∨ N < ‖a.η (q : ℝ).toNNReal‖)}) ∪
  ({a | N < a.V .right 0 s - a.W s} ∪ {a | N < a.W s - a.V .left 0 s})

theorem measurableSet_big (N : ℝ) (s : ℝ≥0) : MeasurableSet (Big N s) := by
  refine (MeasurableSet.iUnion fun q => ?_).union
    ((measurableSet_lt measurable_const ((measurable_V_at _ _ _).sub (measurable_W_at _))).union
      (measurableSet_lt measurable_const ((measurable_W_at _).sub (measurable_V_at _ _ _))))
  exact (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (measurable_W_at _).abs).union
      (measurableSet_lt measurable_const (measurable_eta_at _).norm))

theorem not_big {N : ℝ} {s : ℝ≥0} {a : Stage} (hc : Cont a) (h : a ∉ Big N s) :
    (∀ r ≤ s, |a.W r| ≤ N) ∧ (∀ r ≤ s, ‖a.η r‖ ≤ N) ∧ a.V .right 0 s - a.W s ≤ N ∧
      a.W s - a.V .left 0 s ≤ N := by
  simp only [Big, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at h
  exact ⟨le_of_rat hc.2.1.abs fun q hq => (h.1 q hq).1,
    le_of_rat hc.1.norm fun q hq => (h.1 q hq).2, h.2.1, h.2.2⟩

/-- Large values are unlikely. -/
theorem exists_big {μ : Measure Stage} [IsFiniteMeasure μ] (h : ∀ᵐ a ∂μ, Cont a) (s : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℝ, N₀ ≤ N → μ (Big N s) ≤ ε := by
  have hanti : ∀ {N N' : ℝ}, N ≤ N' → Big N' s ⊆ Big N s := by
    intro N N' hN a ha
    rcases ha with ha | ha | ha
    · obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 ha
      exact .inl (mem_iUnion.2 ⟨q, hq, hq'.imp hN.trans_lt hN.trans_lt⟩)
    · exact .inr (.inl (hN.trans_lt ha))
    · exact .inr (.inr (hN.trans_lt ha))
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Big (n : ℝ) s)
    (fun n => (measurableSet_big _ _).nullMeasurableSet)
    (fun n m hnm => hanti (Nat.cast_le.2 hnm)) ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n : ℕ, Big (n : ℝ) s) = 0 := by
    refine measure_mono_null (show _ ⊆ {a | ¬ Cont a} from fun a ha hc => ?_) (ae_iff.1 h)
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_bound_of_continuousOn
      hc.2.1.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_bound_of_continuousOn
      hc.1.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge (max (max C₁ C₂)
      (max (a.V .right 0 s - a.W s) (a.W s - a.V .left 0 s)))
    rcases mem_iInter.1 ha n with ha | ha | ha
    · obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 ha
      rcases hq' with hq' | hq'
      · exact absurd ((hC₁ _ ⟨bot_le, hq⟩).trans
          (((le_max_left _ _).trans (le_max_left _ _)).trans hn)) (not_le.2 hq')
      · exact absurd ((hC₂ _ ⟨bot_le, hq⟩).trans
          (((le_max_right _ _).trans (le_max_left _ _)).trans hn)) (not_le.2 hq')
    · exact absurd (((le_max_left _ _).trans (le_max_right _ _)).trans hn) (not_le.2 ha)
    · exact absurd (((le_max_right _ _).trans (le_max_right _ _)).trans hn) (not_le.2 ha)
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, fun N hN => (measure_mono (hanti hN)).trans hn⟩

/-! ### Returns to a ball -/

/-- Infinite lifetime, and a visit of the ball after `s`. -/
def Back (R : ℝ) (s : ℝ≥0) : Set Stage :=
  {a | a.life = ⊤} ∩ ⋃ q : ℚ, {a | s ≤ (q : ℝ).toNNReal ∧ ‖a.η (q : ℝ).toNNReal‖ < R}

theorem measurableSet_back (R : ℝ) (s : ℝ≥0) : MeasurableSet (Back R s) :=
  (measurable_life (measurableSet_singleton _)).inter (MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter (measurableSet_lt (measurable_eta_at _).norm measurable_const))

theorem not_back {R : ℝ} {s : ℝ≥0} {a : Stage} (hc : Cont a) (hl : a.life = ⊤)
    (h : a ∉ Back R s) : ∀ r, s ≤ r → R ≤ ‖a.η r‖ := by
  refine ge_of_rat hc.1.norm fun q hq => ?_
  by_contra hlt
  exact h ⟨hl, mem_iUnion.2 ⟨q, hq, not_le.1 hlt⟩⟩

/-- Late returns are unlikely. -/
theorem exists_back {μ : Measure Stage} [IsFiniteMeasure μ]
    (h : ∀ᵐ a ∂μ, a.life = ⊤ → Tendsto (fun t => ‖a.η t‖) atTop atTop) (R : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ s : ℝ≥0, μ (Back R s) ≤ ε := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Back R (n : ℝ≥0))
    (fun n => (measurableSet_back _ _).nullMeasurableSet)
    (fun n m hnm a ha => ⟨ha.1, by
      obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 ha.2
      exact mem_iUnion.2 ⟨q, (Nat.cast_le.2 hnm).trans hq, hq'⟩⟩) ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n : ℕ, Back R (n : ℝ≥0)) = 0 := by
    refine measure_mono_null (show _ ⊆ {a : Stage | ¬ (a.life = ⊤ →
      Tendsto (fun t => ‖a.η t‖) atTop atTop)} from fun a ha hc => ?_) (ae_iff.1 h)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hc (mem_iInter.1 ha 0).1).eventually_ge_atTop R)
    obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨q, hq, hq'⟩ := mem_iUnion.1 (mem_iInter.1 ha n).2
    exact absurd (hT _ (hn.trans hq)) (not_le.2 hq')
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, hn⟩

/-! ### The common part -/

/-- The measurable form of `CommonCut` with the time `t`. -/
def Ok (t : ℝ≥0) (R L : ℝ) : Set (Stage × Stage) :=
  {p | p.1.life = ⊤}ᶜ ∪ (({p | Cont p.1} ∩ {p | Cont p.2}) ∩ {p | (t : ℝ≥0∞) < p.2.life} ∩
    (⋂ q : ℚ, {_p | (q : ℝ).toNNReal ≤ t}ᶜ ∪
      ({p | p.1.η (q : ℝ).toNNReal = p.2.η (q : ℝ).toNNReal} ∩
        {p | p.1.W (q : ℝ).toNNReal = p.2.W (q : ℝ).toNNReal})) ∩
    (⋂ q : ℚ, {_p | t ≤ (q : ℝ).toNNReal}ᶜ ∪
      ({p | R ≤ ‖p.1.η (q : ℝ).toNNReal‖} ∩ {p | R ≤ ‖p.2.η (q : ℝ).toNNReal‖})) ∩
    ({p | p.2.life = ⊤} ∪ {p | endPt p.2 ∈ realPt '' Iic (-L)}))

theorem measurableSet_ok (t : ℝ≥0) (R L : ℝ) : MeasurableSet (Ok t R L) := by
  have hr : MeasurableSet (realPt '' Iic (-L)) := by
    have : BorelSpace (OnePoint ℂ) := sph_borel
    have he : realPt '' Iic (-L) = pt '' ((fun x : ℝ => (x : ℂ)) '' Iic (-L)) := by
      rw [image_image]; rfl
    rw [he]
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).measurableEmbedding.measurableSet_image.2
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Iic).measurableSet
  have l1 : Measurable fun p : Stage × Stage => p.1.life := measurable_life.comp measurable_fst
  have l2 : Measurable fun p : Stage × Stage => p.2.life := measurable_life.comp measurable_snd
  have e1 : ∀ t, Measurable fun p : Stage × Stage => p.1.η t := fun t =>
    (measurable_eta_at t).comp measurable_fst
  have e2 : ∀ t, Measurable fun p : Stage × Stage => p.2.η t := fun t =>
    (measurable_eta_at t).comp measurable_snd
  have w1 : ∀ t, Measurable fun p : Stage × Stage => p.1.W t := fun t =>
    (measurable_W_at t).comp measurable_fst
  have w2 : ∀ t, Measurable fun p : Stage × Stage => p.2.W t := fun t =>
    (measurable_W_at t).comp measurable_snd
  refine (l1 (measurableSet_singleton _)).compl.union (((((
    (measurable_fst measurableSet_Cont).inter (measurable_snd measurableSet_Cont)).inter
    (measurableSet_lt measurable_const l2)).inter (MeasurableSet.iInter fun q => ?_)).inter
    (MeasurableSet.iInter fun q => ?_)).inter ((l2 (measurableSet_singleton _)).union
      ((measurable_endPt.comp measurable_snd) hr)))
  · exact (MeasurableSet.const _).compl.union ((measurableSet_eq_fun (e1 _) (e2 _)).inter
      (measurableSet_eq_fun (w1 _) (w2 _)))
  · exact (MeasurableSet.const _).compl.union ((measurableSet_le measurable_const (e1 _).norm).inter
      (measurableSet_le measurable_const (e2 _).norm))

theorem commonCut_of_ok {t : ℝ≥0} (ht : 0 < t) {R L B : ℝ} (hB : B < R) {p : Stage × Stage}
    (h : p ∈ Ok t R L) (hl : p.1.life = ⊤) : CommonCut B L p.1 p.2 := by
  rcases h with h | ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  · exact absurd hl h
  have h4' := fun q (hq : ((q : ℚ) : ℝ).toNNReal ≤ t) =>
    (mem_iInter.1 h4 q).resolve_left fun h => h hq
  have h5' := fun q (hq : t ≤ ((q : ℚ) : ℝ).toNNReal) =>
    (mem_iInter.1 h5 q).resolve_left fun h => h hq
  refine ⟨t, ht, h3, fun u hu => ⟨eq_of_rat_le h1.1 h2.1 (fun q hq => (h4' q hq).1) u hu,
    eq_of_rat_le h1.2.1 h2.2.1 (fun q hq => (h4' q hq).2) u hu⟩, fun u hu =>
    ⟨hB.trans_le (ge_of_rat h1.1.norm (fun q hq => (h5' q hq).1) u hu),
      hB.trans_le (ge_of_rat h2.1.norm (fun q hq => (h5' q hq).2) u hu)⟩, fun hfin => ?_⟩
  obtain ⟨x, hx, hxe⟩ := h6.resolve_left hfin.ne
  exact ⟨x, hx, by rw [← endPt_eq h2.1, hxe]⟩

theorem ok_of {t : ℝ≥0} {R L : ℝ} {a b : Stage} (h1 : Cont a) (h2 : Cont b)
    (h : a.life = ⊤ → (t : ℝ≥0∞) < b.life ∧ (∀ u ≤ t, a.η u = b.η u ∧ a.W u = b.W u) ∧
      (∀ u, t ≤ u → R ≤ ‖a.η u‖ ∧ R ≤ ‖b.η u‖) ∧
      (b.life < ⊤ → ∃ x : ℝ, x ≤ -L ∧ b.endPoint = realPt x)) : (a, b) ∈ Ok t R L := by
  by_cases hl : a.life = ⊤
  · obtain ⟨h3, h4, h5, h6⟩ := h hl
    refine .inr ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, mem_iInter.2 fun q => ?_⟩, mem_iInter.2 fun q => ?_⟩, ?_⟩
    · by_cases hq : (q : ℝ).toNNReal ≤ t
      · exact .inr (h4 _ hq)
      · exact .inl hq
    · by_cases hq : t ≤ (q : ℝ).toNNReal
      · exact .inr (h5 _ hq)
      · exact .inl hq
    · by_cases hb : b.life = ⊤
      · exact .inl hb
      · obtain ⟨x, hx, hxe⟩ := h6 (lt_top_iff_ne_top.2 hb)
        exact .inr ⟨x, hx, by rw [← hxe]; exact (endPt_eq h2.1).symm⟩
  · exact .inl hl

end IGBlueprint.Lib.N8_3Fin
