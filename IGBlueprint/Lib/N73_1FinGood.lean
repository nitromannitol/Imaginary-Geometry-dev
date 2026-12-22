import IGBlueprint.Lib.N73_1FinSw
import IGBlueprint.Lib.N23_1SeedAvoid
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N23_1FinPlane
import IGBlueprint.Lib.N20_1RadialEvents

/-! Regular plane rays: generated, transient, never at the origin, and
injective above the avoidance threshold. Almost every stationary ray is
regular, and joining keeps regularity. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.N20_0 RadSew

/-- A generated ray from zero to infinity which avoids both ends in between,
and which is injective when `b` holds. -/
structure Good (b : Prop) (r : PlaneRay) : Prop where
  gen : r.generated
  trans : Tendsto r.η atTop (Bornology.cobounded ℂ)
  ne : ∀ t, r.η t ≠ 0
  inj : b → Function.Injective r.η

/-- After an earlier cut the remaining domain lies strictly inside. -/
def Col (s : ℝ) (r : PlaneRay) : Prop :=
  ∃ (r₀ : ℝ) (p : ℝ≥0), r₀ + p = s ∧ closure ((r.inward r₀).dom p) ⊆ D

/-- The inward ray at zero is interior at positive times. -/
def Int0 (a : PlaneRay) : Prop := ∀ u : ℝ≥0, 0 < u → (a.inward 0).tip u ∈ D

variable {e a : PlaneRay} {s : ℝ}

theorem chart_tip (he : e.generated) (s : ℝ) (u : ℝ≥0) :
    e.inv s (pt ((e.inward s).tip u)) = pt (e.η (s + u)) :=
  (((he (s + u)).2.2.2 s (le_add_of_nonneg_right u.2)).2.2.2 u le_rfl).2.1

theorem late_notMem_trace (he : e.generated) {u : ℝ≥0} (h : (e.inward s).tip u ∈ D) :
    e.η (s + u) ∉ e.trace s := by
  intro hm
  have h1 := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated he s).1 h
  rw [chart_tip he] at h1
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt hm)

theorem late_ne (he : e.generated) {u : ℝ≥0} (h : (e.inward s).tip u ∈ D) {t : ℝ} (ht : t ≤ s) :
    e.η (s + u) ≠ e.η t :=
  fun hh => late_notMem_trace he h (hh ▸ mem_insert_of_mem _ ⟨t, ht, rfl⟩)

theorem late_ne_zero (he : e.generated) {u : ℝ≥0} (h : (e.inward s).tip u ∈ D) : e.η (s + u) ≠ 0 :=
  fun hh => late_notMem_trace he h (hh ▸ mem_insert _ _)

theorem Col.late (he : e.generated) (h : Col s e) {t : ℝ} (ht : s ≤ t) : e.η t ≠ 0 := by
  obtain ⟨r₀, p, rfl, hp⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, t = r₀ + ((p + u : ℝ≥0) : ℝ) :=
    ⟨(t - (r₀ + p)).toNNReal, by push_cast [Real.coe_toNNReal _ (sub_nonneg.2 ht)]; ring⟩
  refine late_ne_zero he (hp ?_)
  have hg : diskGenerated (e.inward r₀).W (p + u) :=
    (((he (r₀ + ((p + u : ℝ≥0) : ℝ))).2.2.2 r₀ (le_add_of_nonneg_right (p + u).2)).2.2.2 (p + u) le_rfl).1
  exact closure_mono (N20_2.radialDomain_anti le_self_add) (N20_2.radialTip_mem_closure hg)

theorem Col.join (h : Col s e) {s' : ℝ} (hs : s ≤ s') : Col s' (join e s a) := by
  obtain ⟨r₀, p, rfl, hp⟩ := h
  refine ⟨r₀, p + (s' - (r₀ + p)).toNNReal, ?_, ?_⟩
  · push_cast [Real.coe_toNNReal _ (sub_nonneg.2 hs)]; ring
  refine (closure_mono (N20_2.radialDomain_anti le_self_add)).trans ?_
  have hd : radialDomain ((N73_1Fin.join e (r₀ + p) a).inward r₀).W p = radialDomain (e.inward r₀).W p := by
    refine (radial_geometry_prefix_of_cis (T := p) (fun t ht => ?_) p le_rfl).1
    have h1 : joinU e.U (r₀ + p) a.U (r₀ + t) = e.U (r₀ + t) :=
      joinU_of_le _ _ (by have := NNReal.coe_le_coe.2 ht; linarith)
    have h0 : joinU e.U (r₀ + p) a.U r₀ = e.U r₀ := joinU_of_le _ _ (by have := p.2; linarith)
    simp only [PlaneRay.inward, PlaneRay.w, N73_1Fin.join, h1, h0]
  rw [hd]
  exact hp

theorem Col.mono (h : Col s e) {s' : ℝ} (hs : s ≤ s') : Col s' e := by
  obtain ⟨r₀, p, rfl, hp⟩ := h
  refine ⟨r₀, p + (s' - (r₀ + p)).toNNReal, ?_, ?_⟩
  · push_cast [Real.coe_toNNReal _ (sub_nonneg.2 hs)]; ring
  · exact (closure_mono (N20_2.radialDomain_anti le_self_add)).trans hp

theorem inward_join_self (h : st s e = st 0 a) : (join e s a).inward s = a.inward 0 := by
  have := inward_join h le_rfl
  rwa [add_zero] at this

theorem transient_join (he : e.generated) (ha : a.generated)
    (ht : Tendsto a.η atTop (Bornology.cobounded ℂ)) (h : st s e = st 0 a) :
    Tendsto (join e s a).η atTop (Bornology.cobounded ℂ) := by
  have h1 := N24_5Scale.transient_viewedAt ht (-s)
  rw [← tendsto_norm_atTop_iff_cobounded] at h1 ⊢
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-(10 * Real.exp s)) h1)
  have h2 := join_η_dist he ha h t
  have h3 := norm_sub_norm_le ((a.viewedAt (-s)).η t) ((join e s a).η t)
  rw [norm_sub_rev] at h3
  linarith

/-- Joining regular rays, when one of the two avoidance mechanisms works. -/
theorem Good.join {b b' : Prop} (he : Good b e) (ha : Good b' a) (h : st s e = st 0 a) (hbb : b → b')
    (hc : (b → Int0 a) ∧ (¬ b → Col s e)) : Good b (join e s a) := by
  have hg := join_generated he.gen ha.gen h
  have hin := inward_join_self h
  have hearly {t : ℝ} (ht : t ≤ s) := join_η_of_le he.gen ha.gen ht
  have hlate {t : ℝ} (ht : s < t) : ∃ u : ℝ≥0, 0 < u ∧ t = s + u :=
    ⟨(t - s).toNNReal, Real.toNNReal_pos.2 (sub_pos.2 ht), by rw [Real.coe_toNNReal _ (sub_pos.2 ht).le]; ring⟩
  have hne : ∀ t, (N73_1Fin.join e s a).η t ≠ 0 := by
    intro t
    rcases le_or_gt t s with ht | ht
    · rw [hearly ht]; exact he.ne t
    by_cases hb : b
    · obtain ⟨u, hu, rfl⟩ := hlate ht
      exact late_ne_zero hg (by rw [hin]; exact hc.1 hb u hu)
    · exact ((hc.2 hb).join le_rfl).late hg ht.le
  refine ⟨hg, transient_join he.gen ha.gen ha.trans h, hne, fun hb => ?_⟩
  have hD (u : ℝ≥0) (hu : 0 < u) : ((N73_1Fin.join e s a).inward s).tip u ∈ D := by
    rw [hin]; exact hc.1 hb u hu
  have hsep {t t' : ℝ} (ht : t ≤ s) (ht' : s < t') :
      (N73_1Fin.join e s a).η t' ≠ (N73_1Fin.join e s a).η t := by
    obtain ⟨u, hu, rfl⟩ := hlate ht'
    exact late_ne hg (hD u hu) ht
  intro t t' heq
  rcases le_or_gt t s with ht | ht <;> rcases le_or_gt t' s with ht' | ht'
  · rw [hearly ht, hearly ht'] at heq
    exact he.inj hb heq
  · exact (hsep ht ht' heq.symm).elim
  · exact (hsep ht' ht heq).elim
  · obtain ⟨u, hu, rfl⟩ := hlate ht
    obtain ⟨u', hu', rfl⟩ := hlate ht'
    have hinj := (N24_5Ray.atTip_of_generated hg s).1.1.1.2.2.1.injOn
    have h1 : pt (((N73_1Fin.join e s a).inward s).tip u) = pt (((N73_1Fin.join e s a).inward s).tip u') := by
      refine hinj (mem_image_of_mem pt (hD u hu)) (mem_image_of_mem pt (hD u' hu')) ?_
      rw [chart_tip hg, chart_tip hg, heq]
    rw [hin] at h1
    have h2 : pt (a.η (0 + u)) = pt (a.η (0 + u')) := by
      rw [← chart_tip ha.gen, ← chart_tip ha.gen, h1]
    have h3 := ha.inj (hbb hb) (OnePoint.coe_injective h2)
    linarith

/-! ### Stationary rays -/

/-- The seed with prescribed parameters. -/
def seed (q ρ μ : ℝ) : Seed := ⟨q, ρ, -μ * Real.sqrt q⟩

theorem wp_good {q ρ : ℝ} (μ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ) :
    ∀ᵐ e ∂wpLaw q ρ μ, Good (avoid q ≤ ρ) e ∧ (avoid q ≤ ρ → Int0 e) := by
  have hP := wp_law μ hq.1 hρ
  haveI := hP.1
  have hgen : ∀ᵐ e ∂wpLaw q ρ μ, e.generated := hP.2.1.mono fun _ h => h.1
  have htr : ∀ᵐ e ∂wpLaw q ρ μ, Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    (n20_1 q ρ μ hq.1 hρ).2.mono fun e he => N24_5.tendsto_cobounded_of_pt he
  have hne : ∀ᵐ e ∂wpLaw q ρ μ, ∀ t, e.η t ≠ 0 :=
    N23_1.ae_nonzero_of_stationary_transient (hgen.mono fun e he => N24_5.continuous_η_of_generated he) htr
      fun s => (hP.2.2 s).1
  by_cases hb : avoid q ≤ ρ
  · have hdisk : ∀ w x, x ∈ Icc 0 (2*Real.pi) →
        ∀ᵐ r ∂OneRadial q ρ (-μ) w x, ∀ t : ℝ≥0, 0 < t → r.tip t ∈ D :=
      fun w x hx => N29_1.ae_radial_interior (μ := -μ) (w := w) hq.1 hq.2.le hρ hb hx
    filter_upwards [hgen, htr, hne, N29_1.ae_inward_interior_of_disk hq.1 hρ hP hdisk] with e h1 h2 h3 h4
    refine ⟨⟨h1, h2, h3, fun _ => N29_1.injective_tip_of_interior_restarts h1 h4⟩, fun _ u hu => ?_⟩
    have := h4 0 u hu
    rwa [Rat.cast_zero] at this
  · filter_upwards [hgen, htr, hne] with e h1 h2 h3
    exact ⟨⟨h1, h2, h3, fun h => (hb h).elim⟩, fun h => (hb h).elim⟩

/-- The driver event of a strict inclusion by time `m`. -/
def colSet (m : ℕ) : Set Angle :=
  {W | ∃ t ≤ m, ∃ k : ℕ, ∀ z ∈ N20_1Z.Sd ∩ D, ‖radialInv (N20_1T.toC W) t z‖ ≤ 1 - 1 / ((k : ℝ) + 2)}

theorem measurableSet_colSet (m : ℕ) : MeasurableSet (colSet m) := by
  have hc : (N20_1Z.Sd ∩ D).Countable :=
    (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_left
  have : colSet m = ⋃ t : ℕ, ⋃ (_ : t ≤ m), ⋃ k : ℕ, ⋂ z ∈ N20_1Z.Sd ∩ D,
      {W : Angle | ‖radialInv (N20_1T.toC W) t z‖ ≤ 1 - 1 / ((k : ℝ) + 2)} := by
    ext r
    simp [colSet]
  rw [this]
  refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.biInter hc fun z hz => ?_
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
  exact measurableSet_le ((((N20_1T.continuous_radialInv_point t hz').measurable).comp
    N20_1T.measurable_toC).norm) measurable_const

theorem colSet_mono : Monotone colSet := by
  rintro m m' h W ⟨t, ht, k, hk⟩
  exact ⟨t, ht.trans h, k, hk⟩

theorem mem_iUnion_colSet {r : Radial} : r.W ∈ ⋃ m, colSet m ↔ r ∈ N20_1Z.Cc := by
  constructor
  · intro h
    obtain ⟨m, t, -, k, hk⟩ := mem_iUnion.1 h
    exact ⟨t, k, hk⟩
  · rintro ⟨t, k, hk⟩
    exact mem_iUnion.2 ⟨t, t, le_rfl, k, hk⟩

theorem closure_dom_of_colSet {r : Radial} (hc : Continuous r.W) {m : ℕ} (h : r.W ∈ colSet m) :
    closure (r.dom m) ⊆ D := by
  obtain ⟨t, ht, k, hk⟩ := h
  rw [N20_1T.toC_of_continuous hc] at hk
  simp only [ContinuousMap.coe_mk] at hk
  refine (closure_mono (N20_2.radialDomain_anti (Nat.cast_le.2 ht))).trans ?_
  have hb := N20_1Z.norm_le_of_dense ((radialInv_differentiableOn (RadSew.contW hc t)).continuousOn) hk
  have hsub : radialDomain r.W t ⊆ Metric.closedBall 0 (1 - 1 / ((k : ℝ) + 2)) := by
    rw [← (RadGen.bijOn_radialInv (RadSew.contW hc t)).image_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hb z hz)
  refine (closure_minimal hsub Metric.isClosed_closedBall).trans fun z hz => ?_
  show z ∈ Metric.ball (0 : ℂ) 1
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_ball_zero_iff]
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  linarith

/-- Below the avoidance threshold, every fixed cut has already left the origin
strictly outside its exterior domain. -/
theorem wp_col {q ρ : ℝ} (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) (hb : ¬ avoid q ≤ ρ) (s : ℝ) :
    ∀ᵐ e ∂wpLaw q ρ μ, Col s e := by
  have hP := wp_law μ hq hρ
  haveI := hP.1
  have hgen : ∀ᵐ e ∂wpLaw q ρ μ, e.generated := hP.2.1.mono fun _ h => h.1
  let S (m : ℕ) : Set PlaneRay := {e | (e.inward 0).W ∈ colSet m}
  have hSm (m : ℕ) : NullMeasurableSet (S m) (wpLaw q ρ μ) :=
    (N20_1R.measurable_W.comp_aemeasurable (aemeasurable_plane_inward
      (hP.2.1.mono fun e h => ⟨continuous_of_generated h.1, h.2.1⟩) (s := fun _ => 0)
      aemeasurable_const)).nullMeasurableSet_preimage (measurableSet_colSet m)
  have hSmono : Monotone S := fun m m' h e he => colSet_mono h he
  have hfull : wpLaw q ρ μ (⋃ m, S m) = 1 := by
    refine prob_compl_eq_zero_iff₀ (NullMeasurableSet.iUnion hSm) |>.1 (measure_eq_zero_iff_ae_notMem.2 ?_)
    have h := N23_1Fin.ae_inward_mem hρ hP (MeasurableSet.iUnion measurableSet_colSet) fun w x hx => by
      filter_upwards [(n20_1 q ρ (-μ) hq hρ).1 w x hx, N20_1G.good hq (μ := -μ) (w := w) hρ hx] with r hr hg
      obtain ⟨t, -, ht⟩ := hr.2 (not_le.1 hb)
      exact mem_iUnion_colSet.2 (N20_1.mem_Cc_of_compact_at_real hg.2.2.1 ⟨t, ht⟩)
    filter_upwards [h] with e he hn
    refine hn ?_
    have := he 0
    rw [Rat.cast_zero] at this
    obtain ⟨m, hm⟩ := mem_iUnion.1 this
    exact mem_iUnion.2 ⟨m, hm⟩
  have hbound (m : ℕ) : wpLaw q ρ μ {e | ¬ Col s e} ≤ 1 - wpLaw q ρ μ (S m) := by
    have hst := (hP.2.2 (s - m)).1
    have hV := N24_5.measurable_viewedAt (s - m)
    have h1 : wpLaw q ρ μ ((fun e : PlaneRay => e.viewedAt (s - m)) ⁻¹' S m) = wpLaw q ρ μ (S m) := by
      conv_rhs => rw [← hst]
      exact (Measure.map_apply₀ hV.aemeasurable (by rw [hst]; exact hSm m)).symm
    rw [← h1, ← prob_compl_eq_one_sub₀ ((hSm m).preimage ⟨hV, hst.le.absolutelyContinuous⟩)]
    refine measure_mono_ae ?_
    filter_upwards [hgen] with e he hn hS
    refine hn ?_
    have hS' : (e.inward (s - m)).W ∈ colSet m := by
      have := hS
      simp only [S, mem_preimage, mem_ofPred_eq, N24_5Scale.inward_viewedAt, zero_add] at this
      exact this
    have hc : Continuous (e.inward (s - m)).W := by
      have hU := (continuous_of_generated he).1
      change Continuous fun t : ℝ≥0 => e.w (s - m) - (e.U (s - m + t) - e.U (s - m))
      fun_prop
    exact ⟨s - m, m, by push_cast; ring, closure_dom_of_colSet hc hS'⟩
  have hlim : Tendsto (fun m => 1 - wpLaw q ρ μ (S m)) atTop (𝓝 (1 - 1)) := by
    refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inl ENNReal.one_ne_top)
    rw [← hfull]
    exact tendsto_measure_iUnion_atTop hSmono
  rw [tsub_self] at hlim
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

end IGBlueprint.Lib.N73_1Fin
