import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N79_1FedBevSep

/-!
# `CutCoding` of node 78.1, lines: the order of two proper lines is a Borel condition

`Fam γ`: for each `ω` a continuous line from `re = -∞` to `re = ∞`, measurable in `ω` at each time. `lower_meas`: "the first line is below the second"
(`Passage.lower`) is an event. A side of a line is one component of the open complement, so each clause needs only countably many times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_CcdFin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One proper line. -/
structure Lin (γ : ℝ → ℂ) : Prop where
  cont : Continuous γ
  bot : Tendsto (fun t => (γ t).re) atBot atBot
  top : Tendsto (fun t => (γ t).re) atTop atTop

/-- A measurable family of proper lines. -/
structure Fam (γ : Ω → ℝ → ℂ) : Prop where
  lin : ∀ ω, Lin (γ ω)
  meas : ∀ t, Measurable fun ω => γ ω t

/-- The side of a line at the end `σ = ±1` of the vertical axis. -/
def sd (σ : ℝ) (γ : ℝ → ℂ) : Set ℂ := {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range γ)ᶜ (((σ * y : ℝ) : ℂ) * Complex.I)}

theorem above_eq (a : Passage) : a.above = sd 1 a.pos := by
  ext z; simp [Passage.above, sd]

theorem below_eq (a : Passage) : a.below = sd (-1) a.pos := by
  ext z
  have h : (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ ((y : ℂ) * Complex.I)) ↔
      ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (((-y : ℝ) : ℂ) * Complex.I) := by
    rw [← map_neg_atTop, eventually_map]
  simpa [Passage.below, sd] using h

theorem Lin.closed {γ : ℝ → ℂ} (h : Lin γ) : IsClosed (range γ) := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩).isClosed_range
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded, cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨tendsto_atTop_mono (fun t => (Complex.abs_re_le_norm (γ t))) (tendsto_abs_atBot_atTop.comp h.bot),
    tendsto_atTop_mono (fun t => (Complex.abs_re_le_norm (γ t))) (tendsto_abs_atTop_atTop.comp h.top)⟩

/-- High up and far down the vertical axis is free. -/
theorem Lin.axis {γ : ℝ → ℂ} (h : Lin γ) : ∃ M : ℝ, ∀ t, (γ t).re = 0 → |(γ t).im| ≤ M := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h.bot.eventually (eventually_lt_atBot 0))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (h.top.eventually (eventually_gt_atTop 0))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (Complex.continuous_im.comp h.cont).continuousOn
  refine ⟨M, fun t ht => ?_⟩
  have h1 : a ≤ t := by by_contra h; exact (ha t (not_le.1 h).le).ne ht
  have h2 : t ≤ b := by by_contra h; exact (hb t (not_le.1 h).le).ne' ht
  exact hM t ⟨h1, h2⟩

/-- Each side is one component. -/
theorem Lin.side {γ : ℝ → ℂ} (h : Lin γ) {σ : ℝ} (hσ : |σ| = 1) : ∃ M : ℝ, ∀ y > M,
    (((σ * y : ℝ) : ℂ) * Complex.I) ∈ (range γ)ᶜ ∧ sd σ γ = connectedComponentIn (range γ)ᶜ (((σ * y : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨M, hM⟩ := h.axis
  have h0 : ∀ y > max M 0, (((σ * y : ℝ) : ℂ) * Complex.I) ∈ (range γ)ᶜ := by
    rintro y hy ⟨t, ht⟩
    have := hM t (by rw [ht]; simp)
    rw [ht] at this
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, abs_mul, hσ, one_mul] at this
    exact absurd ((le_abs_self y).trans this) (not_le.2 ((le_max_left _ _).trans_lt hy))
  have h1 : ∀ y > max M 0, ∀ y' > max M 0, connectedComponentIn (range γ)ᶜ (((σ * y : ℝ) : ℂ) * Complex.I) =
      connectedComponentIn (range γ)ᶜ (((σ * y' : ℝ) : ℂ) * Complex.I) := by
    intro y hy y' hy'
    have hp : IsPreconnected ((fun y : ℝ => ((σ * y : ℝ) : ℂ) * Complex.I) '' Ioi (max M 0)) :=
      isPreconnected_Ioi.image _ (by fun_prop)
    refine connectedComponentIn_eq (hp.subset_connectedComponentIn (mem_image_of_mem _ hy) ?_ (mem_image_of_mem _ hy'))
    rintro _ ⟨u, hu, rfl⟩
    exact h0 u hu
  refine ⟨max M 0, fun y hy => ⟨h0 y hy, ?_⟩⟩
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, hu'⟩ := (((show ∀ᶠ y : ℝ in atTop, _ from hz)).and (eventually_gt_atTop (max M 0))).exists
    rwa [h1 y hy u hu']
  · intro hz
    show ∀ᶠ y : ℝ in atTop, _
    filter_upwards [eventually_gt_atTop (max M 0)] with u hu
    rwa [h1 u hu y hy]

theorem Lin.isOpen {γ : ℝ → ℂ} (h : Lin γ) {σ : ℝ} (hσ : |σ| = 1) : IsOpen (sd σ γ) := by
  obtain ⟨M, hM⟩ := h.side hσ
  rw [(hM (M + 1) (by linarith)).2]
  exact h.closed.isOpen_compl.connectedComponentIn

/-- A side is inside the same side of another line when the other line does not enter it. -/
theorem side_sub {γ δ : ℝ → ℂ} (h : Lin γ) (h' : Lin δ) {σ : ℝ} (hσ : |σ| = 1) : sd σ γ ⊆ sd σ δ ↔ ∀ t, δ t ∉ sd σ γ := by
  obtain ⟨M, hM⟩ := h.side hσ
  obtain ⟨M', hM'⟩ := h'.side hσ
  set y := max M M' + 1 with hy
  obtain ⟨a1, a2⟩ := hM y (by have := le_max_left M M'; linarith)
  obtain ⟨b1, b2⟩ := hM' y (by have := le_max_right M M'; linarith)
  constructor
  · intro hs t ht
    have := hs ht
    rw [b2] at this
    exact connectedComponentIn_subset _ _ this ⟨t, rfl⟩
  · intro hs
    rw [b2]
    have hc : IsPreconnected (sd σ γ) := by rw [a2]; exact isPreconnected_connectedComponentIn
    refine hc.subset_connectedComponentIn (by rw [a2]; exact mem_connectedComponentIn a1) ?_
    rintro z hz ⟨t, rfl⟩
    exact hs t hz

theorem lower_iff {a b : Passage} (ha : Lin a.pos) (hb : Lin b.pos) : a.lower b ↔ (∀ t, b.pos t ∉ sd (-1) a.pos) ∧ (∀ t, a.pos t ∉ sd 1 b.pos) ∧
    (∀ t, a.pos t ∈ closure (sd (-1) b.pos)) ∧ ∀ t, b.pos t ∈ closure (sd 1 a.pos) := by
  unfold Passage.lower
  rw [above_eq, above_eq, below_eq, below_eq, side_sub ha hb (by simp), side_sub hb ha (by simp), range_subset_iff, range_subset_iff]

/-! ### Events -/

theorem Fam.jt {γ : Ω → ℝ → ℂ} (h : Fam γ) : Measurable fun z : Ω × ℝ => γ z.1 z.2 :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t ω => γ ω t) (fun ω => (h.lin ω).cont)
    fun t => (h.meas t).stronglyMeasurable).measurable.comp measurable_swap

theorem Fam.code {γ : Ω → ℝ → ℂ} (h : Fam γ) : Piece.GACross.Code (fun ω => range (γ ω)) where
  closed ω := (h.lin ω).closed
  mem := by
    have h1 : MeasurableSet {z : Ω × ℂ | ∀ t : ℝ, 0 < dist (γ z.1 t) z.2} :=
      N79_1FedBev.all_pos (fun z => (h.lin z.1).cont.dist continuous_const) fun t => ((h.meas t).comp measurable_fst).dist measurable_snd
    convert h1.compl using 1
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, dist_pos, not_forall, not_not]
    exact Iff.rfl
  miss K hK := by
    rcases K.eq_empty_or_nonempty with rfl | hn
    · simp
    have h1 : MeasurableSet {ω : Ω | ∀ t : ℝ, 0 < Metric.infDist (γ ω t) K} :=
      N79_1FedBev.all_pos (fun ω => (Metric.continuous_infDist_pt K).comp (h.lin ω).cont) fun t => (Metric.continuous_infDist_pt K).measurable.comp (h.meas t)
    convert h1 using 1
    ext ω
    simp only [mem_ofPred_eq, ← hK.isClosed.notMem_iff_infDist_pos hn]
    exact ⟨fun h t ht => disjoint_left.1 h ht ⟨t, rfl⟩, fun h => disjoint_left.2 fun z hz ⟨t, ht⟩ => h t (ht ▸ hz)⟩

theorem side_iff {γ : ℝ → ℂ} (h : Lin γ) {σ : ℝ} (hσ : |σ| = 1) (z : ℂ) :
    z ∈ sd σ γ ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → z ∈ connectedComponentIn (range γ)ᶜ (((σ * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  constructor
  · intro hz
    obtain ⟨M, hM⟩ := eventually_atTop.1 (show ∀ᶠ y : ℝ in atTop, _ from hz)
    obtain ⟨N, hN⟩ := exists_nat_ge M
    exact ⟨N, fun n hn => hM n (hN.trans (by exact_mod_cast hn))⟩
  · rintro ⟨N, hN⟩
    obtain ⟨M, hM⟩ := h.side hσ
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 : M < ((max N n : ℕ) : ℝ) := hn.trans_le (by exact_mod_cast le_max_right _ _)
    rw [(hM _ h1).2]
    exact hN _ (le_max_left _ _)

theorem Fam.side_meas {γ : Ω → ℝ → ℂ} (h : Fam γ) {σ : ℝ} (hσ : |σ| = 1) : MeasurableSet {z : Ω × ℂ | z.2 ∈ sd σ (γ z.1)} := by
  have e : {z : Ω × ℂ | z.2 ∈ sd σ (γ z.1)} = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n,
      {z : Ω × ℂ | z.2 ∈ connectedComponentIn (range (γ z.1))ᶜ (((σ * (n : ℝ) : ℝ) : ℂ) * Complex.I)} := by
    ext z
    simp only [mem_iUnion, mem_iInter]
    exact side_iff (h.lin z.1) hσ z.2
  rw [e]
  exact .iUnion fun N => .iInter fun n => .iInter fun _ => Piece.GACross.measurableSet_component h.code _

/-- "The second line does not enter the side" is an event. -/
theorem Fam.off_meas {γ δ : Ω → ℝ → ℂ} (h : Fam γ) (h' : Fam δ) {σ : ℝ} (hσ : |σ| = 1) : MeasurableSet {ω | ∀ t, δ ω t ∉ sd σ (γ ω)} := by
  have e : {ω | ∀ t, δ ω t ∉ sd σ (γ ω)} = ⋂ q : ℚ, {ω | δ ω q ∉ sd σ (γ ω)} := by
    ext ω
    simp only [mem_iInter]
    refine ⟨fun h q => h q, fun hq t => ?_⟩
    have hc : IsClosed {t | δ ω t ∉ sd σ (γ ω)} := ((h.lin ω).isOpen hσ).isClosed_compl.preimage (h'.lin ω).cont
    exact hc.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact hq q) (Rat.denseRange_cast t)
  rw [e]
  exact .iInter fun q => ((measurable_id.prodMk (h'.meas q)) (h.side_meas hσ)).compl

/-- "The second line stays in the closure of the side" is an event. -/
theorem Fam.cl_meas {γ δ : Ω → ℝ → ℂ} (h : Fam γ) (h' : Fam δ) {σ : ℝ} (hσ : |σ| = 1) : MeasurableSet {ω | ∀ t, δ ω t ∈ closure (sd σ (γ ω))} := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have e : {ω | ∀ t, δ ω t ∈ closure (sd σ (γ ω))} = ⋂ q : ℚ, ⋂ n : ℕ, ⋃ r ∈ D, {ω | r ∈ sd σ (γ ω)} ∩ {ω | dist (δ ω q) r < 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro hq q n
      obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 (hq q) (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨r, hr, hr'⟩ := hd.exists_mem_open (((h.lin ω).isOpen hσ).inter (Metric.isOpen_ball (x := δ ω q) (ε := 1 / ((n : ℝ) + 1)))) ⟨z, hz, by rwa [Metric.mem_ball, dist_comm]⟩
      exact ⟨r, hr, hr'.1, by have := hr'.2; rwa [Metric.mem_ball, dist_comm] at this⟩
    · intro hq t
      have hc : IsClosed {t | δ ω t ∈ closure (sd σ (γ ω))} := isClosed_closure.preimage (h'.lin ω).cont
      refine hc.closure_subset_iff.2 ?_ (Rat.denseRange_cast t)
      rintro _ ⟨q, rfl⟩
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨r, -, h1, h2⟩ := hq q n
      exact ⟨r, h1, (show dist _ _ < _ from h2).trans hn⟩
  rw [e]
  exact .iInter fun q => .iInter fun n => .biUnion hD fun r _ =>
    ((measurable_id.prodMk measurable_const) (h.side_meas hσ)).inter (measurableSet_lt ((h'.meas q).dist measurable_const) measurable_const)

/-- **The order of two proper lines is an event.** -/
theorem lower_meas {a b : Ω → Passage} (ha : Fam fun ω => (a ω).pos) (hb : Fam fun ω => (b ω).pos) : MeasurableSet {ω | (a ω).lower (b ω)} := by
  have e : {ω | (a ω).lower (b ω)} = {ω | ∀ t, (b ω).pos t ∉ sd (-1) (a ω).pos} ∩ ({ω | ∀ t, (a ω).pos t ∉ sd 1 (b ω).pos} ∩
      ({ω | ∀ t, (a ω).pos t ∈ closure (sd (-1) (b ω).pos)} ∩ {ω | ∀ t, (b ω).pos t ∈ closure (sd 1 (a ω).pos)})) := by
    ext ω
    exact lower_iff (ha.lin ω) (hb.lin ω)
  rw [e]
  exact (ha.off_meas hb (by simp)).inter ((hb.off_meas ha (by simp)).inter ((hb.cl_meas ha (by simp)).inter (ha.cl_meas hb (by simp))))

end IGBlueprint.Lib.N78_CcdFin
