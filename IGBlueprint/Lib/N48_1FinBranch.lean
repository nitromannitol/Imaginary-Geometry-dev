import IGBlueprint.Lib.N48_1FinPocket
import IGBlueprint.Lib.N61_1F
import IGBlueprint.S29ThreeData

/-!
# Node 48.1: contacts of the middle ray, given the outer rays

`Mid`: what node 29.9 says about the middle ray over fixed outer rays. `branch_law`: at a time of the first ray off the third
ray the contacts of the middle ray are read by a chordal path. `mid_hit`: every stretch of the first ray off the third ray is
hit with positive probability. `mid_near`: next to a contact of the first and the third ray there are contacts of the middle
ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (ProperLine)

section Scale
variable {k l r : ℝ}

/-- The chordal path with one weight on each side does not depend on the scale. -/
theorem adj_dil (hk : 0 < k) {Q : Curve → Prop} (h : ∀ᵐ c ∂adjLaw k l r, Q c) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ c ∂adjLaw k l r, Q (c.map (dilation t)) := by
  have h1 := N61_1.chordal_wdil' (w := .adjacent l r) hk (N3_2.ordered_adj l r) ht
  have h2 : N61_1.wdil t (.adjacent l r) = .adjacent l r := by simp [N61_1.wdil, Word.adjacent]
  rw [h2] at h1
  unfold adjLaw at h ⊢
  rw [h1] at h
  exact ae_of_ae_map (N61_1.measurable_cmap (N61_1.continuous_dilation ht.ne')).aemeasurable h

theorem mem_dil {c : Curve} {t x : ℝ} (ht : 0 < t) : realPt x ∈ (c.map (dilation t)).trace ↔ realPt (t⁻¹ * x) ∈ c.trace := by
  rw [N6_3Fin.map_trace_of (N61_1.continuous_dilation ht.ne')]
  have h : dilation t (realPt (t⁻¹ * x)) = realPt x := by rw [N61_1.dilation_realPt, mul_inv_cancel_left₀ ht.ne']
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← h] at he
    exact N61_1.dilation_injective ht.ne' he ▸ hz
  · exact fun hz => ⟨_, hz, h⟩

/-- The path touches the right half line close to both ends, at all scales. -/
theorem both_ends (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) :
    ∀ᵐ c ∂adjLaw k l r, ∀ n : ℕ, (∃ x, x < -(n : ℝ) ∧ realPt (Real.exp x) ∈ c.trace) ∧
      ∃ x, (n : ℝ) < x ∧ realPt (Real.exp x) ∈ c.trace := by
  refine ae_all_iff.2 fun n => ?_
  have e : ∀ x y : ℝ, (Real.exp x)⁻¹ * y = Real.exp (-x) * y := fun x y => by rw [Real.exp_neg]
  filter_upwards [adj_dil hk.1 (N15_7Fin.near_ae hk hl hr h) (Real.exp_pos n),
    adj_dil hk.1 (N15_7Fin.far_ae hk hl hr h) (Real.exp_pos (-(n : ℝ)))] with c ⟨t, ht, x, hx, h1⟩ ⟨t', ht', x', hx', h2⟩
  have h3 : realPt x ∈ (c.map (dilation (Real.exp n))).trace := h1 ▸ N9_8.run_mem_trace _ t
  have h4 : realPt x' ∈ (c.map (dilation (Real.exp (-(n : ℝ))))).trace := h2 ▸ N9_8.run_mem_trace _ t'
  rw [mem_dil (Real.exp_pos _), e] at h3 h4
  have hx0 : 0 < x' := one_pos.trans hx'
  refine ⟨⟨-n + Real.log x, ?_, ?_⟩, ⟨n + Real.log x', ?_, ?_⟩⟩
  · linarith [Real.log_neg hx.1 hx.2]
  · rwa [Real.exp_add, Real.exp_log hx.1]
  · linarith [Real.log_pos hx']
  · rwa [Real.exp_add, Real.exp_log hx0, ← neg_neg (n : ℝ)]

/-- The path touches every interval of the right half line with positive probability. -/
theorem hit_real (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) {x y : ℝ} (hxy : x < y) :
    ¬ ∀ᵐ c ∂adjLaw k l r, ∀ u ∈ Icc x y, realPt (Real.exp u) ∉ c.trace := by
  intro hn
  have hP : IsProbabilityMeasure (adjLaw k l r) := StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj l r)
  have h1 : ∀ᵐ c ∂adjLaw k l r, ∀ q : ℚ, ∀ u ∈ Icc x y, realPt (Real.exp (-q + u)) ∉ c.trace := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [adj_dil hk.1 hn (Real.exp_pos q)] with c hc u hu h2
    refine hc u hu ((mem_dil (Real.exp_pos _)).2 ?_)
    rwa [← Real.exp_neg, ← Real.exp_add]
  obtain ⟨c, h2, h3⟩ := (h1.and (both_ends hk hl hr h)).exists
  obtain ⟨u, -, hu⟩ := (h3 0).1
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - u < y - u by linarith)
  refine h2 q (q + u) ⟨by linarith, by linarith⟩ ?_
  rwa [neg_add_cancel_left]

end Scale

variable {Y : Type} [MeasurableSpace Y]

/-- **The middle ray over fixed outer rays.** -/
structure Mid (κ : Measure Y) (p : Seed) (θ : Fin 3 → ℝ) (a c : PlaneRay) (b : Y → PlaneRay) : Prop where
  prob : IsProbabilityMeasure κ
  meas : AEMeasurable (fun y => (b y).sequence) κ
  outer : Pair p (θ 0) (θ 2) a c
  inner : ∀ᵐ y ∂κ, Pair p (θ 0) (θ 1) a (b y)
  law : MiddleLaw p θ (a.sequence, c.sequence) (κ.map fun y => (b y).sequence)

variable {κ : Measure Y} {p : Seed} {θ : Fin 3 → ℝ} {a c : PlaneRay} {b : Y → PlaneRay}

theorem meas_miss (x y : ℝ) : MeasurableSet {c : Curve | ∀ u ∈ Icc x y, realPt (Real.exp u) ∉ c.trace} := by
  have hc : IsCompact ((fun u : ℝ => realPt (Real.exp u)) '' Icc x y) := isCompact_Icc.image
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp Real.continuous_exp))
  convert N6_3Fin.measurableSet_miss hc.isClosed using 1
  ext c
  constructor
  · intro h
    refine disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := hz'
    exact h u hu hz
  · intro h u hu hz
    exact disjoint_left.1 h hz ⟨u, hu, rfl⟩

/-- The weights for which the middle ray touches the first ray. -/
structure Touch (p : Seed) (θ : Fin 3 → ℝ) : Prop where
  flow : flowing p.q
  left : -2 < (θ 2 - θ 1) * p.σ / lam p.q - 2
  right : -2 < (θ 1 - θ 0) * p.σ / lam p.q - 2
  small : (θ 1 - θ 0) * p.σ / lam p.q - 2 < avoid p.q

/-- A map whose image law is not concentrated at one point is measurable. -/
theorem map_aemeas {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → Z}
    (h : ∀ z, μ.map F ≠ Measure.dirac z) : AEMeasurable F μ := by
  by_contra hn
  have h1 := Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero μ)
  exact h _ h1

/-- The law of the chordal path is not concentrated at one path. -/
theorem adj_diffuse {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (h : r < avoid k) (d : Curve) :
    adjLaw k l r ≠ Measure.dirac d := by
  intro he
  have h1 : ∀ x y : ℝ, x < y → ∃ u ∈ Icc x y, realPt (Real.exp u) ∈ d.trace := fun x y hxy => by
    by_contra hn
    push Not at hn
    refine hit_real hk hl hr h hxy ?_
    rw [he, ae_dirac_iff (meas_miss x y)]
    exact hn
  have h2 : realPt (Real.exp 0) ∈ d.trace := by
    have hc : IsClosed {u : ℝ | realPt (Real.exp u) ∈ d.trace} := (N9_8.isClosed_trace d).preimage
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp Real.continuous_exp))
    refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨u, hu, hu'⟩ := h1 0 (ε / 2) (by linarith)
    exact ⟨u, hu', by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]⟩
  have h3 := miss_real hk hl hr (Real.exp_pos 0).ne'
  have h4 : MeasurableSet {c : Curve | realPt (Real.exp 0) ∉ c.trace} := by
    convert meas_miss 0 0 using 2
    simp
  rw [he, ae_dirac_iff h4] at h3
  exact h3 h2

/-- **The contacts near a time off the third ray are read by a chordal path.** -/
theorem branch_law (M : Mid κ p θ a c b) (W : Touch p θ) {s : ℝ} (hs : a.tipLog s ∉ range c.tipLog) :
    ∃ T : ℝ → ℝ, Continuous T ∧ Function.Injective T ∧ (∃ r, T r = s) ∧ (∀ r, a.tipLog (T r) ∉ range c.tipLog) ∧
      ∃ C : Y → Curve,
        HasLawOn κ C (adjLaw p.q ((θ 2 - θ 1) * p.σ / lam p.q - 2) ((θ 1 - θ 0) * p.σ / lam p.q - 2)) ∧
        ∀ᵐ y ∂κ, ∀ r, realPt (Real.exp r) ∈ (C y).trace → a.tipLog (T r) ∈ range (b y).tipLog := by
  obtain ⟨l, h1, h2, v, hv, hside, T, hT, hTi, hTs, hTo, hTl⟩ := pocket_time M.outer hs
  obtain ⟨hpa, hlaw, -⟩ := M.law.1 l ⟨h1, h2⟩
  have hB := hlaw v hv hside
  have := M.prob
  have : IsProbabilityMeasure (κ.map fun y => (b y).sequence) := (Measure.isProbabilityMeasure_map_iff M.meas).2 inferInstance
  have hm : AEMeasurable (l.transit p (θ 1)) (κ.map fun y => (b y).sequence) := map_aemeas fun d hd => by
    have h5 := hB.2
    rw [hd] at h5
    refine adj_diffuse W.flow W.left W.right W.small (v.branch d) ?_
    rw [← h5, Measure.map_congr (ae_eq_dirac v.branch)]
    exact Measure.map_dirac' measurable_const d
  have hS := hm.comp_aemeasurable M.meas
  have h4 : (κ.map fun y => (b y).sequence).map (l.transit p (θ 1)) = κ.map (l.transit p (θ 1) ∘ fun y => (b y).sequence) :=
    AEMeasurable.map_map_of_aemeasurable hm M.meas
  have hB1 := hB.1
  rw [h4] at hB1
  have hC := hB1.comp_aemeasurable hS
  refine ⟨T, hT, hTi, hTs, hTo, fun y => v.branch (l.transit p (θ 1) (b y).sequence), ⟨hC, ?_⟩, ?_⟩
  · rw [← hB.2, h4]
    exact (AEMeasurable.map_map_of_aemeasurable hB1 hS).symm
  · filter_upwards [ae_of_ae_map M.meas (ae_of_ae_map hm hpa), M.inner] with y h3 h4 r hr
    obtain ⟨u, hu⟩ := touch_branch h4 h1.1 h3.1 hv hside (Real.exp_pos r) hr
    exact ⟨u, hu.trans (hTl r).2⟩

/-- **A stretch off the third ray is hit with positive probability.** -/
theorem mid_hit (M : Mid κ p θ a c b) (W : Touch p θ) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hf : ∀ s ∈ Icc t₁ t₂, a.tipLog s ∉ range c.tipLog) :
    ¬ ∀ᵐ y ∂κ, ∀ s ∈ Icc t₁ t₂, a.tipLog s ∉ range (b y).tipLog := by
  intro hn
  have hm : (t₁ + t₂) / 2 ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
  obtain ⟨T, hT, -, ⟨r, hr⟩, -, C, hC, hh⟩ := branch_law M W (hf _ (Ioo_subset_Icc_self hm))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hT.continuousAt.preimage_mem_nhds (hr ▸ Ioo_mem_nhds hm.1 hm.2 : Ioo t₁ t₂ ∈ 𝓝 (T r)))
  refine hit_real W.flow W.left W.right W.small (show r - δ / 2 < r + δ / 2 by linarith) ?_
  rw [← hC.2]
  refine (ae_map_iff hC.1 (meas_miss _ _)).2 ?_
  filter_upwards [hn, hh] with y h1 h2 u hu h3
  have h4 : u ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  exact h1 _ (Ioo_subset_Icc_self (hb h4)) (h2 u h3)

/-- **Contacts of the middle ray after a contact of the outer rays.** -/
theorem mid_near (M : Mid κ p θ a c b) (W : Touch p θ) {t s : ℝ} (hts : t < s) (ht : a.tipLog t ∈ range c.tipLog)
    (hs : a.tipLog s ∉ range c.tipLog) :
    ∀ᵐ y ∂κ, ∃ s₁ s₂, t < s₁ ∧ s₁ < s₂ ∧ s₂ < s ∧ a.tipLog s₁ ∈ range (b y).tipLog ∧ a.tipLog s₂ ∈ range (b y).tipLog := by
  obtain ⟨T, hT, hi, ⟨r, hr⟩, ho, C, hC, hh⟩ := branch_law M W hs
  have hpos : ∀ x, t < T x := fun x => by
    by_contra hx
    obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hT ⟨x, not_lt.1 hx⟩ ⟨r, hr ▸ hts.le⟩
    exact ho z (hz ▸ ht)
  have h1 := both_ends W.flow W.left W.right W.small
  rw [← hC.2] at h1
  filter_upwards [ae_of_ae_map hC.1 h1, hh] with y h2 h3
  rcases hT.strictMono_of_inj hi with hm | hm
  · obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    obtain ⟨x, hx, hx'⟩ := (h2 n).1
    obtain ⟨m, hm'⟩ := exists_nat_ge (-x)
    obtain ⟨z, hz, hz'⟩ := (h2 m).1
    exact ⟨T z, T x, hpos z, hm (by linarith), hr ▸ hm (by linarith), h3 _ hz', h3 _ hx'⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge r
    obtain ⟨x, hx, hx'⟩ := (h2 n).2
    obtain ⟨m, hm'⟩ := exists_nat_ge x
    obtain ⟨z, hz, hz'⟩ := (h2 m).2
    exact ⟨T z, T x, hpos z, hm (by linarith), hr ▸ hm (by linarith), h3 _ hz', h3 _ hx'⟩

end IGBlueprint.Lib.N48_1Fin
