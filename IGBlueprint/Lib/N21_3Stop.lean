import IGBlueprint.Lib.N21_3Chart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open TopologicalSpace (NonemptyCompacts)
open scoped Classical

/-! # Node 21.3, items 1(a') and 1(c): the joint chart and the far-exit stop

* `exists_measurable_recipChart_joint` (1a'): one function `G` on `PlanePair p × ℂ`, measurable
  for `recFilt ⊗ Borel`, with `G (x, w) = recipChart (x.1.inv s) w` for all `w ∈ 𝔻` outside one
  `J`-null set. It is a Borel version of `(K, w) ↦ recipChart (exteriorInverse K s) w`, which is
  sequentially continuous on hulls with a normalized exterior map (kernel continuity).
* `known_of_readSigma`: the reading σ-algebra consists of sets known from the observation.
* `exists_measurable_recipChartG`: the chart value is a measurable function of any observation
  that reads the ray up to the cut (generic in the observation; used for the plane ray law and
  `PlaneRay.past`).
* `far_iff`: for an admissible ray the far condition `Far e s t δ` is a countable condition on
  the chart values at rational points and on the trace at rational times.
* `farStop s T δ`: the exit time from the far condition, capped at `T`. `farStop_le_iff`: for
  `t < T` it is at most `t` exactly when `Far e s t δ` fails; `recordStop_farStop` (1c): it is a
  `RecordStop` of the plane ray law with respect to `PlaneRay.past`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-! ### Known sets -/

theorem known_congr {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {A E : Set Ω} (hE : Known P m E) (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ E) : Known P m A := by
  obtain ⟨B, hB, hEB⟩ := hE
  exact ⟨B, hB, (h.and hEB).mono fun ω hω => hω.1.trans hω.2⟩

section KnownSec

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]

theorem known_of_readSigma (P : Measure Ω) (F : Ω → H) {A : Set Ω}
    (hA : MeasurableSet[readSigma P F] A) : Known P (observed F) A := by
  refine MeasurableSpace.generateFrom_induction _ (fun A _ => Known P (observed F) A)
    (fun t ht _ => ht.2) ⟨∅, @MeasurableSet.empty _ (observed F), .of_forall fun _ => Iff.rfl⟩
    ?_ ?_ A hA
  · intro t _ ih
    obtain ⟨B, hB, h⟩ := ih
    exact ⟨Bᶜ, hB.compl, h.mono fun ω hω => not_congr hω⟩
  · intro f _ ih
    choose B hB h using ih
    exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, (ae_all_iff.2 h).mono fun ω hω => by
      simp only [mem_iUnion]; exact exists_congr hω⟩

theorem nullMeasurableSet_of_known {P : Measure Ω} {F : Ω → H} (hF : Measurable F) {A : Set Ω}
    (h : Known P (observed F) A) : NullMeasurableSet A P := by
  obtain ⟨B, hB, hAB⟩ := h
  have hBm : MeasurableSet B := hF.comap_le _ hB
  exact hBm.nullMeasurableSet.congr (hAB.mono fun ω hω => propext hω.symm)

end KnownSec

/-! ### The joint chart (1a') -/

section Joint

attribute [local instance] ncSigma ncBorel

variable {p : Seed}

/-- The chart value as a function of the hull and the point. -/
def chartFn2 (s : ℝ) (q : NonemptyCompacts ℂ × ℂ) : ℂ :=
  recipChart (exteriorInverse (q.1 : Set ℂ) s) q.2

theorem tendsto_chartFn2 (s : ℝ) {q : NonemptyCompacts ℂ × ℂ}
    (hq : q ∈ chartSet s ×ˢ ball (0 : ℂ) 1) (L : ℕ → NonemptyCompacts ℂ × ℂ)
    (hL : ∀ n, L n ∈ chartSet s ×ˢ ball (0 : ℂ) 1) (hLt : Tendsto L atTop (𝓝 q)) :
    Tendsto (fun n => chartFn2 s (L n)) atTop (𝓝 (chartFn2 s q)) := by
  have h1 : Tendsto (fun n => (L n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hLt
  have h2 : Tendsto (fun n => (L n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hLt
  have hloc := tendstoLocallyUniformlyOn_recipChart (fun n => (hL n).1.2) hq.1.2
    (fun n => (hL n).1.1) hq.1.1 q.1.isCompact (hConv_of_tendsto h1)
  exact hloc.tendsto_comp ((differentiableOn_recipChart hq.1.2 hq.1.1).continuousOn _ hq.2) hq.2
    (tendsto_nhdsWithin_iff.2 ⟨h2, .of_forall fun n => (hL n).2⟩)

/-- **Item 1(a'): the chart is jointly measurable, with one null set.** -/
theorem exists_measurable_recipChart_joint (J : Measure (PlanePair p))
    (hJ : ∀ᵐ x ∂J, x.1.admissible) (ρ s : ℝ) :
    ∃ G : PlanePair p × ℂ → ℂ,
      @Measurable _ _ (@Prod.instMeasurableSpace _ _
        (readSigma J fun x : PlanePair p => x.1.record ρ s) _) _ G ∧
      ∀ᵐ x ∂J, ∀ w ∈ ball (0 : ℂ) 1, G (x, w) = recipChart (x.1.inv s) w := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurable_eqOn (S := chartSet s ×ˢ ball (0 : ℂ) 1)
    (φ := chartFn2 s) fun q hq L hL hLt => tendsto_chartFn2 s hq L hL hLt
  set m := readSigma J fun x : PlanePair p => x.1.record ρ s with hm
  have hH : Measurable[m] (hullMap s) := measurable_hullMap J hJ ρ s
  refine ⟨fun y => ψ (hullMap s y.1, y.2), ?_, ?_⟩
  · letI : MeasurableSpace (PlanePair p) := m
    exact hψ.comp ((hH.comp measurable_fst).prodMk measurable_snd)
  · filter_upwards [hJ] with x hx w hw
    have he := hullMap_eq hx s
    have hmem : (hullMap s x, w) ∈ chartSet s ×ˢ ball (0 : ℂ) 1 :=
      ⟨⟨by rw [he]; exact mem_insert _ _, by rw [he]; exact reciprocalDisk_inv hx s⟩, hw⟩
    show ψ (hullMap s x, w) = _
    rw [hψe _ hmem, chartFn2]
    simp only [he]
    rfl

end Joint

/-! ### The chart read by a general observation -/

section Gen

attribute [local instance] ncSigma ncBorel

/-- The countable form of `GoodRay`, with the continuity flag of the ray σ-algebra. -/
def GoodCond (e : PlaneRay) : Prop :=
  (Continuous e.U ∧ Continuous e.η) ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ q : {q : ℚ // (q : ℝ) ≤ -(N : ℝ)},
      ‖e.η (q.1 : ℝ)‖ ≤ 1 / ((k : ℝ) + 1)

theorem goodRay_of_goodCond {e : PlaneRay} (hx : GoodCond e) : GoodRay e := by
  refine ⟨hx.1.2, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx.2 k
  have hcl : IsClosed {u : ℝ | ‖e.η u‖ ≤ 1 / ((k : ℝ) + 1)} :=
    isClosed_le (continuous_norm.comp hx.1.2) continuous_const
  have hsub : Iio (-(N : ℝ)) ⊆ {u : ℝ | ‖e.η u‖ ≤ 1 / ((k : ℝ) + 1)} := by
    refine (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans
      (closure_minimal ?_ hcl)
    rintro _ ⟨hu, ⟨q, rfl⟩⟩
    exact hN ⟨q, (mem_Iio.1 hu).le⟩
  rw [eventually_atBot]
  refine ⟨-(N : ℝ) - 1, fun u hu => ?_⟩
  rw [dist_zero_right]
  exact (hsub (show u < -(N : ℝ) by linarith)).trans_lt hk

theorem goodCond_of_admissible {e : PlaneRay} (hx : e.admissible) : GoodCond e := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u =>
    ((hx.2 (u + 1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hη : Continuous e.η := continuous_iff_continuousAt.2 fun u =>
    ((hx.2 (u + 1)).1.2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  refine ⟨⟨hU, hη⟩, fun k => ?_⟩
  have ht := (hx.2 0).1.1
  obtain ⟨a, ha⟩ := eventually_atBot.1
    (ht.eventually (closedBall_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  refine ⟨N, fun q => ?_⟩
  have := ha q.1 (by linarith [q.2])
  simpa [mem_closedBall, dist_zero_right] using this

theorem isCompact_trace_of_admissible {e : PlaneRay} (he : e.admissible) (t : ℝ) :
    IsCompact (e.trace t) := by
  have h := isCompact_closure_trace (goodRay_of_goodCond (goodCond_of_admissible he)) t
  rwa [(isClosed_trace_of_admissible he t).closure_eq] at h

variable {Ω H : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]

theorem measurable_ηG {R : Ω → PlaneRay} (hR : Measurable R) (u : ℝ) :
    Measurable fun x => (R x).η u :=
  (measurable_pi_apply u).comp
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_rayObs))).comp hR)

theorem measurableSet_goodCond {R : Ω → PlaneRay} (hR : Measurable R) :
    MeasurableSet {x | GoodCond (R x)} := by
  have e : {x | GoodCond (R x)} = {x | Continuous (R x).U ∧ Continuous (R x).η} ∩
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : {q : ℚ // (q : ℝ) ≤ -(N : ℝ)},
        {x | ‖(R x).η (q.1 : ℝ)‖ ≤ 1 / ((k : ℝ) + 1)} := by
    ext x; simp [GoodCond]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · have hflag : Measurable fun x => decide (Continuous (R x).U ∧ Continuous (R x).η) :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_rayObs)))).comp hR
    have : {x | Continuous (R x).U ∧ Continuous (R x).η} =
        (fun x => decide (Continuous (R x).U ∧ Continuous (R x).η)) ⁻¹' {true} := by
      ext x; simp
    rw [this]; exact hflag (measurableSet_singleton true)
  · exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => MeasurableSet.iInter
      fun q => measurableSet_le (measurable_norm.comp (measurable_ηG hR _)) measurable_const

/-- The hull of the ray at the cut. -/
def hullMapG (R : Ω → PlaneRay) (s : ℝ) (x : Ω) : NonemptyCompacts ℂ :=
  if GoodCond (R x) then hullNC (R x) s else finNC (m := 0) Fin.elim0

theorem measurable_hullMapG (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H) (hR : Measurable R)
    (hadm : ∀ᵐ x ∂P, (R x).admissible) (s : ℝ)
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) :
    Measurable[readSigma P F] (hullMapG R s) := by
  have hG : MeasurableSet[readSigma P F] {x | GoodCond (R x)} :=
    measurableSet_readSigma_of_ae P F (measurableSet_goodCond hR)
      (hadm.mono fun x hx => goodCond_of_admissible hx)
  set f : ℕ → Ω → NonemptyCompacts ℂ := fun n x =>
    if GoodCond (R x) then gridNC (R x) s n else finNC (m := 0) Fin.elim0 with hf
  have hfm : ∀ n, Measurable[readSigma P F] (f n) := by
    intro n
    refine Measurable.ite hG ?_ measurable_const
    have hpi : Measurable[readSigma P F] fun x => fun i : Fin (n + 1) => (R x).η (tq s i) :=
      (@measurable_pi_iff Ω (Fin (n + 1)) (fun _ => ℂ) (readSigma P F) _ _).2
        fun i => hη _ (tq_le s i)
    exact @Measurable.comp _ _ _ (readSigma P F) _ _ _ _ (continuous_finNC _).measurable hpi
  refine @measurable_of_tendsto_metrizable Ω (NonemptyCompacts ℂ) (readSigma P F) _ _ _ _ f
    (hullMapG R s) hfm ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  by_cases hx : GoodCond (R x)
  · simp only [hf, hullMapG, if_pos hx]
    exact tendsto_gridNC (goodRay_of_goodCond hx) s
  · simp only [hf, hullMapG, if_neg hx]
    exact tendsto_const_nhds

theorem hullMapG_eq {R : Ω → PlaneRay} {x : Ω} (hx : (R x).admissible) (s : ℝ) :
    (hullMapG R s x : Set ℂ) = (R x).trace s := by
  have hg := goodCond_of_admissible hx
  rw [hullMapG, if_pos hg, coe_hullNC (goodRay_of_goodCond hg),
    (isClosed_trace_of_admissible hx s).closure_eq]

/-- **The chart value is read by any observation that reads the ray up to the cut.** -/
theorem exists_measurable_recipChartG (P : Measure Ω) {R : Ω → PlaneRay} (F : Ω → H)
    (hR : Measurable R) (hadm : ∀ᵐ x ∂P, (R x).admissible) (s : ℝ)
    (hη : ∀ u ≤ s, Measurable[readSigma P F] fun x => (R x).η u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ g : Ω → ℂ, Measurable[readSigma P F] g ∧ ∀ᵐ x ∂P, g x = recipChart ((R x).inv s) z := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurable_chartFn s hz
  refine ⟨ψ ∘ hullMapG R s, hψ.comp (measurable_hullMapG P F hR hadm s hη), ?_⟩
  filter_upwards [hadm] with x hx
  have he := hullMapG_eq hx s
  have hmem : hullMapG R s x ∈ chartSet s :=
    ⟨by rw [he]; exact mem_insert _ _, by rw [he]; exact reciprocalDisk_inv hx s⟩
  rw [Function.comp_apply, hψe _ hmem, chartFn, he]
  rfl

end Gen

/-! ### The far condition, countably -/

/-- Rational points of the plane. -/
def cq (q : ℚ × ℚ) : ℂ := ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I

theorem denseRange_cq : DenseRange cq := by
  have h1 : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : cq = Complex.equivRealProdCLM.symm ∘ fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)) := by
    funext q; apply Complex.ext <;> simp [cq]
  rw [h2]
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1
    Complex.equivRealProdCLM.symm.continuous

/-- **The far condition is countable.** -/
theorem far_iff {e : PlaneRay} (he : e.admissible) {s t δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Far e s t δ ↔ ∃ k : ℕ, ∀ q : {q : ℚ × ℚ // ‖cq q‖ < δ}, ∀ i : ℕ,
      1 / ((k : ℝ) + 1) ≤ ‖recipChart (e.inv s) (cq q.1) * e.η (tq t i) - 1‖ := by
  have hf := reciprocalDisk_inv he s
  have h0 : (0 : ℂ) ∈ e.trace s := zero_mem_trace e s
  set g := recipChart (e.inv s) with hgdef
  have hgc : ContinuousOn g (ball 0 1) := (differentiableOn_recipChart hf h0).continuousOn
  have hB : closedBall (0 : ℂ) δ ⊆ ball 0 1 := closedBall_subset_ball hδ1
  have hg0 : g 0 = 0 := recipChart_zero hf
  have hchart : ∀ w ∈ closedBall (0 : ℂ) δ, w ≠ 0 →
      g w = (chart (e.inv s) w)⁻¹ ∧ chart (e.inv s) w ≠ 0 := fun w hw hw0 =>
    ⟨recipChart_eq hf (mem_puncDisc (hB hw) hw0), chart_ne_zero hf h0 (mem_puncDisc (hB hw) hw0)⟩
  have hK := isCompact_trace_of_admissible he t
  have hη : Continuous e.η := (goodCond_of_admissible he).1.2
  constructor
  · intro hfar
    set Ψ : ℂ × ℂ → ℝ := fun y => ‖g y.1 * y.2 - 1‖ with hΨ
    have hΨc : ContinuousOn Ψ (closedBall 0 δ ×ˢ e.trace t) :=
      ((((hgc.mono hB).comp continuousOn_fst fun y hy => hy.1).mul continuousOn_snd).sub
        continuousOn_const).norm
    obtain ⟨y₀, hy₀, hmin⟩ := ((isCompact_closedBall 0 δ).prod hK).exists_isMinOn
      ⟨((0 : ℂ), (0 : ℂ)), mem_closedBall_self hδ.le, zero_mem_trace e t⟩ hΨc
    have hpos : 0 < Ψ y₀ := by
      rcases (norm_nonneg (g y₀.1 * y₀.2 - 1)).lt_or_eq with h | h
      · exact h
      exfalso
      have h1 : g y₀.1 * y₀.2 = 1 := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
      have hw0 : y₀.1 ≠ 0 := fun hw => by
        rw [hw, hg0, zero_mul] at h1; exact zero_ne_one h1
      obtain ⟨hgw, hc0⟩ := hchart y₀.1 hy₀.1 hw0
      have hy : y₀.2 = chart (e.inv s) y₀.1 := by
        rw [hgw] at h1
        calc y₀.2 = (chart (e.inv s) y₀.1) * ((chart (e.inv s) y₀.1)⁻¹ * y₀.2) := by
              rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
          _ = chart (e.inv s) y₀.1 := by rw [h1, mul_one]
      have hy2 : chart (e.inv s) y₀.1 ∈ e.trace t := by rw [← hy]; exact hy₀.2
      exact hfar y₀.1 hy₀.1 hw0 hy2
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine ⟨k, fun q i => ?_⟩
    have hmem : (cq q.1, e.η (tq t i)) ∈ closedBall (0 : ℂ) δ ×ˢ e.trace t :=
      ⟨mem_closedBall_zero_iff.2 q.2.le, mem_insert_of_mem _ ⟨_, tq_le t i, rfl⟩⟩
    have h2 : Ψ y₀ ≤ Ψ (cq q.1, e.η (tq t i)) := hmin hmem
    exact hk.le.trans h2
  · rintro ⟨k, hk⟩ w hw hw0 hmem
    obtain ⟨hgw, hc0⟩ := hchart w hw hw0
    set y := chart (e.inv s) w with hy
    have h1 : g w * y = 1 := by rw [hgw]; exact inv_mul_cancel₀ hc0
    obtain ⟨v, hv, hvy⟩ : ∃ v ≤ t, e.η v = y := by
      rcases hmem with h | ⟨v, hv, hvy⟩
      · exact absurd h hc0
      · exact ⟨v, hv, hvy⟩
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcont : ContinuousAt (fun z : ℂ × ℂ => g z.1 * z.2 - 1) (w, y) :=
      (((hgc.continuousAt (isOpen_ball.mem_nhds (hB hw))).comp continuousAt_fst).mul
        continuousAt_snd).sub continuousAt_const
    have hN : (fun z : ℂ × ℂ => g z.1 * z.2 - 1) ⁻¹' ball 0 (1 / ((k : ℝ) + 1)) ∈ 𝓝 (w, y) := by
      have := hcont.preimage_mem_nhds (ball_mem_nhds (g w * y - 1) hε)
      simp only [h1, sub_self] at this
      exact this
    obtain ⟨U, V, hUo, hwU, hVo, hyV, hUV⟩ := mem_nhds_prod_iff'.1 hN
    have hwcl : w ∈ closure (ball (0 : ℂ) δ) := by rw [closure_ball 0 hδ.ne']; exact hw
    obtain ⟨q, hqU, hqB⟩ := denseRange_cq.exists_mem_open (hUo.inter isOpen_ball)
      (mem_closure_iff.1 hwcl U hUo hwU)
    have hvcl := subset_closure_range_tq t (show v ∈ Iic t from hv)
    obtain ⟨_, hvV, i, rfl⟩ := mem_closure_iff.1 hvcl _ (hVo.preimage hη)
      (show v ∈ e.η ⁻¹' V by rw [mem_preimage, hvy]; exact hyV)
    have hin := hUV (show (cq q, e.η (tq t i)) ∈ U ×ˢ V from ⟨hqU, hvV⟩)
    rw [mem_preimage, mem_ball, dist_zero_right] at hin
    have hq : ‖cq q‖ < δ := mem_ball_zero_iff.1 hqB
    exact absurd (hk ⟨q, hq⟩ i) (not_le.2 hin)

/-! ### The far-exit stop (1c) -/

/-- The exit time from the far condition, capped at `T`. -/
def farStop (s T δ : ℝ) (e : PlaneRay) : ℝ := sSup (insert s {t | t ≤ T ∧ Far e s t δ})

theorem bddAbove_farSet (s T δ : ℝ) (e : PlaneRay) :
    BddAbove (insert s {t | t ≤ T ∧ Far e s t δ}) :=
  ⟨max s T, by
    rintro u (rfl | ⟨hu, -⟩)
    · exact le_max_left _ _
    · exact hu.trans (le_max_right _ _)⟩

theorem le_farStop (s T δ : ℝ) (e : PlaneRay) : s ≤ farStop s T δ e :=
  le_csSup (bddAbove_farSet s T δ e) (mem_insert _ _)

theorem farStop_le {s T : ℝ} (δ : ℝ) (e : PlaneRay) (hsT : s ≤ T) : farStop s T δ e ≤ T :=
  csSup_le (insert_nonempty _ _) (by
    rintro u (rfl | ⟨hu, -⟩)
    · exact hsT
    · exact hu)

/-- **Before the cap, the stop has passed exactly when the far condition fails.** -/
theorem farStop_le_iff {e : PlaneRay} (he : e.admissible) {s T δ t : ℝ} (hδ1 : δ < 1)
    (ht : t < T) : farStop s T δ e ≤ t ↔ ¬ Far e s t δ := by
  have hf := reciprocalDisk_inv he s
  have hB : closedBall (0 : ℂ) δ ⊆ ball 0 1 := closedBall_subset_ball hδ1
  set A := chart (e.inv s) '' (closedBall 0 δ \ {0}) with hA
  have hAc : IsClosed A := isClosed_chart_image hf hδ1
  have h0A : (0 : ℂ) ∉ A := by
    rintro ⟨w, ⟨hw, hw0⟩, h⟩
    exact chart_ne_zero hf (zero_mem_trace e s) (mem_puncDisc (hB hw) hw0) h
  have hfarA : ∀ u, Far e s u δ ↔ ∀ v ≤ u, e.η v ∉ A := by
    intro u
    constructor
    · rintro hfar v hv ⟨w, ⟨hw, hw0⟩, h⟩
      exact hfar w hw hw0 (by rw [h]; exact mem_insert_of_mem _ ⟨v, hv, rfl⟩)
    · intro hh w hw hw0 hmem
      rcases hmem with h | ⟨v, hv, hvw⟩
      · exact chart_ne_zero hf (zero_mem_trace e s) (mem_puncDisc (hB hw) hw0) h
      · exact hh v hv ⟨w, ⟨hw, hw0⟩, hvw.symm⟩
  have hη : Continuous e.η := (goodCond_of_admissible he).1.2
  set Hs := {v | e.η v ∈ A} with hHs
  have hHc : IsClosed Hs := hAc.preimage hη
  obtain ⟨V, hV⟩ := eventually_atBot.1
    ((he.2 0).1.1.eventually (hAc.isOpen_compl.mem_nhds h0A))
  have hHb : BddBelow Hs := ⟨V, fun v hv => by
    by_contra h
    push Not at h
    exact hV v h.le hv⟩
  have hfs := far_at_cut he s hδ1
  have hbdd := bddAbove_farSet s T δ e
  constructor
  · intro hle hfar
    have hno : ∀ v ∈ Hs, t < v := fun v hv => by
      by_contra h
      push Not at h
      exact (hfarA t).1 hfar v h hv
    rcases Hs.eq_empty_or_nonempty with hE | hne
    · have hT : Far e s T δ := (hfarA T).2 fun v _ hv => by
        have hv' : v ∈ Hs := hv
        rw [hE] at hv'; exact hv'
      have := le_csSup hbdd (mem_insert_of_mem _ ⟨le_rfl, hT⟩)
      exact absurd (this.trans hle) (not_le.2 ht)
    · have hmem := hHc.csInf_mem hne hHb
      have ht0 := hno _ hmem
      set u := min T ((t + sInf Hs) / 2)
      have hut : t < u := lt_min ht (by linarith)
      have hu0 : u < sInf Hs := (min_le_right _ _).trans_lt (by linarith)
      have hfu : Far e s u δ := (hfarA u).2 fun v hv hvA =>
        absurd ((csInf_le hHb hvA).trans hv) (not_le.2 hu0)
      have := le_csSup hbdd (mem_insert_of_mem _ ⟨min_le_left _ _, hfu⟩)
      exact absurd (this.trans hle) (not_le.2 hut)
  · intro hnf
    have hst : s ≤ t := by
      by_contra h
      push Not at h
      exact hnf (far_mono e hfs h.le)
    refine csSup_le (insert_nonempty _ _) ?_
    rintro u (rfl | ⟨-, hfu⟩)
    · exact hst
    · by_contra h
      push Not at h
      exact hnf (far_mono e hfu h.le)

theorem continuous_cisR : Continuous cis := by
  unfold cis; fun_prop

theorem measurable_past (t : ℝ) : Measurable fun e : PlaneRay => e.past t := by
  have hU : Measurable fun e : PlaneRay => e.U := measurable_fst.comp measurable_rayObs
  have hX : Measurable fun e : PlaneRay => e.X := measurable_fst.comp (measurable_snd.comp
    measurable_rayObs)
  have hη : Measurable fun e : PlaneRay => e.η :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_rayObs))
  refine measurable_pi_iff.2 fun u => ?_
  exact (continuous_cisR.measurable.comp ((measurable_pi_apply _).comp hU)).prodMk
    (((measurable_pi_apply _).comp hX).prodMk ((measurable_pi_apply _).comp hη))

theorem measurable_η_past (P : Measure PlaneRay) {u t : ℝ} (hu : u ≤ t) :
    Measurable[readSigma P fun e : PlaneRay => e.past t] fun e => e.η u := by
  refine measurable_readSigma P (g := fun r : ℝ → ℂ × ℝ × ℂ => (r u).2.2)
    (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply u)))
    (measurable_ηG measurable_id u) fun e => ?_
  simp [PlaneRay.past, min_eq_left hu]

/-- **Item 1(c): the far-exit stop is a record stop.** -/
theorem recordStop_farStop (P : Measure PlaneRay) (hP : ∀ᵐ e ∂P, e.admissible) {s T δ : ℝ}
    (hsT : s ≤ T) (hδ : 0 < δ) (hδ1 : δ < 1) :
    RecordStop P PlaneRay.past (farStop s T δ) := by
  have hknown : ∀ t, Known P (observed fun e : PlaneRay => e.past t)
      {e | farStop s T δ e ≤ t} := by
    intro t
    rcases lt_or_ge t s with hts | hst
    · refine ⟨∅, @MeasurableSet.empty _ (observed fun e : PlaneRay => e.past t),
        .of_forall fun e => ?_⟩
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact hts.trans_le (le_farStop s T δ e)
    rcases lt_or_ge t T with htT | hTt
    · have hq : ∀ q : {q : ℚ × ℚ // ‖cq q‖ < δ}, cq q.1 ∈ ball (0 : ℂ) 1 := fun q =>
        mem_ball_zero_iff.2 (q.2.trans hδ1)
      have hη : ∀ u ≤ s, Measurable[readSigma P fun e : PlaneRay => e.past t]
          fun e : PlaneRay => (id e : PlaneRay).η u := fun u hu =>
        measurable_η_past P (hu.trans hst)
      have hg := fun q : {q : ℚ × ℚ // ‖cq q‖ < δ} =>
        exists_measurable_recipChartG P (R := id) (fun e : PlaneRay => e.past t) measurable_id
          hP s hη (hq q)
      choose g hgm hge using hg
      set E := {e : PlaneRay | ¬ ∃ k : ℕ, ∀ q : {q : ℚ × ℚ // ‖cq q‖ < δ}, ∀ i : ℕ,
        1 / ((k : ℝ) + 1) ≤ ‖g q e * e.η (tq t i) - 1‖} with hE
      have hEm : MeasurableSet[readSigma P fun e : PlaneRay => e.past t] E := by
        have hφ : ∀ (q : {q : ℚ × ℚ // ‖cq q‖ < δ}) (i : ℕ),
            Measurable[readSigma P fun e : PlaneRay => e.past t]
              fun e : PlaneRay => ‖g q e * e.η (tq t i) - 1‖ := fun q i =>
          ((by fun_prop : Continuous fun z : ℂ × ℂ => ‖z.1 * z.2 - 1‖).measurable).comp
            ((hgm q).prodMk (measurable_η_past P (tq_le t i)))
        have hEq : E = (⋃ k : ℕ, ⋂ q : {q : ℚ × ℚ // ‖cq q‖ < δ}, ⋂ i : ℕ,
            (fun e : PlaneRay => ‖g q e * e.η (tq t i) - 1‖) ⁻¹' Ici (1 / ((k : ℝ) + 1)))ᶜ := by
          ext e; simp [hE]
        rw [hEq]
        exact (MeasurableSet.iUnion fun k => MeasurableSet.iInter fun q =>
          MeasurableSet.iInter fun i => hφ q i measurableSet_Ici).compl
      refine known_congr (known_of_readSigma P _ hEm) ?_
      filter_upwards [hP, ae_all_iff.2 hge] with e he hge'
      simp only [mem_setOf_eq, hE, id] at hge' ⊢
      rw [farStop_le_iff he hδ1 htT, far_iff he hδ hδ1]
      simp only [hge']
    · refine ⟨univ, @MeasurableSet.univ _ (observed fun e : PlaneRay => e.past t),
        .of_forall fun e => ?_⟩
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact (farStop_le δ e hsT).trans hTt
  refine ⟨?_, hknown⟩
  have hnull : ∀ t, NullMeasurableSet {e | farStop s T δ e ≤ t} P := fun t =>
    nullMeasurableSet_of_known (measurable_past t) (hknown t)
  have h := measurable_of_Iic (δ := NullMeasurableSpace PlaneRay P) (f := farStop s T δ) hnull
  have hnm : NullMeasurable (farStop s T δ) P := fun B hB => h hB
  exact hnm.aemeasurable

end IGBlueprint.Lib.N21_3
