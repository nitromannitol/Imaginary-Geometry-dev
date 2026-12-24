import IGBlueprint.Lib.PrintedP8aEndReduce
import IGBlueprint.Lib.PrintedP8aEndHalf
import InteractingSLE.Spec.Restart.FCK2BdryVisit
import InteractingSLE.Spec.Restart.FCK2TermSource
import InteractingSLE.Spec.Supplement.G12Low

/-!
# The end point of a line in a pair from a common start

`PairMissTerminal` (neither line of a flow line pair from a common start passes through the end point of the other) is
proved here from two statements which are not proved here.

* `PairCondLaw`: given the second line, the first one is a flow line in the component of the complement of the second
  one, read in a chart.
* `PairSide`: if the first line is at the end point of the second one, on the side where the boundary heights do not
  forbid this, then near that time it stays in the closure of one component of the complement of the second line.  No
  law enters this statement.

The argument: the end point is a function of the second line, so its point in the chart is independent of the flow line
in the chart, and a flow line avoids a fixed point of the line (`ae_ne_fixed`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Restart
open InteractingSLE.PiecewiseConstantBoundaryData (leftLim rightLim)
open QuantumZipper (chiC)
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P8a

/-! ## The two statements -/

/-- The component of `w` in the complement of a line up to its lifetime. -/
def offLine (γ : ℝ≥0 → ℂ) (U : ℝ≥0∞) (w : ℂ) : Set ℂ :=
  connectedComponentIn (QuantumZipper.H \ γ '' {t | (t : ℝ≥0∞) ≤ U}) w

/-- The lifetime of a line and the line stopped at its lifetime. -/
def stopped (γ : ℝ≥0 → ℂ) (U : ℝ≥0∞) : ℝ≥0∞ × (ℝ≥0 → ℂ) :=
  (U, fun t => γ (if (t : ℝ≥0∞) ≤ U then t else U.toNNReal))

/-- **The line in the component is a flow line.**  In a flow line pair from a common start, conditionally on the second
line, the first one, read in a chart `ψ` of a component of the complement of the second line which it enters, is a flow
line of a field with boundary data determined by the second line, independent of the second line given these data. -/
def PairCondLaw : Prop :=
  ∀ (κ θ₁ θ₂ : ℝ), 0 < κ → κ < 4 → θ₁ ≠ θ₂ → |θ₁ - θ₂| < Real.pi →
    ∀ (c : BoundaryWord), IsPiecewiseConstantBoundaryData c.fn c.jumps →
    ∀ {S : Type} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (H : S → LQGMetric.DistOn upperHalfPlaneOpens) (γ₁ γ₂ : S → ℝ≥0 → ℂ) (U₁ U₂ : S → ℝ≥0∞),
      IsConditionalFlowPair κ θ₁ θ₂ c Q H γ₁ γ₂ U₁ U₂ → IsRestartCoordinates H γ₁ γ₂ U₁ U₂ →
    ∀ w : ℂ, 0 < w.im →
      let Z : S → ℝ≥0∞ × (ℝ≥0 → ℂ) := fun x => stopped (γ₂ x) (U₂ x)
      let V := fun x => offLine (γ₂ x) (U₂ x) w
      ∃ (R : Type) (_ : MeasurableSpace R) (H' : R → LQGMetric.DistOn upperHalfPlaneOpens) (γ : R → ℝ≥0 → ℂ)
        (U : R → ℝ≥0∞) (β₀ : ℝ≥0∞ × (ℝ≥0 → ℂ) → BoundaryWord) (hβ₀ : Measurable β₀) (X : S → R)
        (ψ : S → ℂ → ℂ) (M : Set S) (K : Kernel BoundaryWord R),
        let β : S → BoundaryWord := fun x => β₀ (Z x)
        Measurable Z ∧
        MeasurableSet[MeasurableSpace.comap Z inferInstance] M ∧
        (∀ z : ℂ, Measurable[MeasurableSpace.comap Z inferInstance] (fun x => ψ x z)) ∧
        (∀ x, ContinuousOn (ψ x) {z : ℂ | 0 ≤ z.im} ∧ InjOn (ψ x) {z : ℂ | 0 ≤ z.im}) ∧
        Measurable U ∧ (∀ t : ℝ≥0, Measurable fun r => γ r t) ∧
        (∀ r, ContinuousOn (γ r) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r} ∧ γ r 0 = 0 ∧
          ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U r → 0 ≤ (γ r u).im) ∧
        Measurable X ∧ IsMarkovKernel K ∧
        (Q.restrict M).map (fun x => (Z x, X x)) = (Q.restrict M).map Z ⊗ₘ K.comap β₀ hβ₀ ∧
        (∀ᵐ c' ∂(Q.restrict M).map β, IsPiecewiseConstantBoundaryData c'.fn c'.jumps ∧
          IsGFFWithBoundaryData (K c') H' c'.fn c'.jumps ∧ IsFlowLine κ c'.fn c'.jumps 0 θ₁ (K c') H' γ U) ∧
        ∀ᵐ x ∂Q, (∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ U₁ x ∧ γ₁ x s ∈ V x) → x ∈ M ∧
          BijOn (ψ x) QuantumZipper.H (V x) ∧ DifferentiableOn ℂ (ψ x) QuantumZipper.H ∧
          ∃ clock : ℝ≥0 → ℝ≥0, ContinuousOn clock {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U (X x)} ∧
            StrictMonoOn clock {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U (X x)} ∧
            closure (clock '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U (X x)}) =
              {s : ℝ≥0 | (s : ℝ≥0∞) ≤ U₁ x ∧ γ₁ x s ∈ closure (V x)} ∧
            ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U (X x) → ψ x (γ (X x) u) = γ₁ x (clock u)

/-- **The line near the end point of the other one.**  Suppose the first line is at the end point `y` of the second
one, where `y` lies on the side of the start on which the two angles do not forbid it.  Then around that time the first
line stays in the closure of one component of the complement of the second line, and it has been in that component. -/
def PairSide : Prop :=
  ∀ (κ θ₁ θ₂ : ℝ), 0 < κ → κ < 4 → θ₁ ≠ θ₂ → |θ₁ - θ₂| < Real.pi →
    ∀ (c : BoundaryWord), IsPiecewiseConstantBoundaryData c.fn c.jumps →
    ∀ {S : Type} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (H : S → LQGMetric.DistOn upperHalfPlaneOpens) (γ₁ γ₂ : S → ℝ≥0 → ℂ) (U₁ U₂ : S → ℝ≥0∞),
      IsConditionalFlowPair κ θ₁ θ₂ c Q H γ₁ γ₂ U₁ U₂ → IsRestartCoordinates H γ₁ γ₂ U₁ U₂ →
      ∀ᵐ x ∂Q, ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = U₂ x →
        (θ₂ < θ₁ ∧ 0 < (γ₂ x T).re) ∨ (θ₁ < θ₂ ∧ (γ₂ x T).re < 0) →
        ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < U₁ x → γ₁ x u = γ₂ x T →
          ∃ N : ℕ, ∃ δ : ℝ≥0, 0 < δ ∧ δ < u ∧
            (∀ s ∈ Ioo (u - δ) (u + δ),
              γ₁ x s ∈ closure (offLine (γ₂ x) (U₂ x) (((N : ℂ) + 1) * Complex.I))) ∧
            ∃ s ∈ Ioo (u - δ) u, γ₁ x s ∈ offLine (γ₂ x) (U₂ x) (((N : ℂ) + 1) * Complex.I)

/-! ## A flow line avoids a fixed point of the line -/

/-- A flow line with piecewise constant data does not pass through a given real point other than its start before its
lifetime. -/
theorem ae_ne_fixed (κ x θ y : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) {b : ℝ → ℝ} {jumps : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b jumps) (hyx : y ≠ x) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h b jumps) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hη : IsFlowLine κ b jumps x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η ω t ≠ (y : ℂ) := by
  have hlive := InteractingSLE.Restart.FCPlumb.ae_live_real_incident_bounds hκ hκ4 hb hh hη
  have hg := InteractingSLE.Supp7.g12FlowStatement κ hκ hκ4 b jumps hb x θ y P h hh η ζ hη
  have hd : κ / 2 - 4 < -2 := by linarith
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · by_cases hS : κ / 2 - 4 < InteractingSLE.Sec4.cumWeightLeft κ (leftLim b y + θ * chiC κ)
    · filter_upwards [hg.2 hlt hS] with ω hω t ht using hω t ht.le
    · filter_upwards [hlive] with ω hω t ht he
      exact hS (hd.trans ((InteractingSLE.Restart.FCPlumb.cumWeightLeft_gt_iff hκ).2 ((hω t ht y he).1 hlt.le)))
  · by_cases hS : κ / 2 - 4 < InteractingSLE.Sec4.cumWeightRight κ (rightLim b y + θ * chiC κ)
    · filter_upwards [hg.1 hgt hS] with ω hω t ht using hω t ht.le
    · filter_upwards [hlive] with ω hω t ht he
      exact hS (hd.trans ((InteractingSLE.Restart.FCPlumb.cumWeightRight_gt_iff hκ).2 ((hω t ht y he).2 hgt.le)))

/-! ## Grid points of the closed half-plane -/

/-- A grid point of mesh `1/(n+1)`. -/
def grid (n : ℕ) (a b : ℤ) : ℂ := ⟨(a : ℝ) / (n + 1), ((b : ℝ) + 1) / (n + 1)⟩

/-- The grid point of mesh `1/(n+1)` next to `z`, from above. -/
def near (n : ℕ) (z : ℂ) : ℂ := grid n ⌊((n : ℝ) + 1) * z.re⌋ ⌊((n : ℝ) + 1) * z.im⌋

theorem near_im_nonneg (n : ℕ) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (near n z).im := by
  have h0 : (0 : ℤ) ≤ ⌊((n : ℝ) + 1) * z.im⌋ := Int.floor_nonneg.2 (mul_nonneg (by positivity) hz)
  have h1 : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * z.im⌋ : ℝ) := by exact_mod_cast h0
  show (0 : ℝ) ≤ ((⌊((n : ℝ) + 1) * z.im⌋ : ℝ) + 1) / ((n : ℝ) + 1)
  exact div_nonneg (by linarith) (by positivity)

theorem tendsto_near (z : ℂ) : Tendsto (fun n => near n z) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n : ℕ, ‖near n z - z‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ∀ a r : ℝ, |a - ((n : ℝ) + 1) * r| ≤ 1 → |a / ((n : ℝ) + 1) - r| ≤ 1 / ((n : ℝ) + 1) := by
      intro a r h
      have e1 : a / ((n : ℝ) + 1) - r = (a - ((n : ℝ) + 1) * r) / ((n : ℝ) + 1) := by
        field_simp
      rw [e1, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right h hn.le
    have hre : |(near n z - z).re| ≤ 1 / ((n : ℝ) + 1) := by
      refine e _ _ (abs_le.2 ⟨?_, ?_⟩)
      · linarith [Int.lt_floor_add_one (((n : ℝ) + 1) * z.re)]
      · linarith [Int.floor_le (((n : ℝ) + 1) * z.re)]
    have him : |(near n z - z).im| ≤ 1 / ((n : ℝ) + 1) := by
      refine e _ _ (abs_le.2 ⟨?_, ?_⟩)
      · linarith [Int.lt_floor_add_one (((n : ℝ) + 1) * z.im)]
      · linarith [Int.floor_le (((n : ℝ) + 1) * z.im)]
    linarith [Complex.norm_le_abs_re_add_abs_im (near n z - z)]
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2

theorem tendsto_comp_near {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun n => f (near n z)) atTop (𝓝 (f z)) :=
  (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_near z, Eventually.of_forall fun n => near_im_nonneg n hz⟩)

theorem qt_mono {p q : ℚ} (h : p ≤ q) : qt p ≤ qt q := Real.toNNReal_le_toNNReal (Rat.cast_le.2 h)

theorem lt_of_qt_lt {p q : ℚ} (h : qt p < qt q) : p < q := lt_of_not_ge fun h' => not_lt.2 (qt_mono h') h

/-! ## The visit of the end point, read in the chart -/

section Bad

variable {R : Type} [MeasurableSpace R]

/-- The chart line reaches, between the times `qt q` and `qt q'`, a point of the closed half-plane which the chart
(given by its values `F n` on grids) sends to `Y`, while the chart does not send `0` to `Y`. -/
def Bad {E : Type} (F : ℕ → E × ℂ → ℂ) (Y : E → ℂ) (γ : R → ℝ≥0 → ℂ) (U : R → ℝ≥0∞) (q q' : ℚ) :
    Set (E × R) :=
  {p | (∃ m : ℕ, ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ 1 / ((m : ℝ) + 1) ≤ ‖F n (p.1, 0) - Y p.1‖) ∧
    (qt q' : ℝ≥0∞) < U p.2 ∧ ∀ k : ℕ, ∃ v : ℚ, q ≤ v ∧ v ≤ q' ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |(γ p.2 (qt v)).im| + ‖F n (p.1, γ p.2 (qt v)) - Y p.1‖ < 1 / ((k : ℝ) + 1)}

theorem measurableSet_bad {E : Type} [MeasurableSpace E] {F : ℕ → E × ℂ → ℂ} {Y : E → ℂ} {γ : R → ℝ≥0 → ℂ}
    {U : R → ℝ≥0∞} (hF : ∀ n, Measurable (F n)) (hY : Measurable Y) (hγ : ∀ t : ℝ≥0, Measurable fun r => γ r t)
    (hU : Measurable U) (q q' : ℚ) : MeasurableSet (Bad F Y γ U q q') := by
  have hd : ∀ (n : ℕ) (f : E × R → ℂ), Measurable f → Measurable fun p => ‖F n (p.1, f p) - Y p.1‖ :=
    fun n f hf => (((hF n).comp (measurable_fst.prodMk hf)).sub (hY.comp measurable_fst)).norm
  have hg : ∀ v : ℚ, Measurable fun p : E × R => γ p.2 (qt v) := fun v => (hγ _).comp measurable_snd
  unfold Bad
  simp only [setOf_and, setOf_exists, setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n₀ =>
    MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (hd n _ measurable_const)))
    (MeasurableSet.inter (measurableSet_lt measurable_const (hU.comp measurable_snd))
      (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun n₀ => MeasurableSet.iInter fun n => ?_))))
  by_cases h : n₀ ≤ n
  · simp only [h, iInter_true]
    exact measurableSet_lt ((Complex.measurable_im.comp (hg v)).norm.add (hd n _ (hg v))) measurable_const
  · simp [h]

variable {E : Type} {F : ℕ → E × ℂ → ℂ} {Y : E → ℂ} {γ : R → ℝ≥0 → ℂ} {U : R → ℝ≥0∞} {z : E} {r : R} {f : ℂ → ℂ}

/-- A point of the bad set gives a time at which the chart line is at a real point other than `0` which the chart sends
to `Y`. -/
theorem of_mem_bad (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hlim : ∀ w : ℂ, 0 ≤ w.im → Tendsto (fun n => F n (z, w)) atTop (𝓝 (f w)))
    (hγ : ContinuousOn (γ r) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r})
    (him : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U r → 0 ≤ (γ r u).im) {q q' : ℚ} (h : (z, r) ∈ Bad F Y γ U q q') :
    ∃ v : ℝ≥0, (v : ℝ≥0∞) < U r ∧ ∃ a : ℝ, γ r v = a ∧ f a = Y z ∧ a ≠ 0 := by
  obtain ⟨⟨m, hm⟩, hq', hk⟩ := h
  have h0 : f 0 ≠ Y z := fun h0 => by
    have ht := ((hlim 0 le_rfl).sub_const (Y z)).norm
    rw [h0, sub_self, norm_zero] at ht
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      (ht.eventually_lt_const (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity))
    obtain ⟨n, hn, hle⟩ := hm n₀
    exact absurd (hn₀ n hn) (not_lt.2 hle)
  set I : Set ℝ≥0 := Icc (qt q) (qt q') with hI
  have hIU : I ⊆ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r} := fun u hu => (ENNReal.coe_le_coe.2 hu.2).trans hq'.le
  set g : ℝ≥0 → ℝ := fun v => |(γ r v).im| + ‖f (γ r v) - Y z‖ with hg
  have hgc : ContinuousOn g I := by
    have h1 : ContinuousOn (γ r) I := hγ.mono hIU
    have h2 : ContinuousOn (fun v => f (γ r v)) I := hf.comp h1 fun u hu => him u (hIU hu)
    exact ((Complex.continuous_im.comp_continuousOn h1).abs).add (h2.sub continuousOn_const).norm
  have happ : ∀ k : ℕ, ∃ v ∈ I, g v ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨v, hqv, hvq, n₀, hn⟩ := hk k
    have hvI : qt v ∈ I := ⟨qt_mono hqv, qt_mono hvq⟩
    refine ⟨qt v, hvI, ?_⟩
    have ht := (tendsto_const_nhds (x := |(γ r (qt v)).im|)).add
      ((hlim _ (him _ (hIU hvI))).sub_const (Y z)).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨n₀, fun n h => (hn n h).le⟩)
  obtain ⟨v₀, hv₀, -⟩ := happ 0
  obtain ⟨v, hv, hmin⟩ := (show IsCompact I from isCompact_Icc).exists_isMinOn ⟨v₀, hv₀⟩ hgc
  have hg0 : g v ≤ 0 :=
    ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun k => by
      obtain ⟨w, hw, hle⟩ := happ k
      exact (hmin hw).trans hle
  have h1 : |(γ r v).im| = 0 := le_antisymm
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hg0) (abs_nonneg _)
  have h2 : ‖f (γ r v) - Y z‖ = 0 := le_antisymm
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hg0) (norm_nonneg _)
  have hre : γ r v = ((γ r v).re : ℂ) := Complex.ext rfl (by simpa using h1)
  have h3 : f (γ r v) = Y z := sub_eq_zero.1 (norm_eq_zero.1 h2)
  refine ⟨v, (ENNReal.coe_le_coe.2 hv.2).trans_lt hq', (γ r v).re, hre, by rw [← hre]; exact h3, fun ha => ?_⟩
  apply h0
  rw [← h3, hre, ha, Complex.ofReal_zero]

/-- A time at which the chart line is at a point which the chart sends to `Y` gives a point of a bad set. -/
theorem mem_bad (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hlim : ∀ w : ℂ, 0 ≤ w.im → Tendsto (fun n => F n (z, w)) atTop (𝓝 (f w)))
    (hγ : ContinuousOn (γ r) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r})
    (him : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U r → 0 ≤ (γ r u).im) {v : ℝ≥0} (hv0 : 0 < v) (hvU : (v : ℝ≥0∞) < U r)
    (hre : (γ r v).im = 0) (hfv : f (γ r v) = Y z) (h0 : f 0 ≠ Y z) :
    ∃ q q' : ℚ, (z, r) ∈ Bad F Y γ U q q' := by
  obtain ⟨c, hvc, hcU⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hvU
  obtain ⟨q', h3, h4⟩ := exists_qt_btwn (ENNReal.coe_lt_coe.1 hvc)
  obtain ⟨q, h5, h6⟩ := exists_qt_btwn hv0
  have hq' : (qt q' : ℝ≥0∞) < U r := (ENNReal.coe_lt_coe.2 h4).trans hcU
  refine ⟨q, q', ?_, hq', fun k => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 h0))
    have ht := ((hlim 0 le_rfl).sub_const (Y z)).norm
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_const_le hm)
    exact ⟨m, fun n₀ => ⟨max n₀ N, le_max_left _ _, hN _ (le_max_right _ _)⟩⟩
  · set g : ℝ≥0 → ℝ := fun v => |(γ r v).im| + ‖f (γ r v) - Y z‖ with hg
    have hgc : ContinuousOn g {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r} := by
      have h2 : ContinuousOn (fun v => f (γ r v)) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r} := hf.comp hγ fun u hu => him u hu
      exact ((Complex.continuous_im.comp_continuousOn hγ).abs).add (h2.sub continuousOn_const).norm
    have hnhds : {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U r} ∈ 𝓝 v :=
      mem_of_superset (Iio_mem_nhds (ENNReal.coe_lt_coe.1 hvc)) fun u hu =>
        (ENNReal.coe_le_coe.2 (le_of_lt hu)).trans hcU.le
    have hg0 : g v = 0 := by simp [hg, hre, hfv]
    have hev : g ⁻¹' Iio (1 / ((k : ℝ) + 1)) ∈ 𝓝 v :=
      (hgc.continuousAt hnhds).preimage_mem_nhds (Iio_mem_nhds (by rw [hg0]; positivity))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
    have hlt : v < min (qt q') (v + ε.toNNReal) :=
      lt_min h3 (lt_add_of_pos_right _ (Real.toNNReal_pos.2 hε))
    obtain ⟨p, hp1, hp2⟩ := exists_qt_btwn hlt
    have hpd : qt p ∈ Metric.ball v ε := by
      have h7 : (qt p : ℝ) < v + ε := by
        have h8 := NNReal.coe_lt_coe.2 (hp2.trans_le (min_le_right _ _))
        rwa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at h8
      have h9 : (v : ℝ) < qt p := NNReal.coe_lt_coe.2 hp1
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 h9)]
      linarith
    have hgp : g (qt p) < 1 / ((k : ℝ) + 1) := hball hpd
    have hpq' : qt p < qt q' := hp2.trans_le (min_le_left _ _)
    have hpU : (qt p : ℝ≥0∞) ≤ U r := (ENNReal.coe_le_coe.2 hpq'.le).trans hq'.le
    have ht := (tendsto_const_nhds (x := |(γ r (qt p)).im|)).add
      ((hlim _ (him _ hpU)).sub_const (Y z)).norm
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ht.eventually_lt_const hgp)
    exact ⟨p, (lt_of_qt_lt (h6.trans hp1)).le, (lt_of_qt_lt hpq').le, n₀, hn₀⟩

end Bad

/-! ## One component -/

/-- In a pair, the first line does not reach the end point of the second one through the closure of the component of
`w`. -/
theorem miss_through (hlaw : PairCondLaw) (κ θ₁ θ₂ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4) (hne : θ₁ ≠ θ₂)
    (hπ : |θ₁ - θ₂| < Real.pi) (c : BoundaryWord) (hc : IsPiecewiseConstantBoundaryData c.fn c.jumps)
    {S : Type} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (H : S → LQGMetric.DistOn upperHalfPlaneOpens) (γ₁ γ₂ : S → ℝ≥0 → ℂ) (U₁ U₂ : S → ℝ≥0∞)
    (hp : IsConditionalFlowPair κ θ₁ θ₂ c Q H γ₁ γ₂ U₁ U₂) (hco : IsRestartCoordinates H γ₁ γ₂ U₁ U₂)
    (w : ℂ) (hw : 0 < w.im) :
    ∀ᵐ x ∂Q, ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = U₂ x → (γ₂ x T).im = 0 →
      ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < U₁ x → γ₁ x u = γ₂ x T → ∀ δ : ℝ≥0, 0 < δ → δ < u →
        (∀ s ∈ Ioo (u - δ) (u + δ), γ₁ x s ∈ closure (offLine (γ₂ x) (U₂ x) w)) →
        (∃ s ∈ Ioo (u - δ) u, γ₁ x s ∈ offLine (γ₂ x) (U₂ x) w) → False := by
  obtain ⟨R, mR, H', γ, U, β₀, hβ₀, X, ψ, M, K, hZ, hM, hψm, hψ, hUm, hγm, hγ, hX, hK, hjoint, hflow, hmain⟩ :=
    hlaw κ θ₁ θ₂ hκ hκ4 hne hπ c hc Q H γ₁ γ₂ U₁ U₂ hp hco w hw
  haveI := hK
  have hgood := InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
    hκ hκ4 hp.2.1
  have hmk : ∀ᵐ x ∂Q.restrict M,
      IsPiecewiseConstantBoundaryData (β₀ (stopped (γ₂ x) (U₂ x))).fn (β₀ (stopped (γ₂ x) (U₂ x))).jumps ∧
        IsGFFWithBoundaryData (K (β₀ (stopped (γ₂ x) (U₂ x)))) H' (β₀ (stopped (γ₂ x) (U₂ x))).fn
          (β₀ (stopped (γ₂ x) (U₂ x))).jumps ∧
        IsFlowLine κ (β₀ (stopped (γ₂ x) (U₂ x))).fn (β₀ (stopped (γ₂ x) (U₂ x))).jumps 0 θ₁
          (K (β₀ (stopped (γ₂ x) (U₂ x)))) H' γ U := by
    have hβm : Measurable fun x => β₀ (stopped (γ₂ x) (U₂ x)) := hβ₀.comp hZ
    exact ae_of_ae_map hβm.aemeasurable hflow
  have hg : ∀ (n : ℕ) (a b : ℤ), ∃ g : ℝ≥0∞ × (ℝ≥0 → ℂ) → ℂ, Measurable g ∧
      (fun x => ψ x (grid n a b)) = g ∘ fun x => stopped (γ₂ x) (U₂ x) :=
    fun n a b => (hψm (grid n a b)).exists_eq_measurable_comp
  choose g hgm hge using hg
  set F : ℕ → (ℝ≥0∞ × (ℝ≥0 → ℂ)) × ℂ → ℂ := fun n p =>
    g n ⌊((n : ℝ) + 1) * p.2.re⌋ ⌊((n : ℝ) + 1) * p.2.im⌋ p.1 with hFdef
  have hF : ∀ n, Measurable (F n) := by
    intro n
    have h1 : Measurable fun q : (ℤ × ℤ) × (ℝ≥0∞ × (ℝ≥0 → ℂ)) => g n q.1.1 q.1.2 q.2 :=
      measurable_from_prod_countable_right fun ab => hgm n ab.1 ab.2
    have h2 : Measurable fun p : (ℝ≥0∞ × (ℝ≥0 → ℂ)) × ℂ =>
        ((⌊((n : ℝ) + 1) * p.2.re⌋, ⌊((n : ℝ) + 1) * p.2.im⌋), p.1) :=
      (((Complex.measurable_re.comp measurable_snd).const_mul _).floor.prodMk
        ((Complex.measurable_im.comp measurable_snd).const_mul _).floor).prodMk measurable_fst
    exact h1.comp h2
  set Y : ℝ≥0∞ × (ℝ≥0 → ℂ) → ℂ := fun z => z.2 (⌈z.1.toNNReal⌉₊ : ℝ≥0) with hYdef
  have hY : Measurable Y := by
    have h1 : Measurable fun q : ℕ × (ℝ≥0∞ × (ℝ≥0 → ℂ)) => q.2.2 (q.1 : ℝ≥0) :=
      measurable_from_prod_countable_right fun k => (measurable_pi_apply (k : ℝ≥0)).comp measurable_snd
    have h2 : Measurable fun z : ℝ≥0∞ × (ℝ≥0 → ℂ) => (⌈z.1.toNNReal⌉₊, z) :=
      (Nat.measurable_ceil.comp (ENNReal.measurable_toNNReal.comp measurable_fst)).prodMk measurable_id
    exact h1.comp h2
  have hlim : ∀ (x : S) (z : ℂ), 0 ≤ z.im →
      Tendsto (fun n => F n (stopped (γ₂ x) (U₂ x), z)) atTop (𝓝 (ψ x z)) := fun x z hz =>
    (tendsto_comp_near (hψ x).1 hz).congr fun n => congrFun (hge n _ _) x
  have hnull : ∀ q q' : ℚ, ∀ᵐ x ∂Q.restrict M, (stopped (γ₂ x) (U₂ x), X x) ∉ Bad F Y γ U q q' := by
    intro q q'
    have hBm := measurableSet_bad hF hY hγm hUm q q'
    have hsec : ∀ᵐ x ∂Q.restrict M,
        (K.comap β₀ hβ₀) (stopped (γ₂ x) (U₂ x))
          (Prod.mk (stopped (γ₂ x) (U₂ x)) ⁻¹' Bad F Y γ U q q') = 0 := by
      filter_upwards [hmk] with x hx
      obtain ⟨hdata, hgff, hfl⟩ := hx
      rw [Kernel.comap_apply]
      have hsub : ∀ r ∈ Prod.mk (stopped (γ₂ x) (U₂ x)) ⁻¹' Bad F Y γ U q q',
          ∃ v : ℝ≥0, (v : ℝ≥0∞) < U r ∧ ∃ a : ℝ, γ r v = a ∧ ψ x a = Y (stopped (γ₂ x) (U₂ x)) ∧ a ≠ 0 :=
        fun r hr => of_mem_bad (hψ x).1 (hlim x) (hγ r).1 (hγ r).2.2 hr
      by_cases ha : ∃ a : ℝ, ψ x a = Y (stopped (γ₂ x) (U₂ x)) ∧ a ≠ 0
      · obtain ⟨a, haY, ha0⟩ := ha
        have hfix := ae_ne_fixed κ 0 θ₁ a hκ hκ4 hdata ha0 (K (β₀ (stopped (γ₂ x) (U₂ x)))) hgff hfl
        refine measure_mono_null ?_ (ae_iff.1 hfix)
        intro r hr hall
        obtain ⟨v, hv, a', e, ha', -⟩ := hsub r hr
        have haa : (a' : ℂ) = (a : ℂ) :=
          (hψ x).2 (show (0 : ℝ) ≤ (a' : ℂ).im by simp) (show (0 : ℝ) ≤ (a : ℂ).im by simp) (ha'.trans haY.symm)
        exact hall v hv (e.trans haa)
      · have he : Prod.mk (stopped (γ₂ x) (U₂ x)) ⁻¹' Bad F Y γ U q q' = ∅ :=
          eq_empty_of_forall_notMem fun r hr => by
            obtain ⟨-, -, a, -, haY, ha0⟩ := hsub r hr
            exact ha ⟨a, haY, ha0⟩
        rw [he, measure_empty]
    have hz : (Q.restrict M).map (fun x => (stopped (γ₂ x) (U₂ x), X x)) (Bad F Y γ U q q') = 0 := by
      rw [hjoint, Measure.compProd_apply hBm, lintegral_map (Kernel.measurable_kernel_prodMk_left hBm) hZ]
      exact (lintegral_congr_ae hsec).trans lintegral_zero
    exact ae_of_ae_map (hZ.prodMk hX).aemeasurable (measure_eq_zero_iff_ae_notMem.1 hz)
  have hMm : MeasurableSet M := hZ.comap_le _ hM
  have hbad : ∀ᵐ x ∂Q, x ∈ M → ∀ q q' : ℚ, (stopped (γ₂ x) (U₂ x), X x) ∉ Bad F Y γ U q q' :=
    (ae_restrict_iff' hMm).1 (ae_all_iff.2 fun q => ae_all_iff.2 fun q' => hnull q q')
  filter_upwards [hgood, hbad, hmain] with x hg₁ hb hm T hT0 hT him u hu0 hu he δ hδ0 hδu hcl hs0
  obtain ⟨s₀, hs₀, hs₀V⟩ := hs0
  have hs₀U : (s₀ : ℝ≥0∞) ≤ U₁ x := (ENNReal.coe_le_coe.2 hs₀.2.le).trans hu.le
  obtain ⟨hxM, hbij, -, clock, hcc, hmono, hclos, hid⟩ := hm ⟨s₀, hs₀U, hs₀V⟩
  set D : Set ℝ≥0 := {v : ℝ≥0 | (v : ℝ≥0∞) ≤ U (X x)} with hD
  have h0D : (0 : ℝ≥0) ∈ D := show ((0 : ℝ≥0) : ℝ≥0∞) ≤ U (X x) by simp
  have huE : u ∈ closure (clock '' D) := by
    rw [hclos]
    exact ⟨hu.le, hcl u ⟨tsub_lt_self hu0 hδ0, lt_add_of_pos_right _ hδ0⟩⟩
  obtain ⟨c₁, huc, hcU⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hu
  set s₁ : ℝ≥0 := min c₁ (u + δ / 2) with hs₁
  have hus₁ : u < s₁ := lt_min (ENNReal.coe_lt_coe.1 huc) (lt_add_of_pos_right _ (half_pos hδ0))
  have hs₁E : s₁ ∈ closure (clock '' D) := by
    rw [hclos]
    refine ⟨(ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hcU.le, hcl s₁ ⟨(tsub_lt_self hu0 hδ0).trans hus₁, ?_⟩⟩
    exact (min_le_right _ _).trans_lt (add_lt_add_right (half_lt_self hδ0) u)
  obtain ⟨_, h1, v₁, hv₁, rfl⟩ := mem_closure_iff.1 hs₁E (Ioi u) isOpen_Ioi hus₁
  have hsub : Icc 0 v₁ ⊆ D := fun v hv => (ENNReal.coe_le_coe.2 hv.2).trans hv₁
  have huI : u ∈ clock '' Icc 0 v₁ := by
    have hcl' : IsClosed (clock '' Icc 0 v₁) := (isCompact_Icc.image_of_continuousOn (hcc.mono hsub)).isClosed
    rw [← hcl'.closure_eq]
    refine mem_closure_iff.2 fun W hW huW => ?_
    obtain ⟨_, ⟨hW1, hlt⟩, v, hv, rfl⟩ :=
      mem_closure_iff.1 huE (W ∩ Iio (clock v₁)) (hW.inter isOpen_Iio) ⟨huW, h1⟩
    refine ⟨clock v, hW1, v, ⟨zero_le, le_of_lt (lt_of_not_ge fun h => ?_)⟩, rfl⟩
    exact (not_lt.2 (hmono.monotoneOn hv₁ hv h)) hlt
  obtain ⟨v, hv, hcv⟩ := huI
  have hvv₁ : v < v₁ := lt_of_le_of_ne hv.2 fun e => by
    rw [e] at hcv
    exact (ne_of_gt h1) hcv
  have hvU : (v : ℝ≥0∞) < U (X x) := (ENNReal.coe_lt_coe.2 hvv₁).trans_le hv₁
  have hv0 : 0 < v := by
    refine lt_of_le_of_ne zero_le fun e => ?_
    have hs₀E : s₀ ∈ closure (clock '' D) := by
      rw [hclos]
      exact ⟨hs₀U, subset_closure hs₀V⟩
    have hsubI : clock '' D ⊆ Ici u := by
      rintro _ ⟨v', hv', rfl⟩
      rw [mem_Ici, ← hcv, ← e]
      exact hmono.monotoneOn h0D hv' zero_le
    exact not_lt.2 (closure_minimal hsubI isClosed_Ici hs₀E) hs₀.2
  have hψy : ψ x (γ (X x) v) = γ₂ x T := by rw [hid v hvU.le, hcv, he]
  have h0 : ψ x 0 ≠ γ₂ x T := fun h => by
    have e0 : ψ x (γ (X x) 0) = γ₁ x (clock 0) := hid 0 h0D
    rw [(hγ (X x)).2.1, h] at e0
    have h00 : clock 0 ∈ closure (clock '' D) := subset_closure ⟨0, h0D, rfl⟩
    rw [hclos] at h00
    have h01 : clock 0 = u := hg₁.1 h00.1 hu.le (e0.symm.trans he.symm)
    have h02 : clock 0 < clock v := hmono h0D hvU.le hv0
    rw [h01, hcv] at h02
    exact lt_irrefl _ h02
  have hYx : Y (stopped (γ₂ x) (U₂ x)) = γ₂ x T := by
    have hTn : (U₂ x).toNNReal = T := by rw [← hT, ENNReal.toNNReal_coe]
    simp only [hYdef, stopped, hTn]
    split_ifs with h
    · rw [← hT, ENNReal.coe_le_coe] at h
      rw [le_antisymm h (Nat.le_ceil T)]
    · rfl
  have hreal : (γ (X x) v).im = 0 := by
    have hnot : γ (X x) v ∉ QuantumZipper.H := fun hm' => by
      have h2 := (hbij.mapsTo hm')
      rw [hψy] at h2
      have h3 : γ₂ x T ∈ QuantumZipper.H := (connectedComponentIn_subset _ _ h2).1
      exact (ne_of_gt (show (0 : ℝ) < (γ₂ x T).im from h3)) him
    exact le_antisymm (not_lt.1 hnot) ((hγ (X x)).2.2 v hvU.le)
  obtain ⟨q, q', hmem⟩ := mem_bad (F := F) (Y := Y) (γ := γ) (U := U) (z := stopped (γ₂ x) (U₂ x)) (r := X x)
    (f := ψ x) (hψ x).1 (hlim x) (hγ (X x)).1 (hγ (X x)).2.2 hv0 hvU hreal (by rw [hψy, hYx]) (by rwa [hYx])
  exact hb hxM q q' hmem

/-! ## The pair -/

/-- In a flow line pair from a common start with two different angles, the first line does not pass through the end
point of the second one. -/
theorem miss_end_one (hlaw : PairCondLaw) (hside : PairSide) (κ θ₁ θ₂ : ℝ) (hκ : 0 < κ) (hκ4 : κ < 4)
    (hne : θ₁ ≠ θ₂) (hπ : |θ₁ - θ₂| < Real.pi) (c : BoundaryWord)
    (hc : IsPiecewiseConstantBoundaryData c.fn c.jumps) {S : Type} [MeasurableSpace S] (Q : Measure S)
    [IsProbabilityMeasure Q] (H : S → LQGMetric.DistOn upperHalfPlaneOpens) (γ₁ γ₂ : S → ℝ≥0 → ℂ)
    (U₁ U₂ : S → ℝ≥0∞) (hp : IsConditionalFlowPair κ θ₁ θ₂ c Q H γ₁ γ₂ U₁ U₂)
    (hco : IsRestartCoordinates H γ₁ γ₂ U₁ U₂) :
    ∀ᵐ x ∂Q, ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = U₂ x → ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < U₁ x →
      γ₁ x u ≠ γ₂ x T := by
  have hterm := InteractingSLE.Restart.FCPlumb.ae_original_terminal_bad_incident hκ hc hp.2.2
  have hlive := InteractingSLE.Restart.FCPlumb.ae_live_real_incident_bounds hκ hκ4 hc hp.1 hp.2.1
  have hgood := InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
    hκ hκ4 hp.2.2
  have hthr := ae_all_iff.2 fun N : ℕ => miss_through hlaw κ θ₁ θ₂ hκ hκ4 hne hπ c hc Q H γ₁ γ₂ U₁ U₂ hp hco
    (((N : ℂ) + 1) * Complex.I) (by simp; positivity)
  filter_upwards [hterm, hlive, hgood, hthr, hside κ θ₁ θ₂ hκ hκ4 hne hπ c hc Q H γ₁ γ₂ U₁ U₂ hp hco]
    with x ht hl hg ha hs T hT0 hT u hu0 hu he
  obtain ⟨him, hcase⟩ := ht T hT0 hT
  have hy : γ₂ x T = ((γ₂ x T).re : ℂ) := Complex.ext rfl (by simpa using him)
  have hg0 : γ₂ x 0 = 0 := by
    obtain ⟨W, -, -, htr⟩ := hg.2
    simpa using htr.1
  have hyne : (γ₂ x T).re ≠ 0 := fun h => by
    have h1 : γ₂ x T = γ₂ x 0 := by rw [hg0, hy, h, Complex.ofReal_zero]
    exact hT0.ne' (hg.1 hT.le (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ U₂ x by simp) h1)
  have hv := hl u hu _ (he.trans hy)
  have geom : (θ₂ < θ₁ ∧ 0 < (γ₂ x T).re) ∨ (θ₁ < θ₂ ∧ (γ₂ x T).re < 0) → False := fun h => by
    obtain ⟨N, δ, hδ0, hδu, hcl, hs0⟩ := hs T hT0 hT h u hu0 hu he
    exact ha N T hT0 hT him u hu0 hu he δ hδ0 hδu hcl hs0
  have hχ := chiC_pos hκ hκ4
  rcases lt_or_gt_of_ne hne with hab | hab
  · rcases lt_or_gt_of_ne hyne with hy0 | hy0
    · exact geom (Or.inr ⟨hab, hy0⟩)
    · rcases hcase with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (not_le.2 hy0)
      · have h1 := hv.2 hy0.le
        have h2 := mul_lt_mul_of_pos_right hab hχ
        linarith
  · rcases lt_or_gt_of_ne hyne with hy0 | hy0
    · rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
      · have h1 := hv.1 hy0.le
        have h2 := mul_lt_mul_of_pos_right hab hχ
        linarith
      · exact absurd h (not_le.2 hy0)
    · exact geom (Or.inl ⟨hab, hy0⟩)

/-- Neither line of a pair passes through the end point of the other one, given the conditional law of one line given
the other one and the local fact at the end point. -/
theorem pair_miss_terminal_of (hlaw : PairCondLaw) (hside : PairSide) : PairMissTerminal := by
  intro κ θ₁ θ₂ hκ hκ4 h21 h12 c hc S _ Q _ H γ₁ γ₂ U₁ U₂ hp hco
  have hπ : |θ₁ - θ₂| < Real.pi := by
    rw [abs_of_pos (sub_pos.2 h21)]
    linarith
  have hp' : IsConditionalFlowPair κ θ₂ θ₁ c Q H γ₂ γ₁ U₂ U₁ := ⟨hp.1, hp.2.2, hp.2.1⟩
  have hco' : IsRestartCoordinates H γ₂ γ₁ U₂ U₁ :=
    ⟨hco.1, hco.2.2.1, hco.2.1, hco.2.2.2.2.1, hco.2.2.2.1, hco.2.2.2.2.2.2, hco.2.2.2.2.2.1⟩
  have h1 := miss_end_one hlaw hside κ θ₁ θ₂ hκ hκ4 h21.ne' hπ c hc Q H γ₁ γ₂ U₁ U₂ hp hco
  have h2 := miss_end_one hlaw hside κ θ₂ θ₁ hκ hκ4 h21.ne (by rwa [abs_sub_comm]) c hc Q H γ₂ γ₁ U₂ U₁
    hp' hco'
  filter_upwards [h1, h2] with x a b
  exact ⟨a, b⟩

end IGBlueprint.PrintedIV.P8a
