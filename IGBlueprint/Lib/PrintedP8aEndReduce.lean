import IGBlueprint.Lib.PrintedP8aEnds
import InteractingSLE.Spec.AuditFix.BoundaryContactInputs
import InteractingSLE.Spec.Sec7.Lemma77RealTip

/-!
# The end point of a crossed line: reduction to a pair from a common start

At the first common point of two boundary flow lines the two continuations, read in one chart, are flow lines from `0`
with common random data (`InteractingSLE.AuditFix.ContactInputs.firstContactRestartLim`).  So it is enough that in such
a pair neither line passes through the end point of the other one (`PairMissTerminal`).

The passage back uses no continuity of the chart at the end point: the line which ends there is approached through
points of its chart line in the half-plane, and at those points the chart has an explicit value.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Restart
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P8a

/-- Neither line of a flow line pair from a common start passes through the end point of the other one before its own
lifetime. -/
def PairMissTerminal : Prop :=
  ∀ (κ θ₁ θ₂ : ℝ), 0 < κ → κ < 4 → θ₂ < θ₁ → θ₁ < θ₂ + Real.pi →
    ∀ (c : BoundaryWord), IsPiecewiseConstantBoundaryData c.fn c.jumps →
    ∀ {S : Type} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (H : S → LQGMetric.DistOn upperHalfPlaneOpens) (γ₁ γ₂ : S → ℝ≥0 → ℂ) (U₁ U₂ : S → ℝ≥0∞),
      IsConditionalFlowPair κ θ₁ θ₂ c Q H γ₁ γ₂ U₁ U₂ → IsRestartCoordinates H γ₁ γ₂ U₁ U₂ →
      ∀ᵐ x ∂Q,
        (∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = U₂ x → ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < U₁ x → γ₁ x u ≠ γ₂ x T) ∧
        ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = U₁ x → ∀ u : ℝ≥0, 0 < u → (u : ℝ≥0∞) < U₂ x → γ₂ x u ≠ γ₁ x T

/-! ## Clocks -/

section Clock

variable {c : ℝ≥0 → ℝ≥0} {U ζ : ℝ≥0∞} {s₀ : ℝ≥0}

/-- A time strictly between the start and the lifetime has a clock time strictly between `0` and `U`. -/
theorem clock_inner (hm : StrictMonoOn c {u | (u : ℝ≥0∞) ≤ U})
    (hi : c '' {u | (u : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ})
    {t : ℝ≥0} (h0 : s₀ < t) (h1 : (t : ℝ≥0∞) < ζ) :
    ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ≥0∞) < U ∧ c v = t := by
  have ht : t ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by
    rw [hi]
    exact ⟨h0.le, h1.le⟩
  obtain ⟨v, hv, hcv⟩ := ht
  have hs : s₀ ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by
    rw [hi]
    exact ⟨le_rfl, (ENNReal.coe_le_coe.2 h0.le).trans h1.le⟩
  obtain ⟨v₀, hv₀, hcv₀⟩ := hs
  refine ⟨v, pos_iff_ne_zero.2 fun h => ?_, lt_of_le_of_ne hv fun h => ?_, hcv⟩
  · have h00 : ((0 : ℝ≥0) : ℝ≥0∞) ≤ U := by simp
    have hle : c 0 ≤ c v₀ := hm.monotoneOn h00 hv₀ zero_le
    rw [← h, hcv, hcv₀] at hle
    exact absurd h0 (not_lt.2 hle)
  · obtain ⟨s, hts, hsζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
    have hts' : t < s := ENNReal.coe_lt_coe.1 hts
    have hs' : s ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by
      rw [hi]
      exact ⟨(h0.trans hts').le, hsζ.le⟩
    obtain ⟨v', hv', hcv'⟩ := hs'
    have hv'v : v' ≤ v := ENNReal.coe_le_coe.1 (h ▸ hv')
    have hle : c v' ≤ c v := hm.monotoneOn hv' hv hv'v
    rw [hcv', hcv] at hle
    exact absurd hts' (not_lt.2 hle)

/-- The lifetime has clock time `U`, which is finite and positive. -/
theorem clock_end (hm : StrictMonoOn c {u | (u : ℝ≥0∞) ≤ U})
    (hi : c '' {u | (u : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ})
    {T : ℝ≥0} (h0 : s₀ < T) (hT : (T : ℝ≥0∞) = ζ) :
    ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ≥0∞) = U ∧ c v = T := by
  have ht : T ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by
    rw [hi]
    exact ⟨h0.le, hT.le⟩
  obtain ⟨v, hv, hcv⟩ := ht
  have hs : s₀ ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by
    rw [hi]
    exact ⟨le_rfl, hT ▸ ENNReal.coe_le_coe.2 h0.le⟩
  obtain ⟨v₀, hv₀, hcv₀⟩ := hs
  refine ⟨v, pos_iff_ne_zero.2 fun h => ?_, le_antisymm hv (not_lt.1 fun hlt => ?_), hcv⟩
  · have h00 : ((0 : ℝ≥0) : ℝ≥0∞) ≤ U := by simp
    have hle : c 0 ≤ c v₀ := hm.monotoneOn h00 hv₀ zero_le
    rw [← h, hcv, hcv₀] at hle
    exact absurd h0 (not_lt.2 hle)
  · obtain ⟨w, hvw, hwU⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hvw' : v < w := ENNReal.coe_lt_coe.1 hvw
    have hlt' : c v < c w := hm hv hwU.le hvw'
    have hw : c w ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := mem_image_of_mem c hwU.le
    rw [hi] at hw
    have hwT : c w ≤ T := ENNReal.coe_le_coe.1 (hT.symm ▸ hw.2)
    rw [hcv] at hlt'
    exact absurd hlt' (not_lt.2 hwT)

/-- **The chart value at the end point of a line.**  The line `η = ψ ∘ γ` (on its clock) ends at `η T`; if the chart
`φ` has the limit `w` there along the domain, then `w` is the end point of the chart line. -/
theorem chart_end {φ ψ : ℂ → ℂ} {D : Set ℂ} {η γ : ℝ≥0 → ℂ} {T u : ℝ≥0} {w : ℂ}
    (hψ : MapsTo ψ QuantumZipper.H D) (hφψ : ∀ z ∈ QuantumZipper.H, φ (ψ z) = z)
    (hm : StrictMonoOn c {v | (v : ℝ≥0∞) ≤ U})
    (hi : c '' {v | (v : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ζ})
    (heq : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ U → η (c v) = ψ (γ v))
    (hη : ContinuousOn η {s | (s : ℝ≥0∞) ≤ ζ}) (hγ : ContinuousOn γ {v | (v : ℝ≥0∞) ≤ U})
    (h0 : s₀ < T) (hT : (T : ℝ≥0∞) = ζ) (hu0 : 0 < u) (hu : (u : ℝ≥0∞) = U) (hcu : c u = T)
    (hH : ∀ q : ℝ≥0, q < u → ∃ r : ℝ≥0, q < r ∧ r ≤ u ∧ γ r ∈ QuantumZipper.H)
    (hlim : Tendsto φ (𝓝[D] (η T)) (𝓝 w)) : w = γ u := by
  set A : Set ℝ≥0 := {r | r ≤ u ∧ γ r ∈ QuantumZipper.H} with hA
  have hAU : A ⊆ {v | (v : ℝ≥0∞) ≤ U} := fun r hr => hu ▸ ENNReal.coe_le_coe.2 hr.1
  have hne : (𝓝[A] u).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun V hV => ?_)
    obtain ⟨q, hq, hsub⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨0, hu0⟩
    obtain ⟨r, hqr, hru, hrH⟩ := hH q hq
    exact ⟨r, hsub ⟨hqr, hru⟩, hru, hrH⟩
  have huU : (u : ℝ≥0∞) ≤ U := hu.le
  have hγl : Tendsto γ (𝓝[A] u) (𝓝 (γ u)) := ((hγ u huU).mono hAU).tendsto
  have hcl : Tendsto c (𝓝[A] u) (𝓝 T) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hbT : max a s₀ < T := max_lt ha h0
      have hb : max a s₀ ∈ c '' {v | (v : ℝ≥0∞) ≤ U} := by
        rw [hi]
        exact ⟨le_max_right _ _, hT ▸ ENNReal.coe_le_coe.2 hbT.le⟩
      obtain ⟨v, hv, hcv⟩ := hb
      have hvu : v < u := by
        refine lt_of_le_of_ne (ENNReal.coe_le_coe.1 (hu.symm ▸ hv)) fun h => ?_
        rw [h, hcu] at hcv
        exact hbT.ne' hcv
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvu)] with r hr hvr
      calc a ≤ max a s₀ := le_max_left _ _
        _ = c v := hcv.symm
        _ < c r := hm hv (hAU hr) hvr
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : c r ≤ c u := hm.monotoneOn (hAU hr) huU hr.1
      exact (hcu ▸ this).trans_lt ha
  have hcmem : ∀ᶠ r in 𝓝[A] u, c r ∈ {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ζ} := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have : c r ∈ c '' {v | (v : ℝ≥0∞) ≤ U} := mem_image_of_mem c (hAU hr)
    rw [hi] at this
    exact this.2
  have hηl : Tendsto (fun r => η (c r)) (𝓝[A] u) (𝓝 (η T)) :=
    (hη T hT.le).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hcl, hcmem⟩)
  have hηD : Tendsto (fun r => η (c r)) (𝓝[A] u) (𝓝[D] (η T)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hηl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [heq r (hAU hr)]
    exact hψ hr.2
  refine tendsto_nhds_unique (hlim.comp hηD) (hγl.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  show γ r = φ (η (c r))
  rw [heq r (hAU hr), hφψ _ hr.2]

end Clock

/-! ## The exceptional events of a pair are measurable -/

section Events

variable {S : Type} [MeasurableSpace S] {γ γ' : S → ℝ≥0 → ℂ} {U U' : S → ℝ≥0∞}

/-- The nonnegative time of a rational number. -/
def qt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem exists_qt_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ, a < qt q ∧ qt q < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h0 : (0 : ℝ) ≤ q := a.2.trans h1.le
  refine ⟨q, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, qt, Real.coe_toNNReal _ h0] <;> assumption

/-- The end point of the line. -/
def endVal (γ : S → ℝ≥0 → ℂ) (U : S → ℝ≥0∞) (x : S) : ℂ := γ x (U x).toNNReal

theorem measurable_endVal (hγ : ∀ t : ℝ≥0, Measurable fun x => γ x t) (hU : Measurable U)
    (hc : ∀ x, ContinuousOn (γ x) {u | (u : ℝ≥0∞) ≤ U x}) : Measurable (endVal γ U) := by
  set τ : S → ℝ≥0 := fun x => (U x).toNNReal with hτ
  have hτm : Measurable τ := hU.ennreal_toNNReal
  let f : ℕ → S → ℂ := fun n x => γ x ((⌊τ x * (n + 1)⌋₊ : ℝ≥0) / (n + 1))
  have hf : ∀ n, Measurable (f n) := by
    intro n
    have h1 : Measurable fun p : ℕ × S => γ p.2 ((p.1 : ℝ≥0) / (n + 1)) :=
      measurable_from_prod_countable_right fun k => hγ ((k : ℝ≥0) / (n + 1))
    exact h1.comp ((Nat.measurable_floor.comp (hτm.mul_const _)).prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 fun x => ?_)
  by_cases htop : U x = ⊤
  · have h0 : τ x = 0 := by simp [hτ, htop]
    have e : ∀ n, f n x = endVal γ U x := fun n => by
      show γ x _ = γ x (τ x)
      simp [h0]
    simp only [e]
    exact tendsto_const_nhds
  have hτU : (τ x : ℝ≥0∞) = U x := ENNReal.coe_toNNReal htop
  have hle : ∀ n : ℕ, (⌊τ x * (n + 1)⌋₊ : ℝ≥0) / (n + 1) ≤ τ x := fun n => by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le zero_le
  have ht : Tendsto (fun n : ℕ => (⌊τ x * (n + 1)⌋₊ : ℝ≥0) / (n + 1)) atTop (𝓝 (τ x)) := by
    have h1 : Tendsto (fun n : ℕ => τ x - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (τ x - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [tsub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) hle
    rw [tsub_le_iff_right, ← add_div, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have hmem : ∀ n : ℕ, (⌊τ x * (n + 1)⌋₊ : ℝ≥0) / (n + 1) ∈ {u : ℝ≥0 | (u : ℝ≥0∞) ≤ U x} :=
    fun n => (ENNReal.coe_le_coe.2 (hle n)).trans_eq hτU
  exact (hc x (τ x) hτU.le).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall hmem⟩)

/-- The first line comes within every distance of the end point of the second at times of one compact interval. -/
def Hit (γ γ' : S → ℝ≥0 → ℂ) (U U' : S → ℝ≥0∞) : Set S :=
  {x | 0 < U' x ∧ U' x ≠ ⊤ ∧ ∃ a b : ℚ, 0 < qt a ∧ (qt b : ℝ≥0∞) < U x ∧
    ∀ n : ℕ, ∃ r : ℚ, qt a ≤ qt r ∧ qt r ≤ qt b ∧ ‖γ x (qt r) - endVal γ' U' x‖ < 1 / (n + 1)}

theorem measurableSet_hit (hγ : ∀ t : ℝ≥0, Measurable fun x => γ x t)
    (hγ' : ∀ t : ℝ≥0, Measurable fun x => γ' x t) (hU : Measurable U) (hU' : Measurable U')
    (hc' : ∀ x, ContinuousOn (γ' x) {u | (u : ℝ≥0∞) ≤ U' x}) : MeasurableSet (Hit γ γ' U U') := by
  have he := measurable_endVal hγ' hU' hc'
  have e : Hit γ γ' U U' = {x | 0 < U' x} ∩ {x | U' x = ⊤}ᶜ ∩ ⋃ a : ℚ, ⋃ b : ℚ,
      ({_x : S | 0 < qt a} ∩ {x | (qt b : ℝ≥0∞) < U x} ∩ ⋂ n : ℕ, ⋃ r : ℚ,
        ({_x : S | qt a ≤ qt r ∧ qt r ≤ qt b} ∩ {x | ‖γ x (qt r) - endVal γ' U' x‖ < 1 / (n + 1)})) := by
    ext x
    simp only [Hit, mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨h1, h2, a, b, h3, h4, h5⟩
      refine ⟨⟨h1, h2⟩, a, b, ⟨h3, h4⟩, fun n => ?_⟩
      obtain ⟨r, h6, h7, h8⟩ := h5 n
      exact ⟨r, ⟨h6, h7⟩, h8⟩
    · rintro ⟨⟨h1, h2⟩, a, b, ⟨h3, h4⟩, h5⟩
      refine ⟨h1, h2, a, b, h3, h4, fun n => ?_⟩
      obtain ⟨r, ⟨h6, h7⟩, h8⟩ := h5 n
      exact ⟨r, h6, h7, h8⟩
  rw [e]
  refine ((measurableSet_lt measurable_const hU').inter (hU' (measurableSet_singleton ⊤)).compl).inter ?_
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine ((MeasurableSet.const _).inter (measurableSet_lt measurable_const hU)).inter ?_
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r => (MeasurableSet.const _).inter ?_
  exact measurableSet_lt ((hγ _).sub he).norm measurable_const

/-- For a continuous first line, `Hit` is the event that it visits the end point of the second at a positive time
before its own lifetime. -/
theorem mem_hit_iff {x : S} (hc : ContinuousOn (γ x) {u | (u : ℝ≥0∞) ≤ U x}) :
    x ∈ Hit γ γ' U U' ↔ 0 < U' x ∧ U' x ≠ ⊤ ∧
      ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ≥0∞) < U x ∧ γ x u = endVal γ' U' x := by
  constructor
  · rintro ⟨h1, h2, a, b, ha, hb, h⟩
    refine ⟨h1, h2, ?_⟩
    have hsub : Icc (qt a) (qt b) ⊆ {u | (u : ℝ≥0∞) ≤ U x} := fun u hu =>
      (ENNReal.coe_le_coe.2 hu.2).trans hb.le
    have hne : (Icc (qt a) (qt b)).Nonempty := by
      obtain ⟨r, h3, h4, -⟩ := h 0
      exact ⟨qt r, h3, h4⟩
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn hne
      (f := fun u => ‖γ x u - endVal γ' U' x‖) ((hc.mono hsub).sub continuousOn_const).norm
    refine ⟨u, ha.trans_le hu.1, (ENNReal.coe_le_coe.2 hu.2).trans_lt hb, ?_⟩
    have h0 : ‖γ x u - endVal γ' U' x‖ ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨r, h3, h4, h5⟩ := h n
      rw [zero_add]
      exact ((isMinOn_iff.1 hmin _ ⟨h3, h4⟩).trans_lt h5).trans hn
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  · rintro ⟨h1, h2, u, hu0, huU, he⟩
    obtain ⟨a, ha0, hau⟩ := exists_qt_btwn hu0
    obtain ⟨c, huc, hcU⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 huU
    obtain ⟨b, hub, hbc⟩ := exists_qt_btwn (ENNReal.coe_lt_coe.1 huc)
    have hbU : (qt b : ℝ≥0∞) < U x := (ENNReal.coe_lt_coe.2 hbc).trans hcU
    refine ⟨h1, h2, a, b, ha0, hbU, fun n => ?_⟩
    have hcont : ContinuousWithinAt (γ x) {u | (u : ℝ≥0∞) ≤ U x} u := hc u huU.le
    have hev : ∀ᶠ v in 𝓝[{u | (u : ℝ≥0∞) ≤ U x}] u, ‖γ x v - endVal γ' U' x‖ < 1 / (n + 1) := by
      have := Metric.tendsto_nhds.1 hcont.tendsto (1 / (n + 1)) (by positivity)
      filter_upwards [this] with v hv
      rwa [← he, ← dist_eq_norm]
    obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
    have hW : V ∩ Ioo (qt a) (qt b) ∈ 𝓝 u := inter_mem hV (Ioo_mem_nhds hau hub)
    obtain ⟨l, r', hlr, hsub'⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hu0⟩ ⟨_, hub⟩).1 hW
    obtain ⟨r, h3, h4⟩ := exists_qt_btwn (hlr.1.trans hlr.2)
    obtain ⟨hrV, hr1, hr2⟩ := hsub' ⟨h3, h4⟩
    refine ⟨r, hr1.le, hr2.le, hsub ⟨hrV, ?_⟩⟩
    exact (ENNReal.coe_le_coe.2 hr2.le).trans hbU.le

/-- The line is in the half-plane at times arbitrarily close to its lifetime. -/
def Inner (γ : S → ℝ≥0 → ℂ) (U : S → ℝ≥0∞) : Set S :=
  {x | ∀ q : ℚ, (qt q : ℝ≥0∞) < U x → ∃ r : ℚ, qt q < qt r ∧ (qt r : ℝ≥0∞) ≤ U x ∧ 0 < (γ x (qt r)).im}

theorem measurableSet_inner (hγ : ∀ t : ℝ≥0, Measurable fun x => γ x t) (hU : Measurable U) :
    MeasurableSet (Inner γ U) := by
  have e : Inner γ U = ⋂ q : ℚ, ({x | (qt q : ℝ≥0∞) < U x}ᶜ ∪ ⋃ r : ℚ,
      ({_x : S | qt q < qt r} ∩ {x | (qt r : ℝ≥0∞) ≤ U x} ∩ {x | 0 < (γ x (qt r)).im})) := by
    ext x
    simp only [Inner, mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff,
      and_assoc, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun q => (measurableSet_lt measurable_const hU).compl.union ?_
  refine MeasurableSet.iUnion fun r => ((MeasurableSet.const _).inter (measurableSet_le measurable_const hU)).inter ?_
  exact measurableSet_lt measurable_const (Complex.measurable_im.comp (hγ _))

theorem mem_inner {x : S} {x₀ : ℝ} (hp : IsPathGood (γ x) (U x) x₀) : x ∈ Inner γ U := by
  intro q hq
  obtain ⟨c, hqc, hcU⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  obtain ⟨s, hs1, hs2, hsH⟩ := InteractingSLE.Sec7.IsPathGood.exists_rat_mem_H hp (ENNReal.coe_lt_coe.1 hqc) hcU.le
  exact ⟨s, hs1, (ENNReal.coe_le_coe.2 hs2.le).trans hcU.le, hsH⟩

theorem inner_near {x : S} (hx : x ∈ Inner γ U) {u : ℝ≥0} (hu : (u : ℝ≥0∞) = U x) (q : ℝ≥0) (hq : q < u) :
    ∃ r : ℝ≥0, q < r ∧ r ≤ u ∧ γ x r ∈ QuantumZipper.H := by
  obtain ⟨p, hqp, hpu⟩ := exists_qt_btwn hq
  obtain ⟨r, h1, h2, h3⟩ := hx p (hu ▸ ENNReal.coe_lt_coe.2 hpu)
  exact ⟨qt r, hqp.trans h1, ENNReal.coe_le_coe.1 (hu.symm ▸ h2), h3⟩

end Events

/-! ## The reduction -/

/-- **After the first common point, neither line passes through the end point of the other one**, if this holds for
pairs from a common start. -/
theorem lines_miss_end_point_of_pair (hpair : PairMissTerminal) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (η' : Ω → ℝ≥0 → ℂ) (ζ' : Ω → ℝ≥0∞)
    (hη' : InteractingSLE.IsFlowLine k b.value b.changes y φ P h η' ζ')
    (hxy : x < y) (hθφ : θ < φ) (hφθ : φ < θ + Real.pi) :
    ∀ᵐ ω ∂P, ∀ s₀ t₀ : ℝ≥0,
      InteractingSLE.IsFirstContact (η' ω) (ζ' ω) (η ω) (ζ ω) t₀ s₀ →
        ((s₀ : ℝ≥0∞) < ζ ω → ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ ω →
            ∀ t : ℝ≥0, t₀ < t → (t : ℝ≥0∞) < ζ' ω → η' ω t ≠ η ω T) ∧
          ((t₀ : ℝ≥0∞) < ζ' ω → ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ' ω →
            ∀ s : ℝ≥0, s₀ < s → (s : ℝ≥0∞) < ζ ω → η ω s ≠ η' ω T) := by
  have hb' : IsPiecewiseConstantBoundaryData b.value b.changes := hb
  obtain ⟨S, mS, H, γ₁, γ₂, U₁, U₂, M, β, X, K, hco, hM, hβ, hX, hK, hlaw, hpairs, hpath⟩ :=
    InteractingSLE.AuditFix.ContactInputs.firstContactRestartLim k hk hk4 b.value b.changes hb'
      y x φ θ hxy hφθ P h hh η' η ζ' ζ hη' hη
  obtain ⟨-, hU₁, hU₂, hγ₁, hγ₂, hc₁, hc₂⟩ := id hco
  set G : Set S := (Hit γ₁ γ₂ U₁ U₂)ᶜ ∩ (Hit γ₂ γ₁ U₂ U₁)ᶜ ∩ Inner γ₁ U₁ ∩ Inner γ₂ U₂ with hGdef
  have hGm : MeasurableSet G :=
    (((measurableSet_hit hγ₁ hγ₂ hU₁ hU₂ hc₂).compl.inter
      (measurableSet_hit hγ₂ hγ₁ hU₂ hU₁ hc₁).compl).inter (measurableSet_inner hγ₁ hU₁)).inter
      (measurableSet_inner hγ₂ hU₂)
  haveI := hK
  have hG : ∀ᵐ c ∂(P.restrict M).map β, ∀ᵐ z ∂K c, z ∈ G := by
    filter_upwards [hpairs] with c hc
    have h1 := hpair k φ θ hk hk4 hθφ hφθ c c.isPiecewiseConstantBoundaryData (K c) H γ₁ γ₂ U₁ U₂ hc hco
    filter_upwards [h1,
      InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
        hk hk4 hc.2.1,
      InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement
        hk hk4 hc.2.2] with z h1 h2 h3
    refine ⟨⟨⟨fun hit => ?_, fun hit => ?_⟩, mem_inner h2⟩, mem_inner h3⟩
    · obtain ⟨h0, htop, u, hu0, huU, he⟩ := (mem_hit_iff (hc₁ z)).1 hit
      have hT : ((U₂ z).toNNReal : ℝ≥0∞) = U₂ z := ENNReal.coe_toNNReal htop
      exact h1.1 _ (ENNReal.toNNReal_pos h0.ne' htop) hT u hu0 huU he
    · obtain ⟨h0, htop, u, hu0, huU, he⟩ := (mem_hit_iff (hc₂ z)).1 hit
      have hT : ((U₁ z).toNNReal : ℝ≥0∞) = U₁ z := ENNReal.coe_toNNReal htop
      exact h1.2 _ (ENNReal.toNNReal_pos h0.ne' htop) hT u hu0 huU he
  have hX' : ∀ᵐ ω ∂P, ω ∈ M → X ω ∈ G := by
    have h1 : ∀ᵐ p ∂((P.restrict M).map β ⊗ₘ K), p.2 ∈ G :=
      Measure.ae_compProd_of_ae_ae (measurable_snd hGm) hG
    rw [← hlaw] at h1
    exact (ae_restrict_iff' hM).1 (ae_of_ae_map (hβ.prodMk hX).aemeasurable h1)
  filter_upwards [hpath, hX',
    InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement hk hk4 hη,
    InteractingSLE.Restart.ae_isPathGood_of_isFlowLine InteractingSLE.Theorem15.aux25Statement hk hk4 hη']
    with ω hω hgood hp hp'
  intro s₀ t₀ hfc
  refine ⟨fun hs₀ T hT t ht htζ heq => ?_, fun ht₀ T hT s hs hsζ heq => ?_⟩
  · have ht₀ : (t₀ : ℝ≥0∞) < ζ' ω := (ENNReal.coe_lt_coe.2 ht).trans htζ
    have hsT : s₀ < T := ENNReal.coe_lt_coe.1 (hT.symm ▸ hs₀)
    obtain ⟨hMω, φc, ψ, lift, c₁, c₂, -, hbij, hinv, -, -, -, -, hm₁, hi₁, hm₂, hi₂, he₁, he₂, hl₁, -⟩ :=
      hω t₀ s₀ hfc ht₀ hs₀
    obtain ⟨⟨⟨hnot, -⟩, -⟩, hin⟩ := hgood hMω
    obtain ⟨u₂, hu₂0, hu₂U, hcu₂⟩ := clock_end hm₂ hi₂ hsT hT
    obtain ⟨u₁, hu₁0, hu₁U, hcu₁⟩ := clock_inner hm₁ hi₁ ht htζ
    have hlim := hl₁ u₁ hu₁U
    rw [hcu₁, heq] at hlim
    have hw := chart_end hbij.mapsTo hinv hm₂ hi₂ he₂ hp.continuousOn (hc₂ (X ω)) hsT hT hu₂0 hu₂U hcu₂
      (inner_near hin hu₂U) hlim
    have htop : U₂ (X ω) ≠ ⊤ := hu₂U ▸ ENNReal.coe_ne_top
    have h0 : 0 < U₂ (X ω) := hu₂U ▸ ENNReal.coe_pos.2 hu₂0
    refine hnot ((mem_hit_iff (hc₁ (X ω))).2 ⟨h0, htop, u₁, hu₁0, hu₁U, hw.trans ?_⟩)
    rw [endVal, ← hu₂U, ENNReal.toNNReal_coe]
  · have hs₀ : (s₀ : ℝ≥0∞) < ζ ω := (ENNReal.coe_lt_coe.2 hs).trans hsζ
    have htT : t₀ < T := ENNReal.coe_lt_coe.1 (hT.symm ▸ ht₀)
    obtain ⟨hMω, φc, ψ, lift, c₁, c₂, -, hbij, hinv, -, -, -, -, hm₁, hi₁, hm₂, hi₂, he₁, he₂, -, hl₂⟩ :=
      hω t₀ s₀ hfc ht₀ hs₀
    obtain ⟨⟨⟨-, hnot⟩, hin⟩, -⟩ := hgood hMω
    obtain ⟨u₁, hu₁0, hu₁U, hcu₁⟩ := clock_end hm₁ hi₁ htT hT
    obtain ⟨u₂, hu₂0, hu₂U, hcu₂⟩ := clock_inner hm₂ hi₂ hs hsζ
    have hlim := hl₂ u₂ hu₂U
    rw [hcu₂, heq] at hlim
    have hw := chart_end hbij.mapsTo hinv hm₁ hi₁ he₁ hp'.continuousOn (hc₁ (X ω)) htT hT hu₁0 hu₁U hcu₁
      (inner_near hin hu₁U) hlim
    have htop : U₁ (X ω) ≠ ⊤ := hu₁U ▸ ENNReal.coe_ne_top
    have h0 : 0 < U₁ (X ω) := hu₁U ▸ ENNReal.coe_pos.2 hu₁0
    refine hnot ((mem_hit_iff (hc₂ (X ω))).2 ⟨h0, htop, u₂, hu₂0, hu₂U, hw.trans ?_⟩)
    rw [endVal, ← hu₁U, ENNReal.toNNReal_coe]

end IGBlueprint.PrintedIV.P8a
