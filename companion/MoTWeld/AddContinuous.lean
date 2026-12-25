import MoTWeld.Defs
import MoT.S03A2G
import IGBlueprint.Lib.N76_1Fin

/-!
# Area and length along all radii, after the addition of a continuous function

* `vague_add`: for approximants `ε^b e^{a R_ε}` on any space, along all `ε → 0`: if `R'_ε - R_ε → v` locally uniformly, the limit is multiplied by
  `e^{a v}`.
* `patch_add`: the circle averages of `h + u` are those of `h` plus the means of `u`.
* `areaAdd`: the area measure of `h + u` is `e^{γu}` times that of `h`; `lengthAdd` is the same for the length on a part of the real line.
-/

set_option autoImplicit false
noncomputable section

set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1Fin MoT.S03A2
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.AllRadii

/-! ## Vague limits along all radii -/

section general

variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The approximants. -/
def apx (ρ : Measure X) (A : ℝ → Set X) (a b : ℝ) (R : ℝ → X → ℝ) (ε : ℝ) : Measure X :=
  weight (ρ.restrict (A ε)) fun x => ε ^ b * Real.exp (a * R ε x)

variable {ρ : Measure X} {A : ℝ → Set X} {a b : ℝ} {R R' : ℝ → X → ℝ} {O K : Set X}

theorem apx_restrict (hK : IsCompact K) {ε : ℝ} (hA : K ⊆ A ε) : (apx ρ A a b R ε).restrict K =
    (ρ.restrict K).withDensity fun x => ENNReal.ofReal (ε ^ b * Real.exp (a * R ε x)) := by
  unfold apx weight
  rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hA]

theorem apx_fin [IsFiniteMeasureOnCompacts ρ] (hK : IsCompact K) {ε : ℝ} (hA : K ⊆ A ε) (hc : ContinuousOn (R ε) K) :
    apx ρ A a b R ε K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun x => ε ^ b * Real.exp (a * R ε x))
    (continuousOn_const.mul (hc.const_mul a).rexp)
  rw [← Measure.restrict_apply_univ, apx_restrict hK hA, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC x hx))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A limit along all radii is a limit along every sequence of radii. -/
theorem vagueLocal_iff {m : ℝ → Measure X} {μ : Measure X} :
    vagueLocal O m μ ↔ ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝[>] 0) → Vg O (fun k => m (e k)) μ := by
  constructor
  · exact fun H e he => ⟨H.1, fun K hK hKO => H.2.1 K hKO hK, fun f h1 h2 h3 => (H.2.2 f h1 h2 h3).comp he⟩
  · intro H
    have h0 := H _ tendsto_dyadic
    exact ⟨h0.1, fun K hKO hK => h0.2.1 K hK hKO, fun f h1 h2 h3 => tendsto_of_seq_tendsto fun e he => (H e he).2.2 f h1 h2 h3⟩

theorem vague_add [IsFiniteMeasureOnCompacts ρ] (hO : IsOpen O) (hA : ∀ K ⊆ O, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ A ε)
    (hR : ∀ ε, Measurable (R ε)) (hR' : ∀ ε, Measurable (R' ε))
    (hc : ∀ K ⊆ O, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (R ε) K) {v : X → ℝ} (hv : ContinuousOn v O)
    (hn : ∀ K ⊆ O, IsCompact K → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |R' ε x - R ε x - v x| ≤ δ) {μ : Measure X}
    (H : vagueLocal O (apx ρ A a b R) μ) : vagueLocal O (apx ρ A a b R') (weight μ fun x => Real.exp (a * v x)) := by
  refine vagueLocal_iff.2 fun e he => ?_
  have hw : ContinuousOn (fun x => Real.exp (a * v x)) O := (hv.const_mul a).rexp
  refine Vg.weyl (ρ := ρ) hO hw (fun x => (Real.exp_pos _).le) (vagueLocal_iff.1 H e he) (fun K hK hKO => ?_) fun K hK hKO η hη => ?_
  · filter_upwards [he.eventually (hA K hKO hK), he.eventually (hc K hKO hK)] with k h1 h2 using apx_fin hK h1 h2
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hv.mono hKO)
    obtain ⟨δ, hδ, hexp⟩ := exp_near a M hη
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    filter_upwards [he.eventually (hA K hKO hK), he.eventually (hn K hKO hK δ hδ), he.eventually hpos] with k h1 h2 h3
    have h0 : ∀ r : ℝ, 0 ≤ e k ^ b * Real.exp (a * r) := fun r => mul_nonneg (Real.rpow_nonneg h3.le _) (Real.exp_pos _).le
    refine ⟨_, _, (((hR (e k)).const_mul a).exp).const_mul _, (((hR' (e k)).const_mul a).exp).const_mul _, fun x => h0 _,
      fun x => h0 _, apx_restrict hK h1, apx_restrict hK h1, ae_of_all _ fun x hx => ?_⟩
    have h4 := hexp (v x) (R' (e k) x - R (e k) x) (by simpa using hM x hx) (h2 x hx)
    have e1 : e k ^ b * Real.exp (a * R' (e k) x) - Real.exp (a * v x) * (e k ^ b * Real.exp (a * R (e k) x)) =
        (Real.exp (a * (R' (e k) x - R (e k) x)) - Real.exp (a * v x)) * (e k ^ b * Real.exp (a * R (e k) x)) := by
      have : a * R' (e k) x = a * (R' (e k) x - R (e k) x) + a * R (e k) x := by ring
      rw [this, Real.exp_add]; ring
    rw [e1, abs_mul, abs_of_nonneg (h0 _)]
    exact mul_le_mul_of_nonneg_right h4 (h0 _)

end general

/-! ## Circles -/

variable {U : Window} {h : Fld U} {u : ℂ → ℝ} {Z : Set ℂ}

theorem fit_two {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ r < δ, Metric.closedBall z (2 * r) ⊆ points U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  exact ⟨δ / 2, half_pos hδ, fun z hz r hr w hw => hδU (Metric.mem_cthickening_of_dist_le w z δ K hz
    ((Metric.mem_closedBall.1 hw).trans (by linarith)))⟩

/-- One circle of `h + u`. -/
theorem raw_add (hu : ContinuousOn u (points U)) {z : ℂ} {r q : ℝ} (hr : 0 < r) (hf : Metric.closedBall z (2 * r) ⊆ points U)
    (H : Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 q)) :
    Tendsto (fun n => (h + regular U u) (circleTest (U := U) z r n)) atTop (𝓝 (q + Real.circleAverage u z r)) := by
  have e : ∀ n, (h + regular U u) (circleTest (U := U) z r n) =
      h (circleTest (U := U) z r n) + ∫ w, u w * circleTest (U := U) z r n w := fun n => by
    rw [← MoT.S03A2.reg_apply hu]; rfl
  simp only [e]
  exact H.add (tendsto_average hu hr (by linarith : r < 2 * r) hf)

/-- The circles of `h + u` on a compact set of centers. -/
theorem circle_add (hu : ContinuousOn u (points U)) (hZ : Z ⊆ points U) (H : CirclePatch h Z) {K : Set ℂ} (hKZ : K ⊆ Z)
    (hK : IsCompact K) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 δ,
      quantumCircle (h + regular U u) z r = quantumCircle h z r + Real.circleAverage u z r := by
  obtain ⟨δ, hδ, -, h2⟩ := H K hKZ hK
  obtain ⟨δ', hδ', h3⟩ := fit_two hK (hKZ.trans hZ)
  refine ⟨min δ δ', lt_min hδ hδ', fun z hz r hr => ?_⟩
  have hf := h3 z hz r (hr.2.trans_le (min_le_right _ _))
  exact qc_eq hr.1 hf (raw_add hu hr.1 hf (h2 z hz r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩).2)

theorem patch_add (hu : ContinuousOn u (points U)) (hZ : Z ⊆ points U) (H : CirclePatch h Z) :
    CirclePatch (h + regular U u) Z := by
  intro K hKZ hK
  obtain ⟨δ, hδ, h1, h2⟩ := H K hKZ hK
  obtain ⟨δ', hδ', h3⟩ := fit_two hK (hKZ.trans hZ)
  obtain ⟨δ'', hδ'', h4⟩ := circle_add hu hZ H hKZ hK
  have m1 : ∀ {r}, r ∈ Ioo 0 (min δ (min δ' δ'')) → r ∈ Ioo 0 δ := fun hr => ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have m2 : ∀ {r}, r ∈ Ioo 0 (min δ (min δ' δ'')) → r < δ' := fun hr =>
    hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : ∀ {r}, r ∈ Ioo 0 (min δ (min δ' δ'')) → r ∈ Ioo 0 δ'' := fun hr =>
    ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨min δ (min δ' δ''), lt_min hδ (lt_min hδ' hδ''), ?_, fun z hz r hr => ⟨(h2 z hz r (m1 hr)).1, ?_⟩⟩
  · refine ContinuousOn.congr ((h1.mono fun p hp => ⟨hp.1, m1 hp.2⟩).add ((avg_cont hu).mono fun p hp => ⟨hp.2.1, ?_⟩))
      fun p hp => h4 p.1 hp.1 p.2 (m3 hp.2)
    exact (h2 p.1 hp.1 p.2 (m1 hp.2)).1
  · rw [h4 z hz r (m3 hr)]
    exact raw_add hu hr.1 (h3 z hz r (m2 hr)) (h2 z hz r (m1 hr)).2

/-- The circles of `h + u` minus those of `h` are close to `u`. -/
theorem circle_near (hu : ContinuousOn u (points U)) (hZ : Z ⊆ points U) (H : CirclePatch h Z) {K : Set ℂ} (hKZ : K ⊆ Z)
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      |quantumCircle (h + regular U u) z ε - quantumCircle h z ε - u z| ≤ δ := by
  obtain ⟨η, hη, h0⟩ := circle_add hu hZ H hKZ hK
  filter_upwards [eventually_small ⟨η, hη, fun r hr z hz => h0 z hz r hr⟩, eventually_small (avg_small hu hK (hKZ.trans hZ) hδ)]
    with ε h1 h2 z hz
  rw [h1 z hz, add_sub_cancel_left]
  exact h2 z hz

/-- Continuity in the center and room for the circles. -/
theorem patch_ev (H : CirclePatch h Z) {K : Set ℂ} (hKZ : K ⊆ Z) (hK : IsCompact K) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun z => quantumCircle h z ε) K) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, Metric.closedBall z ε ⊆ points U := by
  obtain ⟨δ, hδ, h1, h2⟩ := H K hKZ hK
  refine ⟨eventually_small ⟨δ, hδ, fun ε hε => ?_⟩, eventually_small ⟨δ, hδ, fun ε hε z hz => (h2 z hz ε hε).1⟩⟩
  exact h1.comp (f := fun z : ℂ => (z, ε)) (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, hε⟩

/-! ## Area and length -/

theorem localArea_eq (γ : ℝ) (h : Fld U) : localArea γ h =
    apx volume (fun ε => {z | Metric.closedBall z ε ⊆ points U}) γ (γ ^ 2 / 2) fun ε z => quantumCircle h z ε := rfl

theorem localLength_eq (γ : ℝ) (I : Set ℝ) (h : Fld U) : localLength γ I h =
    apx volume (fun ε => {x ∈ I | Metric.closedBall (x : ℂ) ε ⊆ points U}) (γ / 2) (γ ^ 2 / 4) fun ε x => quantumCircle h (x : ℂ) ε := by
  funext ε
  unfold localLength apx
  congr 1
  funext x
  rw [show γ * quantumCircle h (x : ℂ) ε / 2 = γ / 2 * quantumCircle h (x : ℂ) ε by ring]

/-- **Addition of a continuous function.** If `h` has circle averages and the area `μ` along all radii, then `h + u` has circle averages and the
area `e^{γu} μ`. -/
theorem areaAdd :
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (U : Window) (h : Fld U) (μ : Measure ℂ) (u : ℂ → ℝ), ContinuousOn u (points U) →
    CirclePatch h (points U) → AreaLimit γ h μ →
      CirclePatch (h + regular U u) (points U) ∧ AreaLimit γ (h + regular U u) (weight μ fun z => Real.exp (γ * u z)) := by
  intro γ _ U h μ u hu hp hl
  refine ⟨patch_add hu subset_rfl hp, ?_⟩
  unfold AreaLimit at hl ⊢
  rw [localArea_eq] at hl ⊢
  exact vague_add U.isOpen (fun K hK hKc => (patch_ev hp hK hKc).2) (measurable_circle h) (measurable_circle _)
    (fun K hK hKc => (patch_ev hp hK hKc).1) hu (fun K hK hKc δ hδ => circle_near hu subset_rfl hp hK hKc hδ) hl

/-- The same for the length on an open part `I` of the real line inside `U`. -/
theorem lengthAdd (γ : ℝ) {I : Set ℝ} (hI : IsOpen I) (hIU : Complex.ofReal '' I ⊆ points U) (hu : ContinuousOn u (points U)) {ν : Measure ℝ}
    (hp : CirclePatch h (Complex.ofReal '' I)) (hl : LengthLimit γ I h ν) :
    CirclePatch (h + regular U u) (Complex.ofReal '' I) ∧
      LengthLimit γ I (h + regular U u) (weight ν fun x => Real.exp (γ / 2 * u x)) := by
  refine ⟨patch_add hu hIU hp, ?_⟩
  unfold LengthLimit at hl ⊢
  rw [localLength_eq] at hl ⊢
  have hc : ∀ K ⊆ I, IsCompact K → Complex.ofReal '' K ⊆ Complex.ofReal '' I ∧ IsCompact (Complex.ofReal '' K) := fun K hK hKc =>
    ⟨image_mono hK, hKc.image Complex.continuous_ofReal⟩
  refine vague_add hI (fun K hK hKc => ?_) (fun ε => (measurable_circle h ε).comp Complex.measurable_ofReal)
    (fun ε => (measurable_circle _ ε).comp Complex.measurable_ofReal) (fun K hK hKc => ?_)
    (hu.comp Complex.continuous_ofReal.continuousOn fun x hx => hIU (mem_image_of_mem _ hx)) (fun K hK hKc δ hδ => ?_) hl
  · filter_upwards [(patch_ev hp (hc K hK hKc).1 (hc K hK hKc).2).2] with ε hε x hx using ⟨hK hx, hε _ (mem_image_of_mem _ hx)⟩
  · filter_upwards [(patch_ev hp (hc K hK hKc).1 (hc K hK hKc).2).1] with ε hε
    exact hε.comp Complex.continuous_ofReal.continuousOn (mapsTo_image _ _)
  · filter_upwards [circle_near hu hIU hp (hc K hK hKc).1 (hc K hK hKc).2 hδ] with ε hε x hx using hε _ (mem_image_of_mem _ hx)

end MoT.Weld.AllRadii
