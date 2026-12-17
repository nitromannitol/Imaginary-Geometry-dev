import IGBlueprint.Lib.RMkWin

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # Node 20.0: `RadialMarkov` for the one-force word

* `ae_valid_proc`, `ae_valid_rest`: the radial process, and the radial process restarted at a
  stopping time, are almost surely valid (window traces from rational times, through
  `RadSew.valid_of_tracedE`).
* `resume_of_valid`: on valid paths whose restart at `s` is valid, the inverse maps and the tip
  compose at `s` (`RadSew.radialInv_add_closure`, `RadSew.radialTip_add`).
* `markov_resume`: the resume conjunct for a record stop.
* `radialMarkov_one`: **`RadialMarkov q μ (CircleWord.one w (w + x) ρ)`**. -/

namespace IGBlueprint.Lib.RMk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.OneUnique IGBlueprint.Lib.RadSew IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartInst IGBlueprint.Lib.RadTransfer InteractingSLE.Bessel

theorem shiftW_shiftW (W : Angle) (a b : ℝ≥0) : shiftW (shiftW W a) b = shiftW W (a + b) :=
  funext fun r => by simp only [shiftW, add_assoc]

theorem winTracedE_shift {W : Angle} {a b : ℝ≥0} {T z : ℝ} :
    WinTracedE (shiftW W a) b T z ↔ WinTracedE W (a + b) T z := by
  unfold WinTracedE
  rw [shiftW_shiftW]

/-- **Resume on valid paths.** -/
theorem resume_of_valid {r : Radial} (hW : Continuous r.W) (hlife : r.life = ⊤) (hv : r.valid)
    {s : ℝ≥0} (hv' : (r.rest s).valid) (hlife' : (r.rest s).life = ⊤) : r.resume s := by
  intro t _
  have hcs : ContinuousOn (radialInv r.W s) (closure D) :=
    (hv.2 s (by rw [hlife]; exact ENNReal.coe_lt_top)).1
  have hcr : ContinuousOn (radialInv (shiftW r.W s) t) (closure D) :=
    (hv'.2 t (by rw [hlife']; exact ENNReal.coe_lt_top)).1
  exact ⟨radialTip_add hW hcs hcr, fun v hv => radialInv_add_closure hW hcs hcr hv⟩

section Proc

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {q ρ μ w x : ℝ}

theorem ae_rat {p : ℚ → ℚ → ℚ → Ω → Prop}
    (h : ∀ s T z : ℚ, 0 ≤ s → 0 < T → ∀ᵐ ω ∂P, p s T z ω) :
    ∀ᵐ ω ∂P, ∀ s T z : ℚ, 0 ≤ s → 0 < T → p s T z ω := by
  rw [ae_all_iff]; intro s
  rw [ae_all_iff]; intro T
  rw [ae_all_iff]; intro z
  by_cases hs : 0 ≤ s
  · by_cases hT : 0 < T
    · filter_upwards [h s T z hs hT] with ω hω _ _ using hω
    · exact Filter.Eventually.of_forall fun ω _ h => absurd h hT
  · exact Filter.Eventually.of_forall fun ω h => absurd h hs

/-- **The radial process is almost surely valid.** -/
theorem ae_valid_proc (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) :
    ∀ᵐ ω ∂P, (radProc q ρ μ w x B ω).valid := by
  have h := ae_rat (P := P) (p := fun s T z ω =>
    AvoidsMod z ((radProc q ρ μ w x B ω).V 0 (s : ℝ).toNNReal) →
      WinTracedE (radProc q ρ μ w x B ω).W (s : ℝ).toNNReal T z) fun s T z _ hT => by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT.le
    filter_upwards [ae_canonTraced (μ := μ) (w := w) hq hρ hx hB hBm hBc (s : ℝ).toNNReal hT0
      (z : ℝ)] with ω hω hav
    exact winTracedE_of_canon (continuous_radProc hBc hρ ω).1 hT0 (hω hav)
  filter_upwards [h] with ω hω
  exact valid_of_tracedE (W := (radProc q ρ μ w x B ω).W) (continuous_radProc hBc hρ ω).1 rfl
    (radProc_life ω) hω

/-- **The radial process restarted at a stopping time is almost surely valid.** -/
theorem ae_valid_rest (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (hullFilt (natFilt hBm) P) (fun ω => (T ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, ((radProc q ρ μ w x B ω).rest (T ω)).valid := by
  have h := ae_rat (P := P) (p := fun s T' z ω =>
    AvoidsMod z (((radProc q ρ μ w x B ω).rest (T ω)).V 0 (s : ℝ).toNNReal) →
      WinTracedE (shiftW (radProc q ρ μ w x B ω).W (T ω)) (s : ℝ).toNNReal T' z)
    fun s T' z _ hT' => by
    have hT0 : (0 : ℝ) ≤ (T' : ℝ) := by exact_mod_cast hT'.le
    filter_upwards [ae_canonTraced_stop (μ := μ) (w := w) hq hρ hx hB hBm hBc
      (isStoppingTime_add hT (s : ℝ).toNNReal) hT0 (z : ℝ)] with ω hω hav
    exact winTracedE_shift.2
      (winTracedE_of_canon (continuous_radProc hBc hρ ω).1 hT0 (hω hav))
  filter_upwards [h] with ω hω
  have hlife : ((radProc q ρ μ w x B ω).rest (T ω)).life = ⊤ := by
    simp [Radial.rest, radProc_life]
  exact valid_of_tracedE (W := shiftW (radProc q ρ μ w x B ω).W (T ω))
    (continuous_shiftW (continuous_radProc hBc hρ ω).1 (T ω)) rfl hlife hω

/-- **Resume on the driving space.** -/
theorem ae_resume_comp (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π))
    (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    {τ : Radial → ℝ≥0} (hτm : Measurable τ)
    (hτ : ∀ t, Known (P.map (radProc q ρ μ w x B)) (observed fun r : Radial => r.past t)
      {r | τ r ≤ t}) :
    ∀ᵐ ω ∂P, (radProc q ρ μ w x B ω).resume (τ (radProc q ρ μ w x B ω)) := by
  have hT := isStoppingTime_comp hB hBm hBc hρ hx hτm hτ
  filter_upwards [ae_valid_proc (μ := μ) (w := w) hq hρ hx hB hBm hBc,
    ae_valid_rest (μ := μ) (w := w) hq hρ hx hB hBm hBc hT] with ω h1 h2
  have hlife' : ((radProc q ρ μ w x B ω).rest (τ (radProc q ρ μ w x B ω))).life = ⊤ := by
    simp [Radial.rest, radProc_life]
  exact resume_of_valid (continuous_radProc hBc hρ ω).1 (radProc_life ω) h1 h2 hlife'

end Proc

variable {q ρ μ w x : ℝ}

/-- **The resume conjunct for a record stop.** -/
theorem markov_resume (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (τ : Radial → ℝ≥0)
    (hτ : RecordStop (radial q μ (CircleWord.one w (w + x) ρ)) Radial.past τ) :
    ∀ᵐ r ∂(radial q μ (CircleWord.one w (w + x) ρ)).restrict {r | (τ r : ℝ≥0∞) < r.life},
      r.resume (τ r) := by
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  have hBm := measurable_canonBM0
  have hBc := continuous_canonBM0
  have hrad : radial q μ (CircleWord.one w (w + x) ρ) = P.map (radProc q ρ μ w x canonBM0) :=
    radial_eq_map hρ hx hB hBm hBc canonBM0_zero
  obtain ⟨hτa, hτk⟩ := hτ
  have hτ₀ : Measurable (hτa.mk τ) := hτa.measurable_mk
  have heq := hτa.ae_eq_mk
  have hk₀ : ∀ t, Known (P.map (radProc q ρ μ w x canonBM0))
      (observed fun r : Radial => r.past t) {r | hτa.mk τ r ≤ t} := by
    intro t
    obtain ⟨S, hS, hSe⟩ := hτk t
    refine ⟨S, hS, ?_⟩
    rw [← hrad]
    filter_upwards [hSe, heq] with r h1 h2
    show hτa.mk τ r ≤ t ↔ r ∈ S
    rw [← h2]
    exact h1
  have h0 := ae_resume_comp hq hρ hx hB hBm hBc hτ₀ hk₀
  have h1 : ∀ᵐ r ∂radial q μ (CircleWord.one w (w + x) ρ), r.resume (hτa.mk τ r) :=
    ae_radial_of_ae hq hρ hx hB hP0 (p := fun r => r.resume (hτa.mk τ r)) h0
  refine ae_restrict_of_ae ?_
  filter_upwards [h1, heq] with r h h'
  rw [h']
  exact h

/-- **`RadialMarkov` for the one-force word.** -/
theorem radialMarkov_one (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    RadialMarkov q μ (CircleWord.one w (w + x) ρ) :=
  radialMarkov_of_resume hq hρ hx fun τ hτ => markov_resume hq hρ hx τ hτ

end IGBlueprint.Lib.RMk
