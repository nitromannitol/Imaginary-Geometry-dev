import IGBlueprint.Lib.N11_2FinBoxC
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N15_1

/-!
# Node 11.2: the uniform comparison across one gate

`box`: the step `Box` of `N11_2FinDefs`, from node 11.1 with one gate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N11_2FinBox

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The two words around one gate. -/
def cmp (w w' : Word) (c ρ : ℝ) : Comparison 1 := ⟨fun b => part1 (bif b then w' else w) c ρ, S0, univ⟩

theorem abs_sign (s : Side) (x : ℝ) : |s.sign * x| = |x| := by
  rw [abs_mul]; cases s <;> norm_num [Side.sign]

theorem cmp_valid {N : ℕ} {B σ : ℝ} {w w' : Word} {s : Side} {t ρ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hσt : σ * t ≤ ρ)
    (ht : ρ * Real.exp (4 * Real.pi) < t) (hw : Fit N B w) (hw' : Fit N B w')
    (he : ∀ s₁ x, 0 ≤ x → (s₁ = s → ρ * Real.exp (-(4 * Real.pi)) < |x - t|) → w.cum s₁ x = w'.cum s₁ x)
    (hf : Free w s t (ρ * Real.exp (-(4 * Real.pi))) (ρ * Real.exp (4 * Real.pi)))
    (hf' : Free w' s t (ρ * Real.exp (-(4 * Real.pi))) (ρ * Real.exp (4 * Real.pi))) :
    (cmp w w' (s.sign * t) ρ).valid N B σ := by
  have hπ := Real.pi_pos
  have h1 : 1 < Real.exp (4 * Real.pi) := Real.one_lt_exp_iff.2 (by positivity)
  have h2 : Real.exp (-(4 * Real.pi)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρt : ρ < t := by nlinarith
  refine ⟨S0_valid, MeasurableSet.univ, ⟨fun _ _ => rfl, ?_, Or.inl ⟨pole, N17_2Chart.pole_mem, core_pole hρ, core_pole hρ⟩⟩,
    ?_, fun _ _ _ => rfl, ?_⟩
  · rintro z ⟨hz, hzh⟩ hzw
    change core (s.sign * t) ρ z ∉ (part1 w (s.sign * t) ρ).wall at hzw
    change ChordData.sameReading ⟨w, id⟩ ⟨w', id⟩ (core (s.sign * t) ρ z) (core (s.sign * t) ρ z)
    obtain ⟨h3, h4⟩ := core_mem (c := s.sign * t) hρ hz
    rcases h3 with h3 | ⟨u, hu, h3⟩
    · exact Or.inl ⟨h3, h3⟩
    rw [← h3] at hzw h4 ⊢
    have hun : u ∉ outo (s.sign * t) ρ := fun h => hzh (by
      rw [← h4]; exact N17_2Chart.mem_half.2 ((jk_pos_iff hρ hu).2 h))
    have hne : ‖u - (s.sign * t : ℝ)‖ ≠ ρ := fun h => hzw (by rw [wall_eq hρ]; exact ⟨u, ⟨hu.1, h⟩, rfl⟩)
    have hlt : ρ < ‖u - (s.sign * t : ℝ)‖ := hu.2.lt_of_ne (Ne.symm hne)
    have hi : u.im = 0 := by
      by_contra h
      exact hun ⟨hu.1.lt_of_ne (Ne.symm h), hlt⟩
    set x := u.re with hx
    have hux : u = (x : ℂ) := Complex.ext rfl (by rw [hi, Complex.ofReal_im])
    by_cases hx0 : x = 0
    · rw [hux, hx0, Complex.ofReal_zero]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Side, x ∈ s₁.ray := by
        rcases lt_or_gt_of_ne hx0 with h | h
        · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
        · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩
      refine Or.inr (Or.inr ⟨s₁, x, hs₁, x, hs₁, by rw [hux]; rfl, by rw [hux]; rfl, he s₁ |x| (abs_nonneg _) fun e => ?_⟩)
      subst e
      have h5 : 0 < s₁.sign * x := hs₁
      have h6 : |x| = s₁.sign * x := by rw [← abs_sign s₁ x, abs_of_pos h5]
      have h7 : |(|x| - t)| = ‖u - (s₁.sign * t : ℝ)‖ := by
        rw [hux, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h6, ← abs_sign s₁ (x - s₁.sign * t)]
        congr 1
        have : s₁.sign * s₁.sign = 1 := by cases s₁ <;> norm_num [Side.sign]
        linear_combination t * this
      rw [h7]
      nlinarith
  · rintro (_ | _)
    · exact part1_valid hρ hσ hσt ht hw hf
    · exact part1_valid hρ hσ hσt ht hw' hf'
  · intro _ z hz
    obtain ⟨x, hx, h3, h4, -⟩ := rail_point (s := s) hρ ht hz
    refine Or.inr (Or.inr ⟨s, x, hx, x, hx, h3, h3, he s |x| (abs_nonneg _) fun _ => h4⟩)

theorem measurable_part {f : Curve → Curve} {F B : Set Curve} (hF : IsClosed F) (hf : ContinuousOn f F) (hB : MeasurableSet B) :
    MeasurableSet {y | y ∈ F ∧ f y ∈ B} := by
  have h := (continuousOn_iff_continuous_domRestrict.1 hf).measurable hB
  have h2 := hF.measurableSet.subtype_image h
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨⟨y, h3⟩, h4, rfl⟩
  · rintro ⟨⟨z, hz⟩, h4, rfl⟩; exact ⟨hz, h4⟩

/-- **Node 11.2: changing the marks inside one gate costs a bounded factor.** -/
theorem box : Box := by
  intro k B σ N hk hB hσ
  obtain ⟨M, g, ok, m, -, h, -⟩ := N11_1Wid.n11_1_wide k σ B hk hσ hB 1 N
  refine ⟨Real.exp M, Real.exp_pos _, fun w w' s t ρ hρ hσt ht hw hw' he hf hf' A hA => ?_⟩
  have hπ := Real.pi_pos
  have h1 : 1 < Real.exp (4 * Real.pi) := Real.one_lt_exp_iff.2 (by positivity)
  have hρt : ρ < t := by nlinarith
  set c := s.sign * t with hc
  set R := ρ * Real.exp (4 * Real.pi) with hR
  have hρR : ρ ≤ R := by nlinarith
  have hcρ : ρ < |c| := by rw [hc, abs_sign, abs_of_pos (hρ.trans hρt)]; exact hρt
  have hv := cmp_valid hρ hσ hσt ht hw hw' he hf hf'
  obtain ⟨⟨-, -, hw1⟩, -, -, hok, hgM⟩ := h _ hv
  have hrd : ∀ {u : Word}, Fit N B u → u.ready := fun hu => N5_2Fin.ready_of_cum hu.ord fun s => by rw [hu.zero]; norm_num
  have hpr := fun {u : Word} (hu : Fit N B u) => StageLaw.isProbabilityMeasure_chordal (k := k) hk.1 (hrd hu).1
  -- the measurable event
  set E := toMeasurable (chordal k w) A ∩ Miss c R with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).inter (measurableSet_Miss c R)
  have hsub : ∀ X ∈ A, X.trace ⊆ closure half → X ∈ E := fun X hX hX' =>
    ⟨subset_toMeasurable _ _ hX, hX', hA X hX⟩
  have h2 : chordal k w' A ≤ chordal k w' E := by
    refine measure_mono_ae ?_
    filter_upwards [N3_2.ae_trace hk.1 hw'.ord] with X hX hXA
    exact hsub X hXA hX
  have h3 : chordal k w E ≤ chordal k w A := by
    rw [← measure_toMeasurable A]; exact measure_mono inter_subset_left
  -- the records
  set F : Set Curve := {y | y ∈ {y : Curve | y.trace ⊆ closure half} ∧ y.map (core c ρ) ∈ E} with hF
  have hFm : MeasurableSet F := measurable_part (N17_2Chart.isClosed_traceIn isClosed_closure)
    (N17_2Chart.continuousOn_map isClosed_closure.isCompact (core_cont hρ)) hEm
  have hin : ∀ (u : Word), ∀ X ∈ E, (part1 u c ρ).confined S0 X ∧ (part1 u c ρ).read S0 X ∈ F := fun u X hX => by
    have hXK := trace_K hρR hX.2
    refine ⟨confined_good hρ le_rfl u hX.2, ?_⟩
    rw [read_good hρ hρR u hX.2]
    exact ⟨trace_jk hρ hXK, by rw [back hρ hXK]; exact hX⟩
  have hap : ∀ b : Bool, (cmp w w' c ρ).law k b F = chordal k (bif b then w' else w)
      ({X | (part1 (bif b then w' else w) c ρ).read S0 X ∈ F} ∩ {X | (part1 (bif b then w' else w) c ρ).confined S0 X}) := by
    intro b
    have hrr := N11_1Rep.read N11_1Rep.conv k σ B 1 N hk hσ (part1 (bif b then w' else w) c ρ) S0 (hv.2.2.2.1 b) S0_valid
    show (Measure.map ((part1 (bif b then w' else w) c ρ).read S0) ((chordal k (part1 (bif b then w' else w) c ρ).d.w).restrict
      {X | (part1 (bif b then w' else w) c ρ).confined S0 X})).restrict univ F = _
    rw [Measure.restrict_univ, Measure.map_apply_of_aemeasurable hrr.2.1 hFm]
    exact Measure.restrict_apply₀ (hrr.2.1.nullMeasurable hFm)
  have h4 : chordal k w' E ≤ (cmp w w' c ρ).law k true F := by
    rw [hap true]
    exact measure_mono fun X hX => ⟨(hin w' X hX).2, (hin w' X hX).1⟩
  have h5 : (cmp w w' c ρ).law k false F ≤ chordal k w E := by
    rw [hap false]
    refine measure_mono_ae ?_
    filter_upwards [N3_2.ae_trace hk.1 hw.ord, N15_1.ae_start_ready hk.1 (hrd hw)] with X hX hX0 hXF
    have h6 := hXF.1.2
    have h7 := eq_of_confined hρ hcρ hρR w hX0 hX h6.2
    change X ∈ E
    rw [← h7]; exact h6
  have h6 : (cmp w w' c ρ).law k true F ≤ ENNReal.ofReal (Real.exp M) * (cmp w w' c ρ).law k false F := by
    rw [hw1, weight, withDensity_apply _ hFm]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (Real.exp M)) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hok] with X hX
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hgM X hX)))
    · rw [setLIntegral_const]
  calc chordal k w' A ≤ (cmp w w' c ρ).law k true F := h2.trans h4
    _ ≤ _ := h6.trans (mul_le_mul_right (h5.trans h3) _)

end IGBlueprint.Lib.N11_2FinBox
