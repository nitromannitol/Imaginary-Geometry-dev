import IGBlueprint.Lib.ExtYuLeft
import IGBlueprint.Lib.N5_2Y

/-!
# A version of a boundary flow line which is local at entrance times

For a flow line from any point of the real line, at any angle and with finite or infinite lifetime, of a
free field in the regime `0 < κ < 4`: the line frozen at its lifetime has a version which is continuous,
starts at the start point, stays in the closed half-plane, is measurable at each time, determined by the
centred field, local at entrance times and has closed traces (`exists_line_version`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H Hbar chiC)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.PrintedP8a

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Sec7 InteractingSLE.Sec6
open InteractingSLE.Sec7.Lemma71G

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Dyadic approximation from below. -/
def dyad (n : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

theorem dyad_le (n : ℕ) (s : ℝ≥0) : dyad n s ≤ s := by
  unfold dyad
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

theorem tendsto_dyad (s : ℝ≥0) : Tendsto (fun n => dyad n s) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (s : ℝ)) s.coe_nonneg).comp h2
  refine h.congr fun n => ?_
  have e : ⌊(s : ℝ) * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ := by
    refine Nat.floor_congr fun m => ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    exact Iff.rfl
  simp only [Function.comp, dyad]
  push_cast
  rw [e]

/-- Evaluating a measurable family of paths at the dyadic approximations of a measurable time. -/
theorem measurable_eval_dyad {X : Type*} [MeasurableSpace X] {F : X → ℝ≥0 → ℂ} (hF : Measurable F)
    {s : X → ℝ≥0} (hs : Measurable s) (n : ℕ) : Measurable fun x => F x (dyad n (s x)) := by
  have h1 : Measurable fun q : X × ℕ => F q.1 ((q.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun m => (measurable_pi_apply ((m : ℝ≥0) / 2 ^ n)).comp hF
  exact h1.comp (measurable_id.prodMk (Nat.measurable_floor.comp (hs.mul_const _)))

/-- A version of a flow line, frozen at its lifetime, with the hypotheses of the laws of explored curves. -/
theorem exists_line_version {κ x θ : ℝ} {b : Steps} {h : Ω → DistOn upperHalfPlaneOpens}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hκ : 0 < κ) (hκ4 : κ < 4) (hb : b.valid)
    (hh : IsGFFWithBoundaryData P h b.value b.changes) (hη : IsFlowLine κ b.value b.changes x θ P h η ζ)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b.value b.changes u₀) :
    ∃ R : Ω → ℝ≥0 → ℂ, (∀ ω, Continuous (R ω)) ∧ (∀ ω, R ω 0 = x) ∧ (∀ ω t, 0 ≤ (R ω t).im) ∧
      (∀ t, Measurable fun ω => R ω t) ∧
      (∀ t : ℝ≥0, ∃ f : DistOn upperHalfPlaneOpens → ℂ, Measurable f ∧
        (fun ω => R ω t) =ᵐ[P] fun ω => f (centredField h u₀ ω)) ∧
      IsEntranceHistoryLocal R (centredField h u₀) P ∧
      (∀ ω (T : ℝ≥0∞), IsClosed (R ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T})) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R ω t = η ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal := by
  classical
  have hL75 : Theorem15.Lemma75Statement.{0} :=
    Restart.FCPlumb.lemma75Statement_of_thm12_thm13 N2_3.theorem12 N2_3.theorem13
  obtain ⟨Φ, hΦm, hΦ⟩ := hL75 κ hκ hκ4 b.value b.changes hb x θ
  have hΦh := hΦ P h hh η ζ hη
  obtain ⟨η'', hη''m, hη''⟩ := Restart.exists_measurable_version_of_isFlowLine hη
  have htrans := N5_2.ae_transient hκ (N5_2.word_ordered b κ x θ) hη
  obtain ⟨h', 𝓕, W, VL, VR, B, -, hcpl, htr⟩ := id hη
  have hev := hcpl.1
  have hζm := Restart.measurable_lifetime_of_isFlowLine hη
  -- the frozen line
  set ρ : Ω → ℝ≥0 → ℂ := fun ω t => η ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal with hρdef
  have hle : ∀ ω (t : ℝ≥0), ((min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0∞) = min (t : ℝ≥0∞) (ζ ω) :=
    fun ω t => ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
  set good : Ω → Prop := fun ω =>
    (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → η'' ω s = η ω s) ∧ Continuous (ρ ω) ∧ ρ ω 0 = x ∧
      (∀ t, ρ ω t ∈ Hbar) ∧ (ζ ω = ⊤ → Tendsto (fun t => ‖ρ ω t‖) atTop atTop) ∧
      (Φ (h ω)).1 = ζ ω ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ω → (Φ (h ω)).2 s = η ω s with hgooddef
  have hgood : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [htrans, hη'', htr, hev.2.2.2.2, hΦh] with ω hlim hη'' htr hpath hΦω
    obtain ⟨hw0, -, -, hcw, -⟩ := hpath
    have htr0 : IsGeneratingTrace (fun t => W t ω) (ζ ω) (fun t => η ω t - x) := htr
    have hcont : ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := by
      have h1 := htr0.2.1.add (continuousOn_const (c := (x : ℂ)))
      exact h1.congr fun t _ => (sub_add_cancel (η ω t) (x : ℂ)).symm
    have h0 : η ω 0 = x := sub_eq_zero.1 htr0.1
    have hρ : Continuous (ρ ω) := by
      refine hcont.comp_continuous ?_ fun t => ?_
      · have hc : Continuous fun t : ℝ≥0 => min (t : ℝ≥0∞) (ζ ω) :=
          ENNReal.continuous_coe.min continuous_const
        exact ENNReal.continuousOn_toNNReal.comp_continuous hc fun t =>
          ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      · show ((min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0∞) ≤ ζ ω
        rw [hle]; exact min_le_right _ _
    refine ⟨hη'', hρ, ?_, fun t => ?_, fun hz => ?_, hΦω.1, hΦω.2⟩
    · simp [hρdef, h0]
    · have hs : (((min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ ω := by
        rw [hle]; exact min_le_right _ _
      have him := Sec7.IsGeneratingTrace.mem_Hbar htr0 hcw hw0 hs
      have him' : 0 ≤ (ρ ω t - x).im := him
      show 0 ≤ (ρ ω t).im
      simpa using him'
    · have e : ρ ω = η ω := funext fun t => by simp [hρdef, hz]
      rw [e]; exact ExtYu.tendsto_norm_atTop_of_pole (hlim hz)
  set G : Set Ω := (toMeasurable P {ω | ¬ good ω})ᶜ with hGdef
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGg : ∀ ω ∈ G, good ω := fun ω hω => by
    by_contra hng
    exact hω (subset_toMeasurable _ _ hng)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    have e : {ω | ¬ ω ∈ G} = toMeasurable P {ω | ¬ good ω} := by ext ω; simp [hGdef]
    rw [e, measure_toMeasurable]
    exact ae_iff.1 hgood
  set R : Ω → ℝ≥0 → ℂ := fun ω t =>
    if ω ∈ G then η'' ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal else (x : ℂ) with hRdef
  have hRG : ∀ ω ∈ G, R ω = ρ ω := fun ω hω => funext fun t => by
    simp only [hRdef, hω, ↓reduceIte]
    exact (hGg ω hω).1 _ (by rw [hle]; exact min_le_right _ _)
  have hRnG : ∀ ω ∉ G, R ω = fun _ => (x : ℂ) := fun ω hω => funext fun t => by
    simp only [hRdef, hω, ↓reduceIte]
  have hc : ∀ ω, Continuous (R ω) := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hRG ω hω]; exact (hGg ω hω).2.1
    · rw [hRnG ω hω]; exact continuous_const
  have h0 : ∀ ω, R ω 0 = x := fun ω => by
    by_cases hω : ω ∈ G
    · rw [hRG ω hω]; exact (hGg ω hω).2.2.1
    · rw [hRnG ω hω]
  have hηm : Measurable fun ω (s : ℝ≥0) => η'' ω s := measurable_pi_iff.2 hη''m
  have hm : ∀ t, Measurable fun ω => R ω t := by
    intro t
    have hs : Measurable fun ω => (min (t : ℝ≥0∞) (ζ ω)).toNNReal :=
      (measurable_const.min hζm).ennreal_toNNReal
    refine measurable_of_tendsto_metrizable
      (f := fun n ω => if ω ∈ G then η'' ω (dyad n (min (t : ℝ≥0∞) (ζ ω)).toNNReal) else (x : ℂ))
      (fun n => Measurable.ite hGm (measurable_eval_dyad hηm hs n) measurable_const) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases hω : ω ∈ G
    swap
    · simp only [hRdef, hω, ↓reduceIte]; exact tendsto_const_nhds
    have hg := hGg ω hω
    set σ : ℝ≥0 := (min (t : ℝ≥0∞) (ζ ω)).toNNReal with hσ
    have hσle : (σ : ℝ≥0∞) ≤ ζ ω := by rw [hσ, hle]; exact min_le_right _ _
    have hdle : ∀ n, ((dyad n σ : ℝ≥0) : ℝ≥0∞) ≤ ζ ω := fun n =>
      le_trans (ENNReal.coe_le_coe.2 (dyad_le _ _)) hσle
    have e : ∀ n, η'' ω (dyad n σ) = ρ ω (dyad n σ) := fun n => by
      rw [hg.1 _ (hdle n)]
      simp only [hρdef, min_eq_left (hdle n), ENNReal.toNNReal_coe]
    have e2 : η'' ω σ = ρ ω σ := by
      rw [hg.1 _ hσle]
      simp only [hρdef, min_eq_left hσle, ENNReal.toNNReal_coe]
    simp only [hRdef, hω, ↓reduceIte, ← hσ, e, e2]
    exact (hg.2.1.tendsto _).comp (tendsto_dyad _)
  have hhm0 : Measurable (centredField h u₀) := measurable_centredField hh.1 u₀
  refine ⟨R, hc, h0, fun ω t => ?_, hm, fun t => ?_, ?_, fun ω T => ?_, ?_⟩
  · by_cases hω : ω ∈ G
    · rw [hRG ω hω]; exact (hGg ω hω).2.2.2.1 t
    · rw [hRnG ω hω]; simp
  · set cst : DistOn upperHalfPlaneOpens :=
      SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u₀ with hcst
    have hadd : Measurable fun g : DistOn upperHalfPlaneOpens => g + cst :=
      Coupling.measurable_add_distOnConst cst
    set s : DistOn upperHalfPlaneOpens → ℝ≥0 := fun g => (min (t : ℝ≥0∞) (Φ (g + cst)).1).toNNReal with hsdef
    have hs : Measurable s :=
      (measurable_const.min (measurable_fst.comp (hΦm.comp hadd))).ennreal_toNNReal
    have hF : Measurable fun g => (Φ (g + cst)).2 := measurable_snd.comp (hΦm.comp hadd)
    refine ⟨fun g => limUnder atTop fun n => (Φ (g + cst)).2 (dyad n (s g)), ?_, ?_⟩
    · exact (StronglyMeasurable.limUnder fun n =>
        (measurable_eval_dyad hF hs n).stronglyMeasurable).measurable
    · filter_upwards [hGae] with ω hω
      have hg := hGg ω hω
      have hcent : centredField h u₀ ω + cst = h ω := by
        simp only [centredField, hcst, sub_add_cancel]
      have hsω : s (centredField h u₀ ω) = (min (t : ℝ≥0∞) (ζ ω)).toNNReal := by
        simp only [hsdef, hcent, hg.2.2.2.2.2.1]
      have hsle : ∀ n, ((dyad n (min (t : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ ω := fun n =>
        le_trans (ENNReal.coe_le_coe.2 (dyad_le _ _)) (by rw [hle]; exact min_le_right _ _)
      refine (Tendsto.limUnder_eq ?_).symm
      simp only [hcent, hsω]
      rw [hRG ω hω]
      have hcontρ := hg.2.1
      have e : ∀ n, (Φ (h ω)).2 (dyad n (min (t : ℝ≥0∞) (ζ ω)).toNNReal) =
          ρ ω (dyad n (min (t : ℝ≥0∞) (ζ ω)).toNNReal) := fun n => by
        rw [hg.2.2.2.2.2.2 _ (hsle n)]
        simp only [hρdef, min_eq_left (hsle n), ENNReal.toNNReal_coe]
      have e2 : ρ ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal = ρ ω t := by
        simp only [hρdef, hle, min_assoc, min_self]
      rw [← e2]
      simp only [e]
      exact (hcontρ.tendsto _).comp (tendsto_dyad _)
  · have h0H : ((x : ℝ) : ℂ) ∉ H := fun h0' => by
      have h' : (0 : ℝ) < ((x : ℝ) : ℂ).im := h0'
      simp at h'
    refine isEntranceHistoryLocal_of_capAt hhm0 hc hm (fun ω => by rw [h0 ω]; exact h0H) ?_
    intro n
    refine Restart.IsEntranceKilledHistoryLocal.isEntranceHistoryLocal
      (ζ := fun ω => Restart.cutLife (ζ ω) n) ?_
    refine retainedRangeEntranceStatement κ hκ hκ4 b.value b.changes hb x θ P h hh η ζ hη u₀ hu₀ n
      (fun ω => capAt (R ω) n) (fun ω => continuous_capAt (hc ω) n) (fun t => hm _) ?_
    filter_upwards [hGae] with ω hω t
    show R ω (min t n) = η ω (Restart.capTime n (ζ ω) t)
    have e : (min ((min t n : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal = Restart.capTime n (ζ ω) t := by
      have h1 : min (ζ ω) ((n : ℝ≥0) : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
      rw [Restart.capTime, ← ENNReal.coe_inj, hle, ENNReal.coe_min, ENNReal.coe_min,
        ENNReal.coe_toNNReal h1, min_assoc, min_comm (ζ ω)]
    rw [hRG ω hω]
    exact congrArg (η ω) e
  · by_cases hω : ω ∈ G
    swap
    · have hc' : IsClosed (R ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T}) := by
        rw [hRnG ω hω]
        exact (Set.subsingleton_of_subset_singleton (by rintro _ ⟨t, -, rfl⟩; rfl :
          (fun _ : ℝ≥0 => (x : ℂ)) '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} ⊆ {(x : ℂ)})).isClosed
      exact hc'
    have hg := hGg ω hω
    by_cases hz : ζ ω = ⊤
    · refine isClosed_image_le_of_tendsto_cobounded (hc ω) ?_ T
      rw [← tendsto_norm_atTop_iff_cobounded, hRG ω hω]
      exact hg.2.2.2.2.1 hz
    · set Z : ℝ≥0 := (ζ ω).toNNReal with hZ
      have hZ' : (Z : ℝ≥0∞) = ζ ω := ENNReal.coe_toNNReal hz
      have himg : R ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} =
          R ω '' ({t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} ∩ Iic Z) := by
        refine Subset.antisymm ?_ (image_mono inter_subset_left)
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨min t Z, ⟨le_trans (ENNReal.coe_le_coe.2 (min_le_left _ _)) ht, min_le_right t Z⟩, ?_⟩
        rw [hRG ω hω]
        simp only [hρdef, ENNReal.coe_min, hZ', min_assoc, min_self]
      rw [himg]
      have hI : IsClosed {t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} := isClosed_le ENNReal.continuous_coe continuous_const
      have hIc : IsCompact ({t : ℝ≥0 | (t : ℝ≥0∞) ≤ T} ∩ Iic Z) := by
        have : IsCompact (Iic Z) := by
          rw [← Set.Icc_bot]; exact isCompact_Icc
        exact this.inter_left hI
      exact (hIc.image (hc ω)).isClosed
  · filter_upwards [hGae] with ω hω t
    rw [hRG ω hω]

end IGBlueprint.Lib.PrintedP8a
