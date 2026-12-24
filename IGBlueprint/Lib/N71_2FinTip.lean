import IGBlueprint.Lib.N71_2FinMom
import QuantumZipper.Proofs.RS.TraceMeas
import InteractingSLE.Foundations.SLE.All
import InteractingSLE.Spec.Supplement.GW2ScheduleL25

/-!
# 71.2, the tips of almost all times have area zero

`TipStep`: for the unforced chordal `SLE_κ` in the half-plane, `κ > 4`, almost surely there is a Borel null
set `N` of times such that the trace at every other positive time lies in the open half-plane, and the
image of all these times has area zero. This replaces the two dimension results of Johansson
Viklund–Lawler in the proof of 71.2. The proof (`tipStep`) works for every `κ > 0`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

universe u

/-- Off a Borel null set of times the tips of the Loewner chain of `W` are interior, with an image of area zero. -/
def TipNull (W : ℝ → ℝ) : Prop :=
  ∃ N : Set ℝ, MeasurableSet N ∧ N ⊆ Ioi 0 ∧ volume N = 0 ∧ (∀ t ∈ Ioi 0 \ N, trace W t ∈ H) ∧
    volume (trace W '' (Ioi 0 \ N)) = 0

/-- **The step of 71.2** which the blueprint takes from Johansson Viklund–Lawler. -/
def TipStep : Prop :=
  ∀ κ : ℝ, 4 < κ → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ᵐ ω ∂P, TipNull (drive κ B ω)

/-- The deterministic conclusion: a.e. time is flat, and the driver is Hölder. -/
theorem tipNull_of {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {ε : ℝ} (hε : 0 < ε)
    (hH : ∀ N : ℕ, ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ N → 0 < s → s ≤ 1 / 2 →
      |W (t + s) - W t| ≤ Ch * s ^ a)
    (hae : ∀ᵐ t : ℝ, 0 < t → trace W t ∈ H ∧ ∃ M : ℕ, Flat W ε M t) : TipNull W := by
  set Z : Set ℝ := {t | ¬ (0 < t → trace W t ∈ H ∧ ∃ M : ℕ, Flat W ε M t)} with hZ
  have hZ0 : volume Z = 0 := hae
  have hgood : ∀ t ∈ Ioi (0 : ℝ) \ (toMeasurable volume Z ∩ Ioi 0),
      trace W t ∈ H ∧ ∃ M : ℕ, Flat W ε M t := by
    rintro t ⟨ht, hn⟩
    by_contra h
    exact hn ⟨subset_toMeasurable _ _ fun h' => h (h' ht), ht⟩
  refine ⟨toMeasurable volume Z ∩ Ioi 0, (measurableSet_toMeasurable _ _).inter measurableSet_Ioi,
    inter_subset_right, measure_mono_null inter_subset_left (by rwa [measure_toMeasurable]),
    fun t ht => (hgood t ht).1, ?_⟩
  refine measure_mono_null (t := ⋃ N : ℕ, ⋃ M : ℕ, trace W '' {t | t ∈ Icc (0 : ℝ) N ∧ Flat W ε M t}) ?_
    (measure_iUnion_null fun N => measure_iUnion_null fun M =>
      volume_flat hW hW0 hε (Nat.cast_nonneg M) N (hH N))
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨M, hM⟩ := (hgood t ht).2
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact mem_iUnion₂.2 ⟨N, M, mem_image_of_mem _ ⟨⟨(mem_Ioi.1 ht.1).le, hN⟩, hM⟩⟩

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}

theorem measurable_inv (hBm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0)
    (κ : ℝ) {y : ℝ} (hy : 0 < y) :
    Measurable fun p : ℝ × Ω => fwdMapInv (drive κ B p.2) (max p.1 0) (y * Complex.I) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ) (ω : Ω) => fwdMapInv (drive κ B ω) (max t 0) (y * Complex.I)) (fun ω => ?_) fun t => ?_
  · exact continuous_comp_max_zero (f := fun t => fwdMapInv (drive κ B ω) t (y * Complex.I))
      (continuousOn_Ici_of_Icc fun N hN =>
        continuousOn_fwdMapInv_mul_I (drive_continuous (hc ω)) (drive_zero (h0 ω)) hy hN)
  · exact measurable_fwdMapInv_drive hBm hc h0 κ (le_max_right _ _) (dyI hy)

theorem measurable_deriv_inv (hBm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) (κ : ℝ) {y : ℝ} (hy : 0 < y) :
    Measurable fun p : ℝ × Ω => deriv (fwdMapInv (drive κ B p.2) (max p.1 0)) (y * Complex.I) := by
  let h : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hq : ∀ n, Measurable fun p : ℝ × Ω =>
      (h n)⁻¹ • (fwdMapInv (drive κ B p.2) (max p.1 0) (y * Complex.I + h n) -
        fwdMapInv (drive κ B p.2) (max p.1 0) (y * Complex.I)) := by
    intro n
    have e : (y : ℂ) * Complex.I + h n = ((y + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      simp only [h]; push_cast; ring
    rw [e]
    exact ((measurable_inv hBm hc h0 κ (by positivity)).sub (measurable_inv hBm hc h0 κ hy)).const_smul
      ((h n)⁻¹ : ℂ)
  have hs : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      mem_compl_singleton_iff.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero)⟩
    have := ((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I
    rw [Complex.ofReal_zero, zero_mul] at this
    exact this
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 fun p => ?_)
  have hd := (differentiableAt_fwdMapInv (drive_continuous (κ := κ) (hc p.2)) (drive_zero (h0 p.2))
    (le_max_right p.1 0) (dyI hy)).hasDerivAt
  exact hd.tendsto_slope_zero.comp hs

theorem measurableSet_bad (hBm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) (κ : ℝ) :
    MeasurableSet {p : ℝ × Ω | ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ (drive κ B p.2) m n (max p.1 0)} := by
  have h1 : ∀ m n : ℕ, MeasurableSet {p : ℝ × Ω | ¬ Bad κ (drive κ B p.2) m n (max p.1 0)} := by
    intro m n
    refine MeasurableSet.compl ?_
    exact (measurableSet_le measurable_const
      (Complex.measurable_im.comp (measurable_inv hBm hc h0 κ (dy_pos n)))).inter
      (measurableSet_lt measurable_const (measurable_deriv_inv hBm hc h0 κ (dy_pos n)).norm)
  have h2 : {p : ℝ × Ω | ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ (drive κ B p.2) m n (max p.1 0)} =
      ⋂ m : ℕ, ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, {p : ℝ × Ω | ¬ Bad κ (drive κ B p.2) m n (max p.1 0)} := by
    ext p
    simp only [mem_ofPred_eq, eventually_atTop, mem_iInter, mem_iUnion]
  rw [h2]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => h1 m n

end Meas

/-- **Area zero of the tips of almost all times**, for every `κ > 0`. -/
theorem ae_tipNull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, TipNull (drive κ B ω) := by
  obtain ⟨G, hGm, hGc, hG0, hGbr, hGe⟩ := exists_good_version0 hB
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ t : ℝ, ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ (drive κ G ω) m n (max t 0) :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
      (p := fun t ω => ∀ m : ℕ, ∀ᶠ n in atTop, ¬ Bad κ (drive κ G ω) m n (max t 0))
      (measurableSet_bad hGm hGc hG0 κ)).1
      (Eventually.of_forall fun t => ae_not_bad hGbr hGc hG0 hκ (le_max_right t 0))
  have h2 : ∀ᵐ ω ∂P, ∀ a : ℚ, (a : ℝ) < 1 / 2 → ∀ N : ℝ≥0, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ N → ∀ s : ℝ≥0,
      0 < s → s ≤ 1 / 2 → |G (t + s) ω - G t ω| ≤ C * (s : ℝ) ^ (a : ℝ) := by
    rw [ae_all_iff]
    intro a
    by_cases ha : (a : ℝ) < 1 / 2
    · filter_upwards [bm_holder hGbr ha] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h ha
  filter_upwards [h1, h2, InteractingSLE.ae_isGeneratingTrace_sleTrace hGbr hκ, hGe] with ω hb hh hg he
  have hdr : drive κ B ω = drive κ G ω := funext fun t => by simp only [drive, he]
  rw [hdr]
  have hW : Continuous (drive κ G ω) := drive_continuous (hGc ω)
  have hW0 : drive κ G ω 0 = 0 := drive_zero (hG0 ω)
  refine tipNull_of hW hW0 (eps_pos hκ) (fun N a ha => ?_) ?_
  · obtain ⟨q, haq, hq⟩ := exists_rat_btwn ha
    obtain ⟨C, hC⟩ := hh q hq N
    refine ⟨√κ * |C|, by positivity, fun t s ht htN hs hs2 => ?_⟩
    refine (drive_holder_of (κ := κ) (N := N) hC t s ht htN hs hs2).trans ?_
    have : s ^ (q : ℝ) ≤ s ^ a := Real.rpow_le_rpow_of_exponent_ge hs (by linarith) haq.le
    gcongr
  · have hnull := hg.1.volume_setOf_notMem_H
      ((continuous_const.mul (hGc ω)).continuousOn) (by simp [hG0 ω])
    have hn : ∀ᵐ t : ℝ, ¬ (0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < ⊤ ∧ sleTrace κ G ω (t.toNNReal : ℝ≥0) ∉ H) := by
      rw [ae_iff]; simpa only [not_not] using hnull
    filter_upwards [hb, hn] with t hbt hnt ht
    have hH : trace (drive κ G ω) t ∈ H := by
      by_contra h
      exact hnt ⟨ht.le, ENNReal.coe_lt_top, by rwa [Real.coe_toNNReal _ ht.le]⟩
    refine ⟨hH, exists_flat hW hW0 ht.le hκ ?_ ?_ hH⟩
    · rwa [max_eq_left ht.le] at hbt
    · have := hg.2.2.1 t.toNNReal
      rwa [Real.coe_toNNReal _ ht.le] at this

/-- **The step holds.** -/
theorem tipStep : TipStep.{u} := fun _ hκ _ _ _ _ _ hB => ae_tipNull hB (by linarith)

end IGBlueprint.Lib.N71_2Fin
