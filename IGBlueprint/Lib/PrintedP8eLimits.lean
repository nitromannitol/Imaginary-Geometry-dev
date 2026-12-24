import IGBlueprint.Lib.PrintedP8eOdd
import IGBlueprint.Lib.N43_3FinRsmLin

/-!
# The boundary values at the real points

If `M` is the mean of the field given an observation, off a closed set, then at a real point off the
set and off the changes it tends to the boundary value: the difference with the mean without
observation is odd across the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Announced InteractingSLE QuantumZipper
open IGBlueprint.Lib.N29_8Fin (odd_of odd_lim)
open IGBlueprint.Lib.N29_8Fib (shift_chart)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type} [MeasurableSpace S] {h : Ω → HField} {b : Steps}

/-- The field without observation. -/
theorem free_green (hb : b.valid) (hlaw : HasLawOn P h b.law) :
    GreenGiven P ⊥ (fun ω => h ω - regular hWin b.mean) (fun _ => 0) (points ∘ fun _ => hWin) := by
  refine ⟨aemeasurable_const, fun C _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : HField) ∈ C
    · exact ⟨univ, @MeasurableSet.univ Ω ⊥, Eventually.of_forall fun _ => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω ⊥, Eventually.of_forall fun _ => by simp [h0]⟩
  have := Lib.N43_3Fin.prob_steps hb
  have hc := (Lib.N43_3Fin.Rsm.center hb).2.2 φ
  rw [condExp_bot] at hc
  obtain ⟨g₀, hg₀⟩ := hc.exists
  have hg : ∫ g, cis ((id g - regular hWin b.mean : HField) φ) ∂b.law =
      charGaussian 0 (greenCov H φ φ) := hg₀
  have hcis : Measurable cis := by unfold cis; fun_prop
  have hφm : Measurable fun g : HField => cis ((g - regular hWin b.mean : HField) φ) :=
    hcis.comp ((LQGMetric.measurable_distOn_apply φ).sub measurable_const)
  have h5 : ∫ ω, cis ((h ω - regular hWin b.mean : HField) φ) ∂P =
      ∫ g, cis ((g - regular hWin b.mean : HField) φ) ∂b.law := by
    rw [← hlaw.2, integral_map hlaw.1 hφm.aestronglyMeasurable]
  rw [condExp_bot]
  refine Eventually.of_forall fun _ => ?_
  rw [h5]
  exact hg

/-- **The boundary values of a mean off a closed set.** -/
theorem line_limits (hb : b.valid) (hm : Measurable h) (hlaw : HasLawOn P h b.law) {V : Ω → S}
    {M : Ω → HField} (hM : Measurable M) {K : Ω → Set ℂ} (hKc : ∀ ω, IsClosed (K ω))
    (hG : GreenGiven P (readSigma P V) h M (fun ω => H \ K ω))
    (hH : ∀ᵐ ω ∂P, HarmonicDist (M ω) (H \ K ω)) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, (y : ℂ) ∉ K ω → y ∉ b.changes →
      Tendsto (hvalue (M ω)) (𝓝[H \ K ω] (y : ℂ)) (𝓝 (b.value y)) := by
  have hle0 : readSigma P V ≤ mΩ := MeasurableSpace.generateFrom_le fun _ hA => hA.1
  set m := b.mean with hmm
  have hmh : Harmonic QuantumZipper.H m := (Lib.N25_6Fin.mean_spec hb).1
  let B : Ω → Window := fun ω => ⟨H \ K ω, QuantumZipper.isOpen_H.sdiff (hKc ω)⟩
  have hle : ∀ x, ∀ v ∈ points (B x), v ∈ QuantumZipper.H := fun x v hv => hv.1
  have hgr : GreenGiven P (readSigma P V) (fun ω => h ω - M ω) (fun _ => 0)
      (fun ω => H \ K ω) :=
    centred_green hm hM hG.2.1 (D := fun ω => H \ K ω) (Eventually.of_forall fun _ => rfl) hG.2.2
  have hd : ∀ᵐ x ∂P, HarmonicDist ((h x - regular hWin m) - (h x - M x)) (points (B x)) ∧
      ∀ v ∈ points (B x), hvalue ((h x - regular hWin m) - (h x - M x)) v =
        hvalue (M x) v - m v := by
    filter_upwards [hH] with x hx
    have hv0 := Lib.N30_2Fin.HD.value (U := hWin) (B x).isOpen (hle x) hx
    have h1 : (h x - regular hWin m) - (h x - M x) = M x - regular hWin m := by abel
    have h2 : Harmonic (points (B x)) m := fun z hz => hmh z (hle x z hz)
    have h3 : Represents (regular hWin m) (points (B x)) m := fun ψ _ =>
      Lib.N25_2.regular_apply (Lib.N43_3Fin.mean_loc hb) ψ
    rw [h1]
    refine ⟨⟨fun z => hvalue (M x) z - m z, fun z hz => (hv0.1 z hz).sub (h2 z hz),
      fun ψ hψ => ?_⟩, fun v hv =>
        Lib.N27_3K1.hvalue_sub (U := hWin) (B x).isOpen (hle x) hv0.1 h2 hv0.2 h3 hv⟩
    show M x ψ - regular hWin m ψ = _
    rw [hv0.2 ψ hψ, h3 ψ hψ, ← integral_sub]
    · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
    · exact Lib.N26_1Fin.integrable_mul_test ψ fun z hz => (hv0.1 z (hψ hz)).1.continuousAt
    · exact Lib.N26_1Fin.integrable_mul_test ψ fun z hz => (h2 z (hψ hz)).1.continuousAt
  have hodd : ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) → ∀ᵐ x ∂P,
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((h x - regular hWin m) - (h x - M x)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := fun q hq =>
    odd_of (G₁ := ⊥) (G := readSigma P V) (P := P) (D₁ := fun x => h x - regular hWin m)
      (D := fun x => h x - M x) (A := fun _ => hWin) (B := B)
      (f := fun _ w => ((q.1 : ℝ) : ℂ) + w) (r := (q.2 : ℝ))
      ⟨bot_le, hle0, ae_of_all _ fun x => ⟨hle x, le_rfl⟩, free_green hb hlaw, hgr,
        hd.mono fun x hx => hx.1,
        ⟨aemeasurable_const, fun A hA => ⟨(fun _ => fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) ⁻¹' A,
          @measurable_const _ _ _ ⊥ _ A hA, ae_of_all _ fun x => Iff.rfl⟩⟩,
        ae_of_all _ fun _ => shift_chart _ hq⟩
  have hall : ∀ᵐ x ∂P, ∀ q : ℚ × ℚ, 0 < (q.2 : ℝ) →
      MapsTo (fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) (halfDisk (q.2 : ℝ)) (points (B x)) →
      ∀ u ∈ Ioo 0 (q.2 : ℝ), oddAcross u (hvalue ((h x - regular hWin m) - (h x - M x)) ∘
        fun w : ℂ => ((q.1 : ℝ) : ℂ) + w) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : 0 < (q.2 : ℝ)
    · filter_upwards [hodd q hq] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall, hd] with x h1 h2 u hu huc
  obtain ⟨ρ, hρ, hsub0⟩ := Metric.isOpen_iff.1 (hKc x).isOpen_compl _ hu
  have hsub : QuantumZipper.H ∩ ball (u : ℂ) ρ ⊆ points (B x) := fun w hw => ⟨hw.1, hsub0 hw.2⟩
  obtain ⟨x₀, hx₀⟩ := exists_rat_btwn (show u < u + ρ / 4 by linarith)
  obtain ⟨r, hr⟩ := exists_rat_btwn (show ρ / 4 < ρ / 2 by linarith)
  have hr0 : 0 < (r : ℝ) := by linarith [hr.1]
  have hux : |u - x₀| < ρ / 4 := by rw [abs_lt]; constructor <;> linarith [hx₀.1, hx₀.2]
  have hmaps : MapsTo (fun w : ℂ => (((x₀ : ℝ)) : ℂ) + w) (halfDisk (r : ℝ)) (points (B x)) :=
    fun w hw => by
    refine hsub ⟨(shift_chart (x₀ : ℝ) hr0).2.2.2.1 hw, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have h3 : ((x₀ : ℝ) : ℂ) + w - u = w - ((u - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [h3]
    have h4 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have h5 : ‖((u - x₀ : ℝ) : ℂ)‖ = |u - x₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [norm_sub_le w ((u - x₀ : ℝ) : ℂ), hr.2]
  have h3 := odd_lim (h1 (x₀, r) hr0 hmaps ((|u - x₀| + r) / 2)
    ⟨by positivity, by simp only; linarith [hr.1]⟩) (x := u - x₀) (by linarith [hr.1])
  have h4 : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝[QuantumZipper.H] (u : ℂ))
      (𝓝[QuantumZipper.H] ((u - x₀ : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℂ => y - ((x₀ : ℝ) : ℂ)) (𝓝 (u : ℂ))
          (𝓝 ((u : ℂ) - ((x₀ : ℝ) : ℂ))) := (continuous_id.sub continuous_const).tendsto _
      rw [Complex.ofReal_sub]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have : 0 < y.im := hy
      show 0 < (y - ((x₀ : ℝ) : ℂ)).im
      simpa using this
  have h6 : Tendsto (fun v => hvalue (M x) v - m v) (𝓝[QuantumZipper.H] (u : ℂ)) (𝓝 0) := by
    refine (h3.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)]
      with y hy hy2
    simp only [Function.comp_apply, add_sub_cancel]
    exact h2.2 y (hsub ⟨hy, hy2⟩)
  have h7 := h6.add ((Lib.N25_6Fin.mean_spec hb).2.2 u huc)
  rw [zero_add] at h7
  have h8 : 𝓝[H \ K x] (u : ℂ) ≤ 𝓝[QuantumZipper.H] (u : ℂ) := nhdsWithin_mono _ sdiff_subset
  refine (h7.mono_left h8).congr fun v => ?_
  show hvalue (M x) v - m v + m v = _
  ring

end IGBlueprint.PrintedIV.Segment
