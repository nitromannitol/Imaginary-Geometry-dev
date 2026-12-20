import IGBlueprint.Lib.N29_1StationaryAe
import IGBlueprint.Lib.OnGood

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

/-- A continuous-path family specified by measurable evaluations has a jointly
measurable continuous modification when continuity holds almost surely. -/
theorem exists_continuous_joint_modification {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {b : Ω → ℝ → ℂ} (hb : ∀ᵐ y ∂μ, Continuous (b y)) (hbm : ∀ t : ℝ, Measurable fun y => b y t) :
    ∃ B : Ω → ℝ → ℂ, (∀ y, Continuous (B y)) ∧ Measurable (Function.uncurry B) ∧ B =ᵐ[μ] b := by
  classical
  obtain ⟨G,hG,hGae,hGc⟩ := OnGood.exists_good hb
  let B := fun y : Ω => if y ∈ G then b y else fun _ : ℝ => (0 : ℂ)
  have hB (y : Ω) : Continuous (B y) := by
    by_cases hy : y ∈ G
    · simpa [B,hy] using hGc y hy
    · simp [B,hy,continuous_const]
  have hBm (t : ℝ) : Measurable (fun y => B y t) := by
    have hm : Measurable (G.piecewise (fun y => b y t) (fun _ => (0 : ℂ))) :=
      Measurable.piecewise hG (hbm t) measurable_const
    convert hm using 1
    funext y
    by_cases hy : y ∈ G <;> simp [B,Set.piecewise,hy]
  have hm : Measurable (Function.uncurry fun (t : ℝ) (y : Ω) => B y t) :=
    measurable_uncurry_of_continuous_of_measurable hB hBm
  exact ⟨B,hB,hm.comp measurable_swap,hGae.mono fun y hy => by simp [B,hy]⟩

/-- Pointwise measurable evaluations suffice for the conull stationary argument. -/
theorem ae_oneSided_of_stationary_ae_eval {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {f b : Ω → ℝ → ℂ}
    (hf : ∀ᵐ ω ∂μ, ProperLine (f ω)) (hb : ∀ᵐ ω ∂μ, Continuous (b ω))
    (harc : ∀ᵐ ω ∂μ, ∀ u v, u < v → ¬ b ω '' Icc u v ⊆ range (f ω))
    (hfm : ∀ q : ℚ, Measurable fun ω => f ω q) (hbm : ∀ t : ℝ, Measurable fun ω => b ω t)
    (hdir : (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (downSet (f ω)) (upSet (f ω)) t) ∨
      (∀ᵐ ω ∂μ, ∀ t, b ω t ∈ range (f ω) → ¬ Switches (b ω) (upSet (f ω)) (downSet (f ω)) t))
    {d : ℝ} (hd : d ≠ 0)
    (htrans : ∀ᵐ ω ∂μ, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z + w) '' range (f ω) ∧ ∀ s, b (T ω) s = b ω (s + c) + w) :
    ∀ᵐ ω ∂μ, range (b ω) ⊆ closure (upSet (f ω)) ∨ range (b ω) ⊆ closure (downSet (f ω)) := by
  obtain ⟨B,hBc,hBm,hEq⟩ := exists_continuous_joint_modification hb hbm
  have hET : ∀ᵐ ω ∂μ, B (T ω) = b (T ω) := by
    apply ae_of_ae_map hT.measurable.aemeasurable (p := fun ω => B ω = b ω)
    rwa [hT.map_eq]
  have hA : ∀ᵐ ω ∂μ, ∀ u v, u < v → ¬ B ω '' Icc u v ⊆ range (f ω) := by
    filter_upwards [hEq,harc] with ω he ha
    simpa [he] using ha
  have hD : (∀ᵐ ω ∂μ, ∀ t, B ω t ∈ range (f ω) → ¬ Switches (B ω) (downSet (f ω)) (upSet (f ω)) t) ∨
      (∀ᵐ ω ∂μ, ∀ t, B ω t ∈ range (f ω) → ¬ Switches (B ω) (upSet (f ω)) (downSet (f ω)) t) := by
    rcases hdir with h | h
    · left; filter_upwards [hEq,h] with ω he hd; simpa [he] using hd
    · right; filter_upwards [hEq,h] with ω he hd; simpa [he] using hd
  have htr : ∀ᵐ ω ∂μ, ∃ (w : ℂ) (c : ℝ), w.re = d ∧
      range (f (T ω)) = (fun z => z+w) '' range (f ω) ∧ ∀ s, B (T ω) s = B ω (s+c)+w := by
    filter_upwards [hEq,hET,htrans] with ω he heT ht
    simpa [he,heT] using ht
  have h := ae_oneSided_of_stationary_ae hT hf (Eventually.of_forall hBc) hA hfm hBm hD hd htr
  filter_upwards [hEq,h] with ω he hω
  simpa [he] using hω

end IGBlueprint.Lib.N29_1
