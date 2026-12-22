import IGBlueprint.Lib.N73_1FinCmp
import IGBlueprint.Lib.N73_1FinSym

/-! # Node 73.1: changing parameters on a finite interval

The switched laws are built by continuing a stationary ray at time `-n` with a
stationary ray of the second parameters which has the same state, and again at
time `n` with a ray of the first parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel

theorem curveTopology_eq : curveTopology = (UniformSpace.toTopologicalSpace : TopologicalSpace Curve) :=
  topology_eq_generateFrom.symm

attribute [-instance] curveTopology

/-- Compact sets for the metric are compact for the topology of the statement. -/
theorem curveTightOn_of {H : ℕ → Measure Curve} {A : Set Curve}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ B ⊆ A, IsCompact B ∧ MeasurableSet B ∧ ∀ n, H n Bᶜ ≤ ε) : curveTightOn H A := by
  intro ε hε
  obtain ⟨B, hBA, hB, hBm, hHB⟩ := h ε hε
  refine ⟨B, hBA, ?_, hBm, hHB⟩
  rw [curveTopology_eq]
  exact hB

theorem lintegral_eq_ofReal {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ≥0∞} (hg : Continuous g) (hg1 : ∀ x, g x ≤ 1) :
    ∫⁻ x, g x ∂μ = ENNReal.ofReal (∫ x, (g x).toReal ∂μ) := by
  have hfin : ∀ᵐ x ∂μ, g x < ⊤ := ae_of_all _ fun x => (hg1 x).trans_lt ENNReal.one_lt_top
  rw [integral_toReal hg.measurable.aemeasurable hfin, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hg1).trans ?_)
  simp

/-- Weak limits in the sense of the statement converge on extended tests. -/
theorem lintegral_tendsto {H : ℕ → Measure Curve} {ν : Measure Curve} (hH : ∀ n, IsProbabilityMeasure (H n))
    (hR : curveWeakLimit H ν) {g : Curve → ℝ≥0∞} (hg : Continuous g) (hg1 : ∀ x, g x ≤ 1) :
    Tendsto (fun n => ∫⁻ x, g x ∂H n) atTop (𝓝 (∫⁻ x, g x ∂ν)) := by
  obtain ⟨hRp, hlim⟩ := hR
  have hgr : Continuous fun x => (g x).toReal := continuous_iff_continuousAt.2 fun x =>
    (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 x))).comp hg.continuousAt
  have h := hlim (fun x => (g x).toReal) (by rw [curveTopology_eq]; exact hgr) ⟨1, fun c => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 c)⟩
  rw [lintegral_eq_ofReal hg hg1]
  simp only [fun n => lintegral_eq_ofReal (μ := H n) hg hg1]
  exact ENNReal.tendsto_ofReal h

variable {q ρ₀ μ₀ ρ₁ μ₁ : ℝ} {K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay}

namespace Data
variable (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁) (hq4 : q < 4) (hb : avoid q ≤ ρ₀ ↔ avoid q ≤ ρ₁)
include D hq4 hb

theorem sw_good (n : ℕ) : ∀ᵐ r ∂sw q ρ₀ μ₀ K₁ K₀ n, Good (avoid q ≤ ρ₀) r := by
  have hg := (D.ae_trip hq4 hb n).mono fun x hx => hx.2.2.2.1
  letI := D.one_prob (-(n : ℝ)); letI := D.m₀
  exact ae_map_ray (D.two_std n) (D.aemeasurable_ray2 n)
    ((D.swit_two n).ae_join.mono fun x h => ⟨N20_0.continuous_of_generated h.1, h.2⟩) hg

/-- The rescaled traces are the traces seen from other times. -/
theorem sw_path (n : ℕ) (s : ℝ) : ((sw q ρ₀ μ₀ K₁ K₀ n).map PlaneRay.path).map (sc s) =
    (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => ((ray2 n x).viewedAt (-s)).path := by
  have hr := D.aemeasurable_ray2 n
  have hm : Measurable (sc s ∘ N24_5.pathM) := (continuous_sc s).measurable.comp N24_5.measurable_pathM
  rw [map_path (D.sw_good hq4 hb n), Measure.map_map (continuous_sc s).measurable N24_5.measurable_pathM]
  unfold sw
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hr]
  refine Measure.map_congr ?_
  filter_upwards [D.ae_trip hq4 hb n] with x hx
  simp only [Function.comp_apply]
  rw [hx.2.2.2.1.path_view, neg_neg, path_eq_M hx.2.2.2.1]

theorem sw_path₀ (n : ℕ) : (sw q ρ₀ μ₀ K₁ K₀ n).map PlaneRay.path =
    (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => (ray2 n x).path := by
  have hr := D.aemeasurable_ray2 n
  rw [map_path (D.sw_good hq4 hb n)]
  unfold sw
  rw [AEMeasurable.map_map_of_aemeasurable N24_5.measurable_pathM.aemeasurable hr]
  refine Measure.map_congr ?_
  filter_upwards [D.ae_trip hq4 hb n] with x hx
  simp only [Function.comp_apply]
  rw [path_eq_M hx.2.2.2.1]

theorem view_tight (n : ℕ) (s : ℝ) : TightIn
    ((two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => ((ray2 n x).viewedAt s).path) (carrier (avoid q ≤ ρ₀)) := by
  haveI := D.two_prob n
  have hg := D.good_view hq4 hb n s
  have hr := (N24_5.measurable_viewedAt s).comp_aemeasurable (D.aemeasurable_ray2 n)
  have hm : AEMeasurable (fun x => ((ray2 n x).viewedAt s).path) (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) :=
    (N24_5.measurable_pathM.comp_aemeasurable hr).congr (hg.mono fun x h => (path_eq_M h).symm)
  haveI := prob_map hm
  haveI : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  refine tightIn_of_ae (measurableSet_carrier _) ?_
  exact (ae_map_iff hm (measurableSet_carrier _)).2 (hg.mono fun _ h => h.path_mem)

end Data

theorem TightIn.mono {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {A B : Set X}
    (h : TightIn μ A) (hAB : A ⊆ B) : TightIn μ B := fun ε hε => by
  obtain ⟨L, hL, h1, h2⟩ := h ε hε
  exact ⟨L, hL.trans hAB, h1, h2⟩

theorem carrier_eq (b : Prop) : carrier b = if b then properCurves ∩ {c | c.Simple} else properCurves := by
  split_ifs with hb
  · ext c; simp [carrier, hb]
  · ext c; simp [carrier, hb]

theorem carrier_sub (b : Prop) : carrier b ⊆ properCurves := fun _ h => h.1

/-- **Node 73.1.** -/
theorem n73_1 (q ρ₀ μ₀ ρ₁ μ₁ : ℝ) (hq : 0 < q ∧ q < 4) (h₀ : -2 < ρ₀) (h₁ : -2 < ρ₁)
    (h : (avoid q ≤ ρ₀ ∧ avoid q ≤ ρ₁) ∨ (ρ₀ < avoid q ∧ ρ₁ < avoid q)) :
    ∃ P : ℕ → Measure PlaneRay, (∀ n, switchedPlaneLaw q ρ₀ μ₀ ρ₁ μ₁ n (P n)) ∧
      let H := fun n => (P n).map PlaneRay.path
      let A := if avoid q ≤ ρ₀ then properCurves ∩ {c | c.Simple} else properCurves
      curveTightOn H properCurves ∧
      (∀ (f : ℕ → ℕ) (R : Measure Curve), StrictMono f → curveWeakLimit (H ∘ f) R → R ≪ wpTrace q ρ₁ μ₁) ∧
      (∀ s : Bool, curveTightOn (fun n => (H n).map
        (fun c => c.map (dilation (Real.exp (if s then n else -(n : ℝ)))))) A) ∧
      ∀ Q : ℕ → Measure Curve, (∀ n, IsProbabilityMeasure (Q n) ∧ (Q n).map invertedReverse = Q n) →
        uniformlyL2 Q H → (wpTrace q ρ₁ μ₁).map invertedReverse = wpTrace q ρ₁ μ₁ := by
  have hb : avoid q ≤ ρ₀ ↔ avoid q ≤ ρ₁ := by
    rcases h with h | h
    · exact ⟨fun _ => h.2, fun _ => h.1⟩
    · exact ⟨fun h' => absurd h.1 (not_lt.2 h'), fun h' => absurd h.2 (not_lt.2 h')⟩
  obtain ⟨K₀, K₁, D⟩ := exists_data μ₀ μ₁ hq.1 h₀ h₁
  have hq4 := hq.2
  refine ⟨sw q ρ₀ μ₀ K₁ K₀, D.switched, ?_⟩
  intro H A
  haveI := D.p₁
  haveI := D.jl_prob
  haveI := D.symm.jl_prob
  haveI := wpTrace_prob (μ := μ₁) hq h₁
  have hH (n : ℕ) : H n = (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => (ray2 n x).path := D.sw_path₀ hq4 hb n
  have hHp (n : ℕ) : IsProbabilityMeasure (H n) := by
    haveI := (D.switched n).1
    exact prob_map (aemeasurable_path (D.sw_good hq4 hb n))
  have hmid : AsDom H (wpTrace q ρ₁ μ₁) := by
    have := D.asDom_mid hq4 hb
    rw [show H = _ from funext hH]
    exact this
  have hA : A = carrier (avoid q ≤ ρ₀) := (carrier_eq _).symm
  refine ⟨curveTightOn_of fun ε hε => ?_, fun f R hf hR => ?_, fun s => ?_, fun Q hQ hL => ?_⟩
  · refine hmid.tight ((tight_path (wp_ae_good hq h₁)).mono (carrier_sub _)) (fun n => ?_) hε
    haveI := (D.switched n).1
    exact (tight_path (D.sw_good hq4 hb n)).mono (carrier_sub _)
  · exact hmid.ac hf fun g hg hg1 => lintegral_tendsto (fun n => hHp (f n)) hR hg hg1
  · rw [hA]
    refine curveTightOn_of fun ε hε => ?_
    cases s with
    | true =>
      obtain ⟨B, h1, h2, h3, h4⟩ :=
        (D.asDom_out hq4 hb).tight (tight_path (D.jl_good hq4 hb)) (fun n => D.view_tight hq4 hb n _) hε
      refine ⟨B, h1, h2, h3, fun n => ?_⟩
      have e : (H n).map (fun c => c.map (dilation (Real.exp (if true = true then (n : ℝ) else -(n : ℝ))))) =
          (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => ((ray2 n x).viewedAt (-(n : ℝ))).path :=
        D.sw_path hq4 hb n n
      rw [e]
      exact h4 n
    | false =>
      have hT := tight_path (D.symm.jl_good hq4 hb.symm)
      rw [← propext hb] at hT
      obtain ⟨B, h1, h2, h3, h4⟩ := (D.asDom_in hq4 hb).tight hT (fun n => D.view_tight hq4 hb n _) hε
      refine ⟨B, h1, h2, h3, fun n => ?_⟩
      have e : (H n).map (fun c => c.map (dilation (Real.exp (if false = true then (n : ℝ) else -(n : ℝ))))) =
          (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => ((ray2 n x).viewedAt n).path := by
        have := D.sw_path hq4 hb n (-(n : ℝ))
        rw [neg_neg] at this
        exact this
      rw [e]
      exact h4 n
  · exact wpTrace_symm hq h₁ hmid hQ hL

end IGBlueprint.Lib.N73_1Fin
