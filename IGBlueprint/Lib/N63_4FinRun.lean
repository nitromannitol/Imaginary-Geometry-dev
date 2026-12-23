import IGBlueprint.Lib.N38_3FinLowRun

/-!
# Node 63.4: a chord with one weight on each side, and its restarts

The same as `N38_3FinLowRun`, with a weight `σ < k/2 - 2` at `0⁺` in place of the weight zero, and for every variance `k > 0`.

* `exists_run`: the chord with the weights `ρ` at `0⁻` and `σ` at `0⁺` on a standard Borel space, together with its stage.
* `ae_copies`: after every zero of the gap to the right mark the evolution follows a copy of the chord with the weight `σ` alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu
open IGBlueprint.Lib.N38_3Fin (Pure ae_pth ae_right)

/-- **The chord** with the image of `0⁺`, on a standard Borel space. -/
theorem exists_run {K ρ σ : ℝ} (hK : 0 < K) (hρ : -2 < ρ) (hσ : -2 < σ) (hσK : σ < K/2 - 2) :
    ∃ (e : Experiment) (𝓖 : Filtration ℝ≥0 e.sigma) (W V : ℝ≥0 → e.space → ℝ) (VL : Fin 1 → ℝ≥0 → e.space → ℝ)
      (B : ℝ≥0 → e.space → ℝ) (X : e.space → Stage),
      StandardBorelSpace e.space ∧ IsProbabilityMeasure e.law ∧
      Lf K σ (fun _ : Fin 1 => (0 : ℝ)) (fun _ => ρ) e.law 𝓖 W V VL B ∧
      Measurable X ∧ e.law.map X = stageLaw K (.adjacent ρ σ) ∧
      ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt ∧ (∀ t, (X ω).W t = W t ω) ∧
        ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (wr W ω) x t := by
  have hl : (Word.adjacent ρ σ).legal := ExtWangWuLevel.legal_adjacent hρ hσ
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := exists_std_run hK hl.1
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hfr⟩ := id hRun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hK hl
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hE2 : IsIntegratedSLEEvolution K LP.twoSeedXL LP.twoSeedXR (fun _ => ρ) (fun _ => σ)
      e.law F (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left (Word.adjacent ρ σ) i t)
      (fun i t ω => (X ω).toDrive.right (Word.adjacent ρ σ) i t) B
      (Drive.life ∘ Stage.toDrive ∘ X) := by
    have hE' := hE
    rw [N6_3.ρL_adjacent, N6_3.ρR_adjacent] at hE'
    rw [N6_3.xL_adjacent, N6_3.xR_adjacent] at hE'
    exact hE'
  have hE' : IsIntegratedSLEEvolution K (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => ρ)
      (fun _ => σ) e.law F (fun t ω => (X ω).W t) (fun (i : Fin 1) t ω => (X ω).V .left i t)
      (fun (i : Fin 1) t ω => (X ω).V .right i t) B (Drive.life ∘ Stage.toDrive ∘ X) := hE2
  have hge := N6_2Germ.ae_swalGerm_twoSeed hK hρ hσ hσK hE2
  have hall : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (Word.adjacent ρ σ) ∧
      ∀ t, (X ω).W t ≤ (X ω).V .right 0 t := by
    filter_upwards [hgood, hfr, hE'.2.2.2.2] with ω h1 h2 h3
    refine ⟨h1, h2.1, fun t => ?_⟩
    have h4 : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := h1.2.1
    rw [h4] at h3
    exact h3.2.2.2.2.2.2.2.2.1 t ENNReal.coe_lt_top 0
  obtain ⟨N₀, hN₀, hN₀m, hN₀0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hall' : ∀ ω, ω ∉ N₀ → X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (Word.adjacent ρ σ) ∧
      ∀ t, (X ω).W t ≤ (X ω).V .right 0 t := fun ω hω => by
    by_contra hc
    exact hω (hN₀ hc)
  have hN₀ae : ∀ᵐ ω ∂e.law, ω ∉ N₀ := measure_eq_zero_iff_ae_notMem.1 hN₀0
  classical
  have hWm : ∀ t, Measurable fun ω => (X ω).W t := fun t => (measurable_pi_iff.1 N1_1.stage_meas.1 t).comp hXm
  have hVm : ∀ s i t, Measurable fun ω => (X ω).V s i t := fun s i t =>
    (measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1 N1_1.stage_meas.2.1 s) i) t).comp hXm
  set W : ℝ≥0 → e.space → ℝ := fun t ω => if ω ∈ N₀ then 0 else (X ω).W t with hW
  set V : ℝ≥0 → e.space → ℝ := fun t ω => if ω ∈ N₀ then 0 else (X ω).V .right 0 t with hV
  set VL : Fin 1 → ℝ≥0 → e.space → ℝ := fun i t ω => if ω ∈ N₀ then 0 else (X ω).V .left i t with hVL
  refine ⟨e, InteractingSLE.usualAugmentation F e.law, W, V, VL, B, X, hstd, hP,
    ⟨hK, hσ, ?_, fun ω => ?_, fun ω => ?_, fun i ω => ?_, fun _ => le_rfl, fun t ω => ?_⟩, hXm, hlaw, ?_⟩
  · refine Sec2.T24Bridge.isIntegratedSLEEvolution_congr_ae_usualAugmentation hE'
      (fun t => Measurable.ite hN₀m measurable_const (hWm t)) (fun i t => Measurable.ite hN₀m measurable_const (hVm _ _ t))
      (fun i t => Measurable.ite hN₀m measurable_const (hVm _ _ t)) measurable_const ?_
    filter_upwards [hN₀ae] with ω hω
    refine ⟨(hall' ω hω).1.2.1.symm, fun t => by simp [hW, hω], fun i t => by simp [hVL, hω], fun i t => ?_⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [hV, hω]
  · by_cases hω : ω ∈ N₀
    · simp only [hW, hω, ↓reduceIte]; exact continuous_const
    · simp only [hW, hω, ↓reduceIte]; exact (hall' ω hω).2.1.1
  · by_cases hω : ω ∈ N₀
    · simp only [hV, hω, ↓reduceIte]; exact continuous_const
    · simp only [hV, hω, ↓reduceIte]; exact (hall' ω hω).2.1.2.1 _ _
  · by_cases hω : ω ∈ N₀
    · simp only [hVL, hω, ↓reduceIte]; exact continuous_const
    · simp only [hVL, hω, ↓reduceIte]; exact (hall' ω hω).2.1.2.1 _ _
  · by_cases hω : ω ∈ N₀
    · simp [hV, hW, hω]
    · simp only [hV, hW, hω, ↓reduceIte]; exact (hall' ω hω).2.2 t
  · filter_upwards [hN₀ae, hge] with ω hω h1
    have h2 : ∀ t, (X ω).W t = W t ω := fun t => by simp only [hW, hω, ↓reduceIte]
    refine ⟨(hall' ω hω).1, h2, fun t ht => ?_⟩
    obtain ⟨x, hx, h3⟩ := h1 t ht
    refine ⟨x, hx, fun h => h3 (N2_6.isForwardSol_of_alive ?_)⟩
    have e1 : (fun s : ℝ => (X ω).W s.toNNReal) = wr W ω := funext fun s => h2 _
    rw [e1]; exact h

section

variable {K σ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- A chord of weight `σ` with the property `p` which swallows points at once. -/
def Cop (K σ : ℝ) (p : (ℝ → ℝ) → Prop) (f : CPath) : Prop :=
  p (cDr K σ f) ∧ Continuous (cDr K σ f) ∧ ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (cDr K σ f) x t

theorem ae_cop (hK : 0 < K) (hσ : -2 < σ) (hσK : σ < avoid K) {p : (ℝ → ℝ) → Prop} (hp : Pure K σ p) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) : ∀ᵐ f ∂μ, Cop K σ p f := by
  filter_upwards [hp μ hμ, ae_pth hK hσ hμ, ae_right hK hσ hσK hμ] with f h1 h2 h3
  exact ⟨h1, h2.2.2.choose_spec.wc, h3.2⟩

/-- **The restarts.** After every zero of the gap the evolution follows a copy of the chord of weight `σ`. -/
theorem ae_copies (h : Lf K σ xL ρL P 𝓖 W V VL B) (hσK : σ < avoid K) {p : (ℝ → ℝ) → Prop} (hp : Pure K σ p)
    {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ × ℕ, ∃ f, Cop K σ p f ∧
      (V (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω = W (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω →
        Fol K σ W VL (zt W V (denseSeq ℝ≥0 j.1) 1 ω) 1 (1 / ((j.2 : ℝ) + 1)) f ω) := by
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  have := ExtYuOne.bm_prob hμ
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨f₀, hf₀⟩ := (ae_cop h.hκ h.hρ hσK hp hμ).exists
  set ε := denseSeq ℝ≥0 j.1
  by_cases h0 : P {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact ⟨f₀, hf₀, fun h1 => absurd h1 hω⟩
  · obtain ⟨Q, β, -, -, h3, h4, h5, -, h7⟩ := h.exists_pure ε 1 1 (δ := 1 / ((j.2 : ℝ) + 1)) (by positivity) h0
    have h8 : ∀ᵐ ω ∂Q, Cop K σ p (β ω) := ae_of_ae_map h4.aemeasurable (ae_cop h.hκ h.hρ hσK hp h5)
    have hA : MeasurableSet {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} := by
      have hT := h.zt_st ε 1
      have m := ((meas_at (adapted_of_top (h.ev.2.2.2.1 0)) h.Vc hT).sub
        (meas_at (adapted_of_top h.ev.2.1) h.Wc hT)) (measurableSet_singleton (0 : ℝ))
      refine hT.measurableSpace_le _ ?_
      convert m using 1
      ext ω
      simp [sub_eq_zero]
    have h9' : ∀ᵐ ω ∂P[|{ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω}], Cop K σ p (β ω) := h3.ae_le h8
    have h9 := ae_of_ae_cond hA (h9'.mono fun ω h10 _ => h10)
    filter_upwards [h7, h9] with ω h10 h11
    by_cases h12 : V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω
    · exact ⟨β ω, h11 h12, fun _ => h10 h12⟩
    · exact ⟨f₀, hf₀, fun h1 => absurd h1 h12⟩

end

end IGBlueprint.Lib.N63_4Fin
