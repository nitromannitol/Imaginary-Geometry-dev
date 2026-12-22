import IGBlueprint.Lib.ExtMillerWuCut
import IGBlueprint.Lib.ExtMillerWuBd
import IGBlueprint.Lib.N1_1Runs
import IGBlueprint.Lib.N5_2Ready
import InteractingSLE.Spec.Sec2.T24BrEvolution
import InteractingSLE.Spec.Sec7.Aux125Inputs

/-!
# Miller–Wu, intersection dimension: the chordal law as an evolution with good paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib

/-- The word with left marks `l` and weight `ρ` at `0⁺`. -/
abbrev wl (l : Marks) (ρ : ℝ) : Word := ⟨l, [(0, ρ)]⟩

/-- A run of a word on a standard Borel space. -/
theorem exists_std_run {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage), StandardBorelSpace e.space ∧ Runs k w e.law X ∧
      e.law.map X = stageLaw k w := by
  obtain ⟨π, hπ⟩ := Sec7.Aux125Inputs.exists_isEvoLaw hk w.ρL w.ρR hw
  have hE := Exist.Param12.isIntegratedSLEEvolution_canon hπ
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf (w := w) hk hE
  have hXm := StageLaw.measurable_driveOf (w := w) hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨Y, hYm, hYX, hl, hgen⟩ := N7_2Fin.stageLaw_eq hk hw hXm hEv hfrz
  have e := (funext hYX : Stage.toDrive ∘ Y = _)
  rw [← e] at hEv
  have hR : Runs k w (π : Measure _) Y := ⟨hYm, ⟨_, _, hEv⟩, by
    filter_upwards [hfrz, hgen] with ω h1 h2
    exact ⟨by rw [hYX]; exact h1, h2⟩⟩
  exact ⟨⟨_, _, (π : Measure _)⟩, Y, inferInstance, hR, hl.symm⟩

theorem exists_lf {k ρ : ℝ} (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₃ : ρ < k / 2 - 2) {l : Marks} (hl : (wl l ρ).legal) :
    ∃ (e : Experiment) (X : e.space → Stage) (𝓖 : Filtration ℝ≥0 e.sigma)
      (W V : ℝ≥0 → e.space → ℝ) (VL : Fin l.length → ℝ≥0 → e.space → ℝ) (B : ℝ≥0 → e.space → ℝ),
      StandardBorelSpace e.space ∧ IsProbabilityMeasure e.law ∧ Measurable X ∧
      e.law.map X = stageLaw k (wl l ρ) ∧
      Lf k ρ (wl l ρ).xL (wl l ρ).ρL e.law 𝓖 W V VL B ∧
      ∀ᵐ ω ∂e.law, (X ω) ∈ StrongMarkov.GoodSt ∧ (∀ t, W t ω = (X ω).W t) ∧
        ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ V t ω = W t ω := by
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := exists_std_run hk hl.1
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hfr⟩ := id hRun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hk hl
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hall : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (wl l ρ) ∧
      ∀ t, (X ω).W t ≤ (X ω).V .right 0 t := by
    filter_upwards [hgood, hfr, hE.2.2.2.2] with ω h1 h2 h3
    refine ⟨h1, h2.1, fun t => ?_⟩
    have h4 : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := h1.2.1
    rw [h4] at h3
    exact h3.2.2.2.2.2.2.2.2.1 t ENNReal.coe_lt_top 0
  obtain ⟨N₀, hN₀, hN₀m, hN₀0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hall' : ∀ ω, ω ∉ N₀ → X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (wl l ρ) ∧
      ∀ t, (X ω).W t ≤ (X ω).V .right 0 t := fun ω hω => by
    by_contra hc
    exact hω (hN₀ hc)
  have hN₀ae : ∀ᵐ ω ∂e.law, ω ∉ N₀ := measure_eq_zero_iff_ae_notMem.1 hN₀0
  classical
  have ex : (wl l ρ).xR = fun _ : Fin 1 => (0 : ℝ) := by
    funext i; have : i = 0 := Subsingleton.elim (α := Fin 1) _ _; subst this; rfl
  have er : (wl l ρ).ρR = fun _ : Fin 1 => ρ := by
    funext i; have : i = 0 := Subsingleton.elim (α := Fin 1) _ _; subst this; rfl
  have hE' : IsIntegratedSLEEvolution k (wl l ρ).xL (fun _ : Fin 1 => (0 : ℝ)) (wl l ρ).ρL
      (fun _ : Fin 1 => ρ) e.law F (fun t ω => (X ω).W t) (fun i t ω => (X ω).V .left i t)
      (fun (i : Fin 1) t ω => (X ω).V .right i t) B (Drive.life ∘ Stage.toDrive ∘ X) := by
    rw [← ex, ← er]; exact hE
  have hWm : ∀ t, Measurable fun ω => (X ω).W t := fun t => (measurable_pi_iff.1 N1_1.stage_meas.1 t).comp hXm
  have hVm : ∀ s i t, Measurable fun ω => (X ω).V s i t := fun s i t => (measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1 N1_1.stage_meas.2.1 s) i) t).comp hXm
  set W : ℝ≥0 → e.space → ℝ := fun t ω => if ω ∈ N₀ then 0 else (X ω).W t with hW
  set V : ℝ≥0 → e.space → ℝ := fun t ω => if ω ∈ N₀ then 0 else (X ω).V .right 0 t with hV
  set VL : Fin l.length → ℝ≥0 → e.space → ℝ := fun i t ω => if ω ∈ N₀ then 0 else (X ω).V .left i t with hVL
  refine ⟨e, X, InteractingSLE.usualAugmentation F e.law, W, V, VL, B, hstd, hP, hXm, hlaw,
    ⟨hk, hρ, ?_, fun ω => ?_, fun ω => ?_, fun i ω => ?_, hl.1.2.1, fun t ω => ?_⟩, ?_⟩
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
  · have h0 : (wl l ρ).cum .right 0 < avoid k := by
      have : (wl l ρ).cum .right 0 = ρ := by
        show ∑ i : Fin 1, (if |(([((0 : ℝ), ρ)] : Marks).get i).1| ≤ 0 then
          (([((0 : ℝ), ρ)] : Marks).get i).2 else 0) = ρ
        rw [Fin.sum_univ_one]; simp
      rw [this, avoid]; exact hρ₃
    filter_upwards [hN₀ae, N6_2Germ.hrun_all ⟨hk, hk4⟩ (N5_2.ready_of_legal hl) .right h0 e X hRun]
      with ω hω hea
    refine ⟨(hall' ω hω).1, fun t => by simp [hW, hω], fun δ hδ => ?_⟩
    obtain ⟨t, h1, h2, h3⟩ := hea δ hδ
    exact ⟨t, h1, h2, by simp only [hV, hW, hω, ↓reduceIte]; exact h3⟩

end IGBlueprint.Lib.ExtMillerWu
