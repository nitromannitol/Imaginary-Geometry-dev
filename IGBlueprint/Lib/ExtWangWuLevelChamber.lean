import IGBlueprint.Lib.ExtWangWuLevelPath
import InteractingSLE.WangWu.ChamberClauseLand

/-! # The chamber pair as a path of the adjacent word

On a seed three-line space, the middle line seen in the chamber chart (the canonical wall-pair
chart) is a path of the word `(u₂/λ − 2; −u₁/λ − 2)` with the transported field
(`exists_chamberPath`), and its range is the image of the middle line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H Hbar chiC fwdHull)
open InteractingSLE InteractingSLE.Sec7 InteractingSLE.WangWu InteractingSLE.WangWu.SeedThree
  InteractingSLE.WangWu.ChamberCond
  InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.Lemma71D InteractingSLE.Sec7.Lemma71E
  InteractingSLE.Sec7.Lemma71K InteractingSLE.Sec7.Lemma71L InteractingSLE.Sec7.Lemma71M
  InteractingSLE.Sec7.Lemma71P

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The pathwise content of a chamber: the mapped middle segment `γ'` and the trace `η`. -/
def ChamberAt (β α γ : ℝ≥0 → ℂ) (C : Set ℂ) (c : Chart) (η : ℝ≥0 → ℂ) : Prop :=
  ∃ (a b : ℝ) (Ψ : ℂ → ℂ) (γ' : ℝ → ℂ) (κ : ℝ → ℝ) (e : ℝ≥0 ≃o ℝ≥0),
    IsPocketSeg β α γ C c Ψ a b γ' κ ∧ (∀ s, η s = γ' (e.symm s))

/-- **The chamber pair is a path of the adjacent word.** -/
theorem exists_chamberPath {rL rR u₁ u₂ : ℝ} {h : Ω → HField} {u₀ : ℂ → ℝ}
    {β α γ : Ω → ℝ≥0 → ℂ} (hS : IsSeedThreeSpace rL rR u₁ u₂ P h u₀ β α γ)
    {e : ℕ → ℂ} {Cw : WallPair → Set ℂ} {Np : WallPair → ℕ} {Nx Ny : ℕ → WallPair → ℕ}
    {cw : WallPair → Chart} (hW : IsWallPairChart e Cw Np Nx Ny cw) :
    ∃ η : Ω → ℝ≥0 → ℂ,
      PathOf 4 (Word.adjacent (u₂ / wwLambda - 2) (-u₁ / wwLambda - 2)) P
        (fun ω => chartField (shiftLift (cw (toWallPair (β ω) (α ω))) 0) 0 (chiC 4) (h ω))
        (fun ω => completedTrace (η ω) ⊤) ∧
      ∀ᵐ ω ∂P, ChamberAt (β ω) (α ω) (γ ω) (Cw (toWallPair (β ω) (α ω)))
        (cw (toWallPair (β ω) (α ω))) (η ω) := by
  classical
  have hT : IsThreeLineSpace P h u₀ β α γ := hS.2.2.2.2.2.2.1
  have hl : 0 < wwLambda := wwLambda_pos
  have hL : -2 < u₂ / wwLambda - 2 := by linarith [div_pos hS.2.1 hl]
  have hR : -2 < -u₁ / wwLambda - 2 := by linarith [div_pos (neg_pos.2 hS.1) hl]
  obtain ⟨γ', hpc⟩ := isPocketConstruction_of_wallPairChart_three hW hT
  obtain ⟨G, M, Y, hG, hM, hY, hMiff, hGeq, hYeq⟩ := exists_capData_three hT hpc
  have hcf := isChartCouplingCharFunConst_four_of_curveSide hS hpc hG hM hY hMiff hGeq hYeq
    (chamberCurveSideStatement P rL rR u₁ u₂ h u₀ β α γ hS _ _ γ' hpc G M Y hG hM hY hMiff hGeq
      hYeq)
  have hn : Measurable[MeasurableSpace.comap (fun ω => (β ω, α ω)) inferInstance]
      (fun _ : Ω => (0 : ℤ)) := measurable_const
  obtain ⟨h𝓖, hnull, hγ', hW0, hc, hWa, hK, hh, hcc, hdom, hfwd, hliftm, hliftc, hcf', -, -, -, -,
    -⟩ := isChamberChartData_of_isPocketConstruction hT hpc hn hcf
  have := h𝓖
  have hloc := isLocalSet_hull_three hT hpc hn hcf
  set 𝓖 := usualAugmentation (prefixFiltrationOf (mΩ := mΩ)
    (MeasurableSpace.comap (fun ω => (β ω, α ω)) inferInstance) γ') P with h𝓖def
  set c : Ω → Chart := fun ω => shiftLift (cw (toWallPair (β ω) (α ω))) 0 with hcdef
  have hfield : (fun ω => chartField (c ω) 0 (chiC 4) (h ω)) =
      fun ω => Chart.chartTransport (hcc ω) 1 0 (chiC 4) (h ω) := funext fun ω => by
    simp only [chartField, hcc ω, ↓reduceDIte]
  obtain ⟨W', G', -, hGae, hGW, hW'0, hW'c, hW'a, hK', hcf''⟩ :=
    Chamber4.exists_global_chart (by norm_num : (0 : ℝ) < 4) hL hR hnull hγ' hW0 hc hWa hK hh hcc
      hdom hfwd hliftm hliftc hcf'
  have hloc' : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓖 τ → (∀ᵐ ω ∂P, τ ω ≠ ⊤) →
      IsLocalSet (fun ω => fwdHull (fun s : ℝ => W' s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0))
        (fun ω => Chart.chartTransport (hcc ω) 1 0 (chiC 4) (h ω)) P := by
    intro τ hτ hfin
    have hlt : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < capLife (γ' ω) := by
      filter_upwards [hfin, hGae] with ω h1 hω
      rw [(hGW ω hω).1]
      exact lt_top_iff_ne_top.2 h1
    rw [← hfield]
    refine Sec7.IsLocalSet.congr_ae (hloc τ hτ hlt) ?_
    filter_upwards [hGae] with ω hω
    have hp : (fun s : ℝ => W' s.toNNReal ω) = fun s : ℝ => segDriver (γ' ω) s.toNNReal :=
      funext fun s => (hGW ω hω).2 _
    rw [hp]
  obtain ⟨B, ζ, hC, hζ, -⟩ := Chamber4.exists_isOptionalHullCoupling_chart
    (by norm_num : (0 : ℝ) < 4) hL hR hnull hγ' hW'0 hW'c hW'a hK' hh hcc hdom hfwd hliftm hliftc
    hcf'' hloc'
  have hgen : ∀ᵐ ω ∂P, ∃ e : ℝ≥0 ≃o ℝ≥0,
      IsGeneratingTrace (fun t => W' t ω) ⊤ (fun s => γ' ω (e.symm s)) ∧
        Tendsto (fun s : ℝ≥0 => ‖γ' ω (e.symm s)‖) atTop atTop := by
    filter_upwards [hγ', hK'] with ω hω hKω
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
    obtain ⟨e, -, he1, he2⟩ := Lemma71.exists_isGeneratingTrace_of_fwdHull_eq
      (W := fun s : ℝ => W' s.toNNReal ω) ((hW'c ω).comp continuous_real_toNNReal)
      (by simp only [Real.toNNReal_zero, hW'0]) h1 h2 h3 h4 h5 h6 hKω
    refine ⟨e, ?_, he2⟩
    simpa only [Real.toNNReal_coe] using he1
  set η : Ω → ℝ≥0 → ℂ := fun ω => if hω : ∃ e : ℝ≥0 ≃o ℝ≥0,
      IsGeneratingTrace (fun t => W' t ω) ⊤ (fun s => γ' ω (e.symm s)) ∧
        Tendsto (fun s : ℝ≥0 => ‖γ' ω (e.symm s)‖) atTop atTop
    then fun s => γ' ω (hω.choose.symm s) else 0 with hηdef
  have hηe : ∀ᵐ ω ∂P, ∃ e : ℝ≥0 ≃o ℝ≥0, (∀ s, η ω s = γ' ω (e.symm s)) ∧
      IsGeneratingTrace (fun t => W' t ω) ⊤ (η ω) ∧ Tendsto (fun s => ‖η ω s‖) atTop atTop := by
    filter_upwards [hgen] with ω hω
    have e1 : η ω = fun s => γ' ω (hω.choose.symm s) := by
      simp only [hηdef, hω, ↓reduceDIte]
    refine ⟨hω.choose, fun s => congrFun e1 s, ?_, ?_⟩
    · rw [e1]; exact hω.choose_spec.1
    · rw [e1]; exact hω.choose_spec.2
  refine ⟨η, ?_, ?_⟩
  · rw [hfield]
    exact pathOf_two (by norm_num) hC (Eventually.of_forall hζ)
      (hηe.mono fun ω hω => ⟨hω.choose_spec.2.1, hω.choose_spec.2.2⟩)
  · filter_upwards [hηe, ae_isPocketSeg_three hT hpc] with ω ⟨e, he, _⟩ ⟨_, a, b, Ψ, hP⟩
    exact ⟨a, b, Ψ, γ' ω, _, e, hP, he⟩

end IGBlueprint.Lib.ExtWangWuLevel
