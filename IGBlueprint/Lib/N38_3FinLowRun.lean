import IGBlueprint.Lib.N38_3FinGrm
import IGBlueprint.Lib.ExtMillerWuNeg
import IGBlueprint.Lib.ExtWangWuLevelPath

/-!
# Node 38.3: the reflected chord as an evolution, and its restarts

The reflected driver `-cD K ρ` is the driver of a chord with weight zero at `0⁺` and weight `ρ` at `0⁻`. It is realised on a
standard Borel space together with the image of `0⁺`. At a zero of the gap between that image and the driver the chord is
restarted, and as long as the other mark stays away it follows a chord of weight zero.

* `ae_transfer`: an almost sure property of the Brownian path may be checked on any standard Borel space, measurable or not.
* `exists_run`: the evolution.
* `ae_copies`: the restarts, all at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM toCPath measurable_toCPath)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

/-- **Transfer of an almost sure property along a map**, without measurability of the property. -/
theorem ae_transfer {Ω E : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : Ω → E} (hβ : Measurable β) {q : E → Prop}
    (h : ∀ᵐ ω ∂P, q (β ω)) : ∀ᵐ f ∂P.map β, q f := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : (P.map β) ⊗ₘ condDistrib id β P = P.map fun z => (β z, z) :=
    compProd_map_condDistrib (μ := P) (X := β) (Y := id) hβ.aemeasurable aemeasurable_id
  have hS : MeasurableSet {z : E × Ω | β z.2 = z.1 ∧ z.2 ∉ N} :=
    (measurableSet_eq_fun (hβ.comp measurable_snd) measurable_fst).inter (hNm.compl.preimage measurable_snd)
  have h2 : ∀ᵐ z ∂(P.map β) ⊗ₘ condDistrib id β P, β z.2 = z.1 ∧ z.2 ∉ N := by
    rw [h1, ae_map_iff (hβ.prodMk measurable_id : Measurable fun z => (β z, z)).aemeasurable hS]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using ⟨rfl, hω⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h2] with f hf
  obtain ⟨ω, h3, h4⟩ := hf.exists
  by_contra h5
  exact h4 (hN (show ¬ q (β ω) by rw [h3]; exact h5))

/-- **The reflected chord** with the image of `0⁺`, on a standard Borel space. -/
theorem exists_run {K ρ : ℝ} (hK : 0 < K) (hρ : -2 < ρ) :
    ∃ (e : Experiment) (𝓖 : Filtration ℝ≥0 e.sigma) (W V : ℝ≥0 → e.space → ℝ) (VL : Fin 1 → ℝ≥0 → e.space → ℝ)
      (B : ℝ≥0 → e.space → ℝ) (β : e.space → CPath),
      StandardBorelSpace e.space ∧ IsProbabilityMeasure e.law ∧
      Lf K 0 (fun _ : Fin 1 => (0 : ℝ)) (fun _ => ρ) e.law 𝓖 W V VL B ∧
      Measurable β ∧ IsBrownianReal canonBM (e.law.map β) ∧ ∀ᵐ ω ∂e.law, ∀ t, W t ω = -cD K ρ (β ω) t := by
  have hl : (Word.adjacent ρ 0).legal := ExtWangWuLevel.legal_adjacent hρ (by norm_num)
  obtain ⟨e, X, hstd, hRun, hlaw⟩ := exists_std_run hK hl.1
  obtain ⟨hXm, ⟨F, B, hP, hE⟩, hfr⟩ := id hRun
  have hgood : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt := by
    have := N6_5Fin.ae_goodSt_legal hK hl
    rw [← hlaw] at this
    exact ae_of_ae_map hXm.aemeasurable this
  have hE' : IsIntegratedSLEEvolution K (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) (fun _ => ρ)
      (fun _ => (0 : ℝ)) e.law F (fun t ω => (X ω).W t) (fun (i : Fin 1) t ω => (X ω).V .left i t)
      (fun (i : Fin 1) t ω => (X ω).V .right i t) B (Drive.life ∘ Stage.toDrive ∘ X) := by
    have h := hE
    rw [N6_3.ρL_adjacent, N6_3.ρR_adjacent] at h
    rw [N6_3.xL_adjacent, N6_3.xR_adjacent] at h
    exact h
  have hall : ∀ᵐ ω ∂e.law, X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (Word.adjacent ρ 0) ∧
      ∀ t, (X ω).W t ≤ (X ω).V .right 0 t := by
    filter_upwards [hgood, hfr, hE'.2.2.2.2] with ω h1 h2 h3
    refine ⟨h1, h2.1, fun t => ?_⟩
    have h4 : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := h1.2.1
    rw [h4] at h3
    exact h3.2.2.2.2.2.2.2.2.1 t ENNReal.coe_lt_top 0
  obtain ⟨N₀, hN₀, hN₀m, hN₀0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hall' : ∀ ω, ω ∉ N₀ → X ω ∈ StrongMarkov.GoodSt ∧ (X ω).toDrive.frozen (Word.adjacent ρ 0) ∧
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
  -- the Brownian path of the reflected chord
  have hpath : ∀ᵐ ω ∂e.law, Gap K ρ (fun t => -(X ω).W t)
      (fun t => -(X ω).V .left 0 t - -(X ω).W t) (fun t => (-B) t ω) := by
    filter_upwards [hgood, hE'.reflect.2.2.2.2] with ω h1 h2
    have h4 : (Drive.life ∘ Stage.toDrive ∘ X) ω = ⊤ := h1.2.1
    rw [h4] at h2
    exact bessel_of_path hρ (neg_zero : -(0 : ℝ) = 0) (fun _ => rfl) rfl h2
  obtain ⟨b, hbm, hbc, -, hbB, hbe⟩ := QuantumZipper.RS.exists_good_version0 hE'.reflect.1.1
  have hD := ae_eq_cD (W := fun t ω => -(X ω).W t) hK hρ hbm hbc hbB.toIsPreBrownianReal hbe
    (hpath.mono fun ω h => h.2.2.1) (hpath.mono fun ω h => h.2.2.2)
  refine ⟨e, InteractingSLE.usualAugmentation F e.law, W, V, VL, B, toCPath b hbc, hstd, hP,
    ⟨hK, by norm_num, ?_, fun ω => ?_, fun ω => ?_, fun i ω => ?_, fun _ => le_rfl, fun t ω => ?_⟩,
    measurable_toCPath hbm hbc, QuantumZipper.RS.isBrownianReal_canonBM hbB.toIsPreBrownianReal hbm hbc, ?_⟩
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
  · filter_upwards [hN₀ae, hD] with ω hω h1 t
    have h2 := congrFun h1 t
    simp only [hW, hω, ↓reduceIte]
    rw [← h2, neg_neg]

section

variable {K : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- A chord of weight zero with the property `p` which swallows points at once. -/
def Cop (K : ℝ) (p : (ℝ → ℝ) → Prop) (f : CPath) : Prop :=
  p (cDr K 0 f) ∧ Continuous (cDr K 0 f) ∧ ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (cDr K 0 f) x t

theorem ae_cop (hK : 4 < K) {p : (ℝ → ℝ) → Prop} (hp : Pure K 0 p) {μ : Measure CPath}
    (hμ : IsBrownianReal canonBM μ) : ∀ᵐ f ∂μ, Cop K p f := by
  have h0 : (-2 : ℝ) < 0 := by norm_num
  filter_upwards [hp μ hμ, ae_pth (by linarith : 0 < K) h0 hμ,
    ae_right (by linarith : 0 < K) h0 (by unfold avoid; linarith) hμ] with f h1 h2 h3
  exact ⟨h1, h2.2.2.choose_spec.wc, h3.2⟩

/-- **The restarts.** After every zero of the gap the evolution follows a copy of the chord of weight zero. -/
theorem ae_copies (h : Lf K 0 xL ρL P 𝓖 W V VL B) (hK : 4 < K) {p : (ℝ → ℝ) → Prop} (hp : Pure K 0 p)
    {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) :
    ∀ᵐ ω ∂P, ∀ j : ℕ × ℕ, ∃ f, Cop K p f ∧
      (V (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω = W (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω →
        Fol K 0 W VL (zt W V (denseSeq ℝ≥0 j.1) 1 ω) 1 (1 / ((j.2 : ℝ) + 1)) f ω) := by
  have hPp : IsProbabilityMeasure P := h.ev.1.isProbabilityMeasure'
  have := ExtYuOne.bm_prob hμ
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨f₀, hf₀⟩ := (ae_cop hK hp hμ).exists
  set ε := denseSeq ℝ≥0 j.1
  by_cases h0 : P {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact ⟨f₀, hf₀, fun h1 => absurd h1 hω⟩
  · obtain ⟨Q, β, -, -, h3, h4, h5, -, h7⟩ := h.exists_pure ε 1 1 (δ := 1 / ((j.2 : ℝ) + 1)) (by positivity) h0
    have h8 : ∀ᵐ ω ∂Q, Cop K p (β ω) := ae_of_ae_map h4.aemeasurable (ae_cop hK hp h5)
    have hA : MeasurableSet {ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω} := by
      have hT := h.zt_st ε 1
      have m := ((meas_at (adapted_of_top (h.ev.2.2.2.1 0)) h.Vc hT).sub
        (meas_at (adapted_of_top h.ev.2.1) h.Wc hT)) (measurableSet_singleton (0 : ℝ))
      refine hT.measurableSpace_le _ ?_
      convert m using 1
      ext ω
      simp [sub_eq_zero]
    have h9' : ∀ᵐ ω ∂P[|{ω | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω}], Cop K p (β ω) := h3.ae_le h8
    have h9 := ae_of_ae_cond hA (h9'.mono fun ω h10 _ => h10)
    filter_upwards [h7, h9] with ω h10 h11
    by_cases h12 : V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω
    · exact ⟨β ω, h11 h12, fun _ => h10 h12⟩
    · exact ⟨f₀, hf₀, fun h1 => absurd h1 h12⟩

end

end IGBlueprint.Lib.N38_3Fin
