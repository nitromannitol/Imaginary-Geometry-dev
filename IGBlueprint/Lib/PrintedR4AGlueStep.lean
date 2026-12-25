import IGBlueprint.Lib.PrintedR4AGlueCont
import IGBlueprint.Lib.PrintedR4AStopped
import IGBlueprint.Lib.PrintedR4AStoppedResidual
import IGBlueprint.Lib.PrintedR4AGluePaths
import InteractingSLE.Spec.Sec7.PocketTraversalCoords
import InteractingSLE.Spec.Sec7.CounterflowHullBound

/-!
# The driving equation of a singular line up to one stopping time

The mean martingale of the field gives, along one stopping time before the lifetime, that the
martingale part of the driving function is a continuous local martingale with bracket `κ t`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open QuantumZipper (fwdHull fwdMap logDerivFwd swallowTime)
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling InteractingSLE.Sec2 InteractingSLE.Sec2.T26Pv
  InteractingSLE.Sec7

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ}

theorem notMem_fwdHull_clamp {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < ζ) {y : ℂ}
    (hy : y ∈ QuantumZipper.H) (h : y ∉ fwdHull (rpath w) T) :
    y ∉ fwdHull (rpath fun x => w (min x T)) T := by
  have e := compl_fwdHull_clamp hw le_rfl hT
  rw [clampDrv_rpath] at e
  have hm : y ∈ QuantumZipper.H \ fwdHull (rpath w) T := ⟨hy, h⟩
  rw [e] at hm
  exact hm.2

/-- A process read along a family of stopped martingales is a local martingale. -/
theorem isCLMBefore_of_stopped_family [IsProbabilityMeasure P] {F V : ℝ≥0 → Ω → ℝ}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hM : ∀ n, Martingale (stoppedProcess F (σ n)) 𝓖 P)
    {G : Set Ω} (hG : MeasurableSet[𝓖 0] G) (hGae : ∀ᵐ ω ∂P, ω ∈ G) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) {L : Ω → ℝ≥0∞}
    (hσL : ∀ n ω, σ n ω = 0 ∨ σ n ω < L ω) (hτL : ∀ ω ∈ G, (τ ω : ℝ≥0∞) < L ω)
    (hσex : ∀ ω ∈ G, ∀ r : ℝ≥0, (r : ℝ≥0∞) < L ω → ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ n ω)
    (hFc : ∀ ω ∈ G, ∀ c : ℝ≥0, (c : ℝ≥0∞) < L ω → ContinuousOn (fun t => F t ω) (Iic c))
    (hVc : ∀ ω, Continuous fun t => V t ω)
    (hVG : ∀ ω ∈ G, ∀ t, V t ω = F (min t (τ ω)) ω)
    {c : ℝ} (hV0 : ∀ ω ∉ G, ∀ t, V t ω = c) :
    IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) V := by
  set Z : ℕ → ℝ≥0 → Ω → ℝ := fun k t => G.indicator (stoppedProcess F (σ k) t) with hZ
  have hZm : ∀ k, Martingale (Z k) 𝓖 P := fun k => martingale_indicator_zero (hM k) hG
  have hZc : ∀ k ω, Continuous fun t => Z k t ω := by
    intro k ω
    by_cases hω : ω ∈ G
    · have e : (fun t => Z k t ω) = fun t => stoppedProcess F (σ k) t ω := by
        funext t
        simp only [hZ, indicator_of_mem hω]
      rw [e]
      rcases hσL k ω with h0 | hlt
      · have e0 : (fun t => stoppedProcess F (σ k) t ω) = fun _ => F 0 ω := by
          funext t
          simp only [stoppedProcess, h0]
          rw [min_eq_right (by exact bot_le)]
          rfl
        rw [e0]
        exact continuous_const
      · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
        have ed : (fun t => stoppedProcess F (σ k) t ω) = fun t => F (min t d) ω := by
          funext t
          simp only [stoppedProcess, ← hd, ← WithTop.coe_min]
          rfl
        rw [ed]
        have hdL : (d : ℝ≥0∞) < L ω := by
          rw [← hd] at hlt
          exact hlt
        exact (hFc ω hω d hdL).comp_continuous (continuous_id.min continuous_const)
          fun t => min_le_right t d
    · have e : (fun t => Z k t ω) = fun _ => 0 := by
        funext t
        simp only [hZ, indicator_of_notMem hω]
      rw [e]
      exact continuous_const
  set Y : ℕ → ℝ≥0 → Ω → ℝ := fun k => stoppedProcess (Z k) fun ω => (τ ω : WithTop ℝ≥0) with hY
  have hYm : ∀ k, Martingale (Y k) 𝓖 P := fun k =>
    InteractingSLE.Martingale.stoppedProcess_of_rightContinuous (hZm k) (fun ω t => (hZc k ω).continuousWithinAt) hτ
  set r : ℕ → Ω → ℝ≥0 := fun k ω => (min (τ ω : WithTop ℝ≥0) (σ k ω)).untopD 0 with hr
  have hYV : ∀ k, (fun t => G.indicator fun ω => V (min t (r k ω)) ω) = Y k := by
    intro k
    funext t ω
    have eY : Y k t ω = Z k (min t (τ ω)) ω := by
      simp only [hY, stoppedProcess, ← WithTop.coe_min]
      rfl
    rw [eY]
    by_cases hω : ω ∈ G
    · simp only [hZ, indicator_of_mem hω]
      rw [hVG ω hω]
      simp only [stoppedProcess]
      cases h : σ k ω using WithTop.recTopCoe with
      | top =>
        have er : r k ω = τ ω := by
          simp only [hr, h, min_top_right, WithTop.untopD_coe]
        rw [er, min_top_right, min_assoc, min_self]
        rfl
      | coe d =>
        have er : r k ω = min (τ ω) d := by
          simp only [hr, h, ← WithTop.coe_min, WithTop.untopD_coe]
        rw [er, min_eq_left (le_trans (min_le_right t _) (min_le_left (τ ω) d)),
          ← WithTop.coe_min, min_assoc]
        rfl
    · simp only [hZ, indicator_of_notMem hω]
  have hex : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ G ∧ ∀ t, V (min t (r k ω)) ω = V t ω := by
    filter_upwards [hGae] with ω hω
    filter_upwards [hσex ω hω (τ ω) (hτL ω hω)] with k hk
    refine ⟨hω, fun t => ?_⟩
    have er : r k ω = τ ω := by
      simp only [hr, min_eq_left hk.le, WithTop.untopD_coe]
    rw [er, hVG ω hω, hVG ω hω, min_assoc, min_self]
  have hVm : ∀ t, Measurable[𝓖 t] (V t) := by
    intro t
    have h1 : Measurable[𝓖 t] (G.indicator (V t)) := by
      letI : MeasurableSpace Ω := 𝓖 t
      refine measurable_of_tendsto_metrizable (f := fun k => Y k t)
        (fun k => ((hYm k).1 t).measurable) (tendsto_pi_nhds.2 fun ω => ?_)
      by_cases hω : ω ∈ G
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hσex ω hω (τ ω) (hτL ω hω)] with k hk
        have er : r k ω = τ ω := by
          simp only [hr, min_eq_left hk.le, WithTop.untopD_coe]
        show G.indicator (V t) ω = Y k t ω
        rw [← hYV k]
        simp only [indicator_of_mem hω]
        rw [er, hVG ω hω, hVG ω hω, min_assoc, min_self]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        show G.indicator (V t) ω = Y k t ω
        rw [← hYV k]
        simp only [indicator_of_notMem hω]
    have e : V t = fun ω => G.indicator (V t) ω + Gᶜ.indicator (fun _ => c) ω := by
      funext ω
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω), add_zero]
      · rw [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add, hV0 ω hω]
    rw [e]
    exact h1.add (measurable_const.indicator (𝓖.mono bot_le _ hG).compl)
  have hMV : ∀ k, Martingale (fun t => G.indicator fun ω => V (min t (r k ω)) ω) 𝓖 P := by
    intro k
    rw [hYV k]
    exact hYm k
  exact isCLMBefore_top_of_martingale_seq hVm hVc (r := r) (S := fun _ => G) hMV hex

/-- **The driving equation up to the stopping time `τ`**, in martingale form. -/
theorem isCLMBefore_singular_stopped [IsProbabilityMeasure P] [𝓖.IsRightContinuous]
    {κ α β : ℝ} (hκ : 0 < κ) {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} (hxL : ∀ i, xL i ≤ 0) (hxR : ∀ i, 0 ≤ xR i)
    {ζ : Ω → ℝ≥0∞} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    (hWa : AdaptedBefore 𝓖 ζ W) {zs w₀ : ℂ} (hzs : 0 < zs.im) (hw₀ : 0 < w₀.im)
    {G Gm : Set Ω} (hG : MeasurableSet[𝓖 0] G) (hGae : ∀ᵐ ω ∂P, ω ∈ G) (hGm : G ⊆ Gm)
    (hpath : ∀ ω ∈ G, SingularPath xL xR ρL ρR zs (fun s => W s ω) (fun i s => VL i s ω)
      (fun i s => VR i s ω) (ζ ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0))
    (hτG : ∀ ω ∉ G, τ ω = 0) (hτζ : ∀ ω ∈ G, (τ ω : ℝ≥0∞) < ζ ω)
    (halive : ∀ ω ∈ G, w₀ ∉ fwdHull (rpath (W · ω)) (τ ω))
    {u : Ω → ℝ≥0 → ℂ → ℝ}
    (hu : ∀ ω t, u ω t = MartChar.meanExt κ ρL ρR (W t ω) (fun i => VL i t ω) (fun i => VR i t ω))
    {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ0 : ∀ n ω, σ n ω = 0 ∨ σ n ω < min (ζ ω) (swallowTime (rpath (W · ω)) w₀))
    (hσex : ∀ ω ∈ G, ∀ r : ℝ≥0, (r : ℝ≥0∞) < min (ζ ω) (swallowTime (rpath (W · ω)) w₀) →
      ∀ᶠ n in atTop, (r : WithTop ℝ≥0) < σ n ω)
    (hM : ∀ n, Martingale (stoppedProcess (singMeanOn κ α β W u zs w₀ Gm) (σ n)) 𝓖 P)
    (hM2 : ∀ n, Martingale (stoppedProcess
      (fun t ω => singMeanOn κ α β W u zs w₀ Gm t ω ^ 2 - clockOn W w₀ Gm t ω) (σ n)) 𝓖 P) :
    IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t ω =>
        MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) (min t (τ ω)) ω -
          ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs) ∧
      IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) (fun t ω =>
        (MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) (min t (τ ω)) ω -
          ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs) ^ 2 -
            κ * (min t (τ ω) : ℝ≥0)) := by
  have hzsH : zs ∈ QuantumZipper.H := hzs
  have hwH : w₀ ∈ QuantumZipper.H := hw₀
  -- the driver stopped at `τ`, and the force points it generates
  set Wt : ℝ≥0 → Ω → ℝ := fun t => G.indicator fun ω => W (min t (τ ω)) ω with hWtdef
  set VLt := PocketTraversal.geomLW Wt (fun _ : Ω => xL) with hVLt
  set VRt := PocketTraversal.geomRW Wt (fun _ : Ω => xR) with hVRt
  have hWtG : ∀ ω ∈ G, ∀ s, Wt s ω = W (min s (τ ω)) ω := fun ω h s => by
    simp only [hWtdef, indicator_of_mem h]
  have hWtG' : ∀ ω ∈ G, ∀ s ≤ τ ω, Wt s ω = W s ω := fun ω h s hs => by
    rw [hWtG ω h, min_eq_left hs]
  have hWt0' : ∀ ω ∉ G, ∀ s, Wt s ω = 0 := fun ω h s => by
    simp only [hWtdef, indicator_of_notMem h]
  have hlt : ∀ ω ∈ G, ∀ s ≤ τ ω, (s : ℝ≥0∞) < ζ ω := fun ω h s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) (hτζ ω h)
  have hWc : ∀ ω ∈ G, ContinuousOn (fun t => W t ω) {t | (t : ℝ≥0∞) < ζ ω} := fun ω h =>
    (hpath ω h).2.2.2.1
  have hWtc : ∀ ω, Continuous fun t => Wt t ω := by
    intro ω
    by_cases h : ω ∈ G
    · have e : (fun t => Wt t ω) = fun t => W (min t (τ ω)) ω := funext (hWtG ω h)
      rw [e]
      exact (hWc ω h).comp_continuous (continuous_id.min continuous_const)
        fun t => hlt ω h _ (min_le_right t (τ ω))
    · have e : (fun t => Wt t ω) = fun _ => 0 := funext (hWt0' ω h)
      rw [e]
      exact continuous_const
  have hWt0 : ∀ ω, Wt 0 ω = 0 := by
    intro ω
    by_cases h : ω ∈ G
    · rw [hWtG' ω h 0 bot_le]
      exact (hpath ω h).1
    · exact hWt0' ω h 0
  have hWta : StronglyAdapted 𝓖 Wt :=
    stronglyAdapted_stopped_of_adaptedBefore hWa hτ hG hτζ fun ω h =>
      (hWc ω h).mono fun t ht => hlt ω h t ht
  have hrW : ∀ ω ∈ G, (rpath fun s => Wt s ω) = rpath fun x => W (min x (τ ω)) ω :=
    fun ω h => by rw [funext (hWtG ω h)]
  have hsub : ∀ ω ∈ G, ∀ s ≤ τ ω, ∀ r ∈ Icc (0 : ℝ) s,
      rpath (fun s => W s ω) r = rpath (fun s => Wt s ω) r := by
    intro ω h s hs r hr
    have hr' : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs
    exact (hWtG' ω h _ hr').symm
  -- the force points of the line are the generated ones up to `τ`
  have hVLeq : ∀ ω ∈ G, ∀ s ≤ τ ω, ∀ i, VLt i s ω = VL i s ω := by
    intro ω h s hs i
    obtain ⟨-, hL0, -, -, hLc, -, hord, heq, hnull, -⟩ := hpath ω h
    have hw : ∀ r : ℝ, r ∈ uIcc (0 : ℝ) (τ ω) → Wt r.toNNReal ω = W r.toNNReal ω := by
      intro r hr
      rw [uIcc_of_le (τ ω).coe_nonneg] at hr
      exact hWtG' ω h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have hsub' : ∀ t ≤ τ ω, uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) (τ ω) := fun t ht => by
      rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (τ ω).coe_nonneg]
      exact Icc_subset_Icc_right (by exact_mod_cast ht)
    refine eqOn_left_of_isForcePath (w := fun t => Wt t ω) (u := fun t => VLt i t ω)
      (v := fun t => VL i t ω) (x := xL i) (τ := τ ω)
      (PocketTraversal.isForcePath_geomLW hWtc (fun _ => xL) ω i)
      (PocketTraversal.antitone_geomLW hWtc (fun _ => xL) ω i)
      (fun t => PocketTraversal.geomLW_le hWtc (fun _ => xL) ω t i)
      (PocketTraversal.geomLW_zero hWtc hWt0 (xL := fun _ : Ω => xL) (hxL i))
      ((hLc i).mono fun t ht => hlt ω h t ht) ?_ ?_ ?_ ?_ s hs
    · intro t ht
      rw [hWtG' ω h t ht]
      exact (hord t (hlt ω h t ht)).2.1 i
    · intro t ht
      refine (((heq t (hlt ω h t ht)).1 i).1.const_mul (-2)).congr_ae
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_)
      have e := hw r (hsub' t ht (uIoc_subset_uIcc hr))
      simp only [e]
      rw [← neg_sub (W r.toNNReal ω), div_neg, div_eq_mul_inv]
      ring
    · intro t ht
      refine ((heq t (hlt ω h t ht)).1 i).2.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hw r (hsub' t ht hr)]
    · refine measure_mono_null (fun r hr => ?_) (hnull i)
      have hr' : r.toNNReal ≤ τ ω := Real.toNNReal_le_iff_le_coe.2 hr.1.2
      refine ⟨hr.1.1, hlt ω h _ hr', ?_⟩
      try dsimp only
      rw [← hWtG' ω h _ hr']
      exact hr.2.symm
  have hVReq : ∀ ω ∈ G, ∀ s ≤ τ ω, ∀ i, VRt i s ω = VR i s ω := by
    intro ω h s hs i
    obtain ⟨-, -, hR0, -, -, hRc, hord, heq, -, hnull, -⟩ := hpath ω h
    have hw : ∀ r : ℝ, r ∈ uIcc (0 : ℝ) (τ ω) → Wt r.toNNReal ω = W r.toNNReal ω := by
      intro r hr
      rw [uIcc_of_le (τ ω).coe_nonneg] at hr
      exact hWtG' ω h _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    have hsub' : ∀ t ≤ τ ω, uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) (τ ω) := fun t ht => by
      rw [uIcc_of_le t.coe_nonneg, uIcc_of_le (τ ω).coe_nonneg]
      exact Icc_subset_Icc_right (by exact_mod_cast ht)
    refine eqOn_right_of_isForcePath (w := fun t => Wt t ω) (u := fun t => VRt i t ω)
      (v := fun t => VR i t ω) (x := xR i) (τ := τ ω)
      (PocketTraversal.isForcePath_geomRW hWtc (fun _ => xR) ω i)
      (PocketTraversal.monotone_geomRW hWtc (fun _ => xR) ω i)
      (fun t => PocketTraversal.le_geomRW hWtc (fun _ => xR) ω t i)
      (PocketTraversal.geomRW_zero hWtc hWt0 (xR := fun _ : Ω => xR) (hxR i))
      ((hRc i).mono fun t ht => hlt ω h t ht) ?_ ?_ ?_ ?_ s hs
    · intro t ht
      rw [hWtG' ω h t ht]
      exact (hord t (hlt ω h t ht)).2.2.1 i
    · intro t ht
      refine (((heq t (hlt ω h t ht)).2 i).1.const_mul (-2)).congr_ae
        ((ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_)
      have e := hw r (hsub' t ht (uIoc_subset_uIcc hr))
      simp only [e]
      rw [← neg_sub (W r.toNNReal ω), div_neg, div_eq_mul_inv]
      ring
    · intro t ht
      refine ((heq t (hlt ω h t ht)).2 i).2.trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      simp only [hw r (hsub' t ht hr)]
    · refine measure_mono_null (fun r hr => ?_) (hnull i)
      have hr' : r.toNNReal ≤ τ ω := Real.toNNReal_le_iff_le_coe.2 hr.1.2
      refine ⟨hr.1.1, hlt ω h _ hr', ?_⟩
      try dsimp only
      rw [← hWtG' ω h _ hr']
      exact hr.2.symm
  -- neither point is swallowed by `τ`
  have hout : ∀ y ∈ QuantumZipper.H, (∀ ω ∈ G, y ∉ fwdHull (rpath (W · ω)) (τ ω)) →
      ∀ ω, ∀ t ≤ τ ω, t ∈ befSw Wt y ω := by
    intro y hy hG' ω t ht
    have h1 : y ∉ fwdHull (rpath (Wt · ω)) (τ ω) := by
      by_cases h : ω ∈ G
      · rw [hrW ω h]
        exact notMem_fwdHull_clamp (hWc ω h) (hτζ ω h) hy (hG' ω h)
      · have hy' : 0 < y.im := hy
        refine notMem_fwdHull_of_four_mul_lt_im_sq
          ((hWtc ω).comp continuous_real_toNNReal) hy' ?_
        rw [hτG ω h]
        simp only [NNReal.coe_zero, mul_zero]
        positivity
    exact lt_swallowTime_of_notMem hy (notMem_fwdHull_mono (by exact_mod_cast ht) h1)
  have hzG : ∀ ω ∈ G, zs ∉ fwdHull (rpath (W · ω)) (τ ω) := fun ω h => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, halv, -⟩ := hpath ω h
    exact (halv (τ ω) (hτζ ω h)).2
  have hζw := hout w₀ hwH halive
  have hζz := hout zs hzsH hzG
  -- the mean along the stopped driver
  set X : ℝ≥0 → Ω → ℝ := fun t ω => MartChar.coupProc κ ρL ρR Wt VLt VRt w₀ t ω +
    singExtra α β (rpath (Wt · ω)) t zs w₀ with hXdef
  have hXs : ∀ ω ∈ G, ∀ s ≤ τ ω,
      X s ω = singularMean κ α β (rpath (W · ω)) s (u ω s) zs w₀ := by
    intro ω h s hs
    have e1 : fwdMap (rpath (W · ω)) s = fwdMap (rpath (Wt · ω)) s :=
      QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn (hsub ω h s hs)
    have e2 : logDerivFwd (rpath (W · ω)) s = logDerivFwd (rpath (Wt · ω)) s :=
      QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn s.coe_nonneg (hsub ω h s hs)
    have e3 : singExtra α β (rpath (W · ω)) s zs w₀ =
        singExtra α β (rpath (Wt · ω)) s zs w₀ := by
      rw [singExtra_clamp α β (hWc ω h) hs (hτζ ω h), clampDrv_rpath, hrW ω h]
    rw [singularMean_eq_add, e3, hu]
    simp only [hXdef]
    congr 1
    unfold MartChar.coupProc couplingMean
    rw [show MartChar.wpath Wt ω = rpath (Wt · ω) from rfl, e1, e2]
    have eL : (fun i => VLt i s ω) = fun i => VL i s ω := funext (hVLeq ω h s hs)
    have eR : (fun i => VRt i s ω) = fun i => VR i s ω := funext (hVReq ω h s hs)
    rw [eL, eR, hWtG' ω h s hs]
  set F : ℝ≥0 → Ω → ℝ := singMeanOn κ α β W u zs w₀ Gm with hFdef
  set V0 : ℝ≥0 → Ω → ℝ := fun t ω => X (min t (τ ω)) ω with hV0def
  have hFG : ∀ ω ∈ G, ∀ s,
      F s ω = singularMean κ α β (rpath (W · ω)) s (u ω s) zs w₀ := fun ω h s => by
    simp only [hFdef, singMeanOn, if_pos (hGm h)]
  have hV0G : ∀ ω ∈ G, ∀ t, V0 t ω = F (min t (τ ω)) ω := fun ω h t => by
    rw [hFG ω h]
    exact hXs ω h _ (min_le_right _ _)
  set L : Ω → ℝ≥0∞ := fun ω => min (ζ ω) (swallowTime (rpath (W · ω)) w₀) with hLdef
  have hτL : ∀ ω ∈ G, (τ ω : ℝ≥0∞) < L ω := fun ω h =>
    lt_min (hτζ ω h) (lt_swallowTime_of_notMem hwH (halive ω h))
  have hFc : ∀ ω ∈ G, ∀ c : ℝ≥0, (c : ℝ≥0∞) < L ω → ContinuousOn (fun t => F t ω) (Iic c) := by
    intro ω h c hc
    have hcζ : (c : ℝ≥0∞) < ζ ω := lt_of_lt_of_le hc (min_le_left _ _)
    have hcs : (c : ℝ≥0∞) < swallowTime (rpath (W · ω)) w₀ := lt_of_lt_of_le hc (min_le_right _ _)
    have hwc' : w₀ ∉ fwdHull (rpath (W · ω)) c := fun hh =>
      not_le.2 hcs (by rw [← ENNReal.ofReal_coe_nnreal]; exact hh.2)
    obtain ⟨hW00, -, -, -, hLc, hRc, hord, -, -, -, halv, -⟩ := hpath ω h
    have hle : ∀ t ≤ c, (t : ℝ≥0∞) < ζ ω := fun t ht =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hcζ
    refine (continuousOn_singularMean_path κ α β ρL ρR hcζ (hWc ω h) hLc hRc hW00
      (fun t ht => (hord t (hle t ht)).2.1) (fun t ht => (hord t (hle t ht)).2.2.1) hzsH hwH
      (notMem_fwdHull_clamp (hWc ω h) hcζ hzsH (halv c hcζ).2)
      (notMem_fwdHull_clamp (hWc ω h) hcζ hwH hwc')).congr fun t _ => ?_
    rw [hFG ω h, hu]
  set c0 : ℝ := couplingMean κ (rpath fun _ => (0 : ℝ)) 0
      (MartChar.meanExt κ ρL ρR 0 xL xR) w₀ + singExtra α β (rpath fun _ => (0 : ℝ)) 0 zs w₀
    with hc0
  have hV0off : ∀ ω ∉ G, ∀ t, V0 t ω = c0 := by
    intro ω h t
    have h0 : min t (τ ω) = 0 := by
      rw [hτG ω h]
      exact min_eq_right bot_le
    have eW : (rpath fun s => Wt s ω) = rpath fun _ => (0 : ℝ) := by
      rw [funext (hWt0' ω h)]
    have eL : (fun i => VLt i 0 ω) = xL := funext fun i =>
      PocketTraversal.geomLW_zero hWtc hWt0 (xL := fun _ : Ω => xL) (hxL i)
    have eR : (fun i => VRt i 0 ω) = xR := funext fun i =>
      PocketTraversal.geomRW_zero hWtc hWt0 (xR := fun _ : Ω => xR) (hxR i)
    simp only [hV0def, h0, hXdef, hc0]
    unfold MartChar.coupProc
    rw [show MartChar.wpath Wt ω = rpath (Wt · ω) from rfl, eW, eL, eR, hWt0 ω]
    try simp only [NNReal.coe_zero]
  have hV0c : ∀ ω, Continuous fun t => V0 t ω := by
    intro ω
    by_cases h : ω ∈ G
    · have e : (fun t => V0 t ω) = fun t => F (min t (τ ω)) ω := funext (hV0G ω h)
      rw [e]
      exact (hFc ω h (τ ω) (hτL ω h)).comp_continuous (continuous_id.min continuous_const)
        fun t => min_le_right t (τ ω)
    · have e : (fun t => V0 t ω) = fun _ => c0 := funext (hV0off ω h)
      rw [e]
      exact continuous_const
  have hX : IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) V0 :=
    isCLMBefore_of_stopped_family hM hG hGae hτ (L := L) hσ0 hτL hσex hFc hV0c hV0G hV0off
  -- the square minus the clock
  set V2 : ℝ≥0 → Ω → ℝ := fun t ω => V0 t ω ^ 2 - Aexp Wt w₀ (min t (τ ω)) ω with hV2def
  set F2 : ℝ≥0 → Ω → ℝ := fun t ω => F t ω ^ 2 - clockOn W w₀ Gm t ω with hF2def
  have hclock : ∀ ω ∈ G, ∀ c : ℝ≥0, (c : ℝ≥0∞) < L ω →
      ContinuousOn (fun t => clockOn W w₀ Gm t ω) (Iic c) := by
    intro ω h c hc
    have hcζ : (c : ℝ≥0∞) < ζ ω := lt_of_lt_of_le hc (min_le_left _ _)
    have hcs : (c : ℝ≥0∞) < swallowTime (rpath (W · ω)) w₀ := lt_of_lt_of_le hc (min_le_right _ _)
    have hwc' : w₀ ∉ fwdHull (rpath (W · ω)) c := fun hh =>
      not_le.2 hcs (by rw [← ENNReal.ofReal_coe_nnreal]; exact hh.2)
    have hwc : Continuous fun x => W (min x c) ω :=
      (hWc ω h).comp_continuous (continuous_id.min continuous_const) fun x =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right x c)) hcζ
    refine (clock_path (w := fun s => W s ω) (T := c) hwc hwH
      (notMem_fwdHull_clamp (hWc ω h) hcζ hwH hwc')).1.congr fun t _ => ?_
    simp only [clockOn, if_pos (hGm h)]
  have hA : ∀ ω ∈ G, ∀ s ≤ τ ω, Aexp Wt w₀ s ω = clockOn W w₀ Gm s ω := by
    intro ω h s hs
    have hwc : Continuous fun x => W (min x (τ ω)) ω :=
      (hWc ω h).comp_continuous (continuous_id.min continuous_const) fun x =>
        hlt ω h _ (min_le_right x (τ ω))
    have h2 := (clock_path (w := fun s => W s ω) (T := τ ω) hwc hwH
      (notMem_fwdHull_clamp (hWc ω h) (hτζ ω h) hwH (halive ω h))).2 s hs
    simp only [clockOn, if_pos (hGm h)]
    rw [h2]
    unfold Aexp
    rw [hrW ω h]
  have hV2G : ∀ ω ∈ G, ∀ t, V2 t ω = F2 (min t (τ ω)) ω := fun ω h t => by
    simp only [hV2def, hF2def]
    rw [hV0G ω h, hA ω h _ (min_le_right _ _)]
  set c2 : ℝ := c0 ^ 2 - Aexp (fun _ (_ : Unit) => (0 : ℝ)) w₀ 0 () with hc2
  have hV2off : ∀ ω ∉ G, ∀ t, V2 t ω = c2 := by
    intro ω h t
    have h0 : min t (τ ω) = 0 := by
      rw [hτG ω h]
      exact min_eq_right bot_le
    have eW : (rpath fun s => Wt s ω) = rpath fun _ => (0 : ℝ) := by
      rw [funext (hWt0' ω h)]
    simp only [hV2def, hc2]
    rw [hV0off ω h, h0]
    unfold Aexp
    rw [eW]
  have hV2c : ∀ ω, Continuous fun t => V2 t ω := by
    intro ω
    by_cases h : ω ∈ G
    · have e : (fun t => V2 t ω) = fun t => F2 (min t (τ ω)) ω := funext (hV2G ω h)
      rw [e]
      exact (((hFc ω h (τ ω) (hτL ω h)).pow 2).sub (hclock ω h (τ ω) (hτL ω h))).comp_continuous
        (continuous_id.min continuous_const) fun t => min_le_right t (τ ω)
    · have e : (fun t => V2 t ω) = fun _ => c2 := funext (hV2off ω h)
      rw [e]
      exact continuous_const
  have hXA : IsContLocalMartingaleBefore 𝓖 P (fun _ => ⊤) V2 :=
    isCLMBefore_of_stopped_family hM2 hG hGae hτ (L := L) hσ0 hτL hσex
      (fun ω h c hc => ((hFc ω h c hc).pow 2).sub (hclock ω h c hc)) hV2c hV2G hV2off
  -- the one-point argument
  have hres := isCLMBefore_martProc_sub_drift (P := P) (𝓖 := 𝓖) (κ := κ)
    (c := π / 2 * (1 + ∑ i, ρR i)) (α := α) (β := β) hκ (ρ := MartChar.jointρ ρL ρR)
    (ε := Sum.elim (fun _ => -1) fun _ => 1) (W := Wt) (V := MartChar.jointV VLt VRt)
    (by rintro (i | i) <;> simp) hWtc hWt0 hWta
    (fun ω j => by
      rcases j with i | i
      · exact (PocketTraversal.isForcePath_geomLW hWtc (fun _ => xL) ω i).1
      · exact (PocketTraversal.isForcePath_geomRW hWtc (fun _ => xR) ω i).1)
    (fun j => by
      rcases j with i | i
      · exact PocketTraversal.stronglyAdapted_geomLW hWta hWtc measurable_const i
      · exact PocketTraversal.stronglyAdapted_geomRW hWta hWtc measurable_const i)
    (fun ω j => by
      rcases j with i | i
      · intro a b hab
        have := PocketTraversal.antitone_geomLW hWtc (fun _ => xL) ω i hab
        simp only [MartChar.jointV, Sum.elim_inl, neg_one_mul]
        exact neg_le_neg this
      · intro a b hab
        have := PocketTraversal.monotone_geomRW hWtc (fun _ => xR) ω i hab
        simp only [MartChar.jointV, Sum.elim_inr, one_mul]
        exact this)
    (fun ω j s => by
      rcases j with i | i
      · have := PocketTraversal.geomLW_le hWtc (fun _ => xL) ω s i
        simp only [MartChar.jointV, Sum.elim_inl, neg_one_mul]
        exact neg_nonneg.2 (sub_nonpos.2 this)
      · have := PocketTraversal.le_geomRW hWtc (fun _ => xR) ω s i
        simp only [MartChar.jointV, Sum.elim_inr, one_mul]
        exact sub_nonneg.2 this)
    (fun ω j => by
      rcases j with i | i
      · exact PocketTraversal.isForcePath_geomLW hWtc (fun _ => xL) ω i
      · exact PocketTraversal.isForcePath_geomRW hWtc (fun _ => xR) ω i)
    (zs := zs) (w₀ := w₀) hzsH hwH (τ := τ) hτ hζw hζz (X := X)
    (fun ω t ht => by
      have h1 := T26Pv.isMeanFormula_coupProc (κ := κ) (ρL := ρL) (ρR := ρR) (W := Wt)
        (VL := VLt) (VR := VRt) hWtc
        (fun ω s i => PocketTraversal.geomLW_le hWtc (fun _ => xL) ω s i)
        (fun ω s i => PocketTraversal.le_geomRW hWtc (fun _ => xR) ω s i) hwH (hζw ω t ht)
      unfold T26Pv.IsMeanFormula at h1 ⊢
      simp only [hXdef, add_sub_cancel_right]
      exact h1)
    hX hXA
  -- back to the line
  have e : ∀ t ω,
      MartChar.martProc (MartChar.jointρ ρL ρR) Wt (MartChar.jointV VLt VRt) (min t (τ ω)) ω -
          (∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (Wt · ω)) s zs) =
        MartChar.martProc (MartChar.jointρ ρL ρR) W (MartChar.jointV VL VR) (min t (τ ω)) ω -
          ∫ s in (0 : ℝ)..(min t (τ ω) : ℝ≥0), singularDrift κ α β (rpath (W · ω)) s zs := by
    intro t ω
    by_cases h : ω ∈ G
    · have hm : min t (τ ω) ≤ τ ω := min_le_right _ _
      have e0 : ∀ s ≤ τ ω, (fun j => MartChar.jointV VLt VRt j s ω) =
          fun j => MartChar.jointV VL VR j s ω := by
        intro s hs
        funext j
        rcases j with i | i
        · exact hVLeq ω h s hs i
        · exact hVReq ω h s hs i
      congr 1
      · unfold MartChar.martProc
        rw [e0 0 bot_le, e0 _ hm, hWtG' ω h 0 bot_le, hWtG' ω h _ hm]
      · refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (min t (τ ω)).coe_nonneg] at hs
        have hs' : s.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans hm
        have e1 : fwdMap (rpath (W · ω)) s = fwdMap (rpath (Wt · ω)) s := by
          have := QuantumZipper.CharFunRhs.fwdMap_eq_of_eqOn (T := (s.toNNReal : ℝ))
            (hsub ω h _ hs')
          rwa [Real.coe_toNNReal s hs.1] at this
        simp only [singularDrift, e1]
    · have h0 : min t (τ ω) = 0 := by
        rw [hτG ω h]
        exact min_eq_right bot_le
      simp [h0, MartChar.martProc, MartChar.martValue]
  simp only [e] at hres
  exact hres

end IGBlueprint.PrintedIV
