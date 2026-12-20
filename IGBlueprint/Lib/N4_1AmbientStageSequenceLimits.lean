import IGBlueprint.Lib.N4_1AmbientLostPointConvergence
import IGBlueprint.Lib.N4_1AmbientActiveMeanRead
import IGBlueprint.Lib.N4_1AmbientActualLossEquiv

/-! On actual stage paths the common protected point sequence has
the deterministic active corrected mean at the cap and zero at loss. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Green
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} {X Y : Ω → Stage}
    {q : ℝ} {w v : Word} {β B : ℝ≥0 → Ω → ℝ} {s : ℝ≥0 → Ω → ℝ≥0} {σ : Ω → ℝ≥0}
    {a l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 800000 in
theorem ambient_stage_sequence_limits
    (hWc : ∀ᵐ ω ∂Q, Continuous (X ω).W ∧ Continuous (Y ω).W ∧
      (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      (∀ i, Continuous ((Y ω).toDrive.left v i)) ∧ (∀ i, Continuous ((Y ω).toDrive.right v i)))
    (hs : ∀ ω, StrictMono (s · ω)) (hsc : ∀ ω, Continuous (s · ω))
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (X ω).W) (σ ω) a l r K φ) (hφ : IsMapOut K φ)
    (d₀ : ℝ) (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hYp : ∀ ω u, u ≤ s (σ ω) ω → (Y ω).W u=(p ω).U u-d₀)
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a z∉K) (a₀ : ℝ)
    {τ : ℕ → Ω → ℝ≥0} {δ R N δ' R' N' : ℕ → ℝ}
    (hδ : ∀ n, 0<δ n) (hδ' : ∀ n, 0<δ' n)
    (hτle : ∀ n ω, τ n ω≤σ ω)
    (hτlim : ∀ᵐ ω ∂Q, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop
      (𝓝 (min (σ ω:ℝ≥0∞) (swallowTime (rpath (X ω).W) z)))) :
    let η := fun ω => s (σ ω) ω
    let y := φ (Sec7.targetChange a z)-(d₀:ℂ)
    let mₙ := fun n ω =>
      couplingMean q (rpath (Y ω).W) (s (τ n ω) ω)
        (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (s (τ n ω) ω)) y-
      couplingMean q (rpath (X ω).W) (τ n ω)
        (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (τ n ω)) z-chi q*a₀
    let d := fun ω => ambientActiveMean q v (drvW Y) (drvL v Y) (drvR v Y) η ω y-
      ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) σ ω z-chi q*a₀
    (∀ n, ∀ᵐ ω ∂Q, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) β
      (drvζ X) (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (τ n) (δ n) (R n) (N n) ω ∧
      IsGoodTest q v.xL v.xR v.ρL v.ρR (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y)
        (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) (fun ω => s (τ n ω) ω) (δ' n) (R' n) (N' n) ω) →
    (∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) →
      Tendsto (fun t =>
        ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
          chi q*(logDerivFwd (rpath (X ω).W) t z).im-
        (((Y ω).reword v (s t.toNNReal ω)).mean q (fwdMap (rpath (Y ω).W) (s t.toNNReal ω) y)-
          chi q*((logDerivFwd (rpath (Y ω).W) (s t.toNNReal ω) y).im+a₀)))
        (𝓝[<] (swallowTime (rpath (X ω).W) z).toReal) (𝓝 0)) →
    (∀ᵐ ω ∂Q, z∉fwdHull (rpath (X ω).W) (σ ω) → Tendsto (fun n => mₙ n ω) atTop (𝓝 (d ω))) ∧
    (∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) → Tendsto (fun n => mₙ n ω) atTop (𝓝 0)) := by
  intro η y mₙ d hgood hLost
  have hy (ω : Ω) : y∈H := by
    have h := hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H (p ω).pull.pos hz,hzK⟩
    change 0<(φ (Sec7.targetChange a z)-(d₀:ℂ)).im
    simpa using (show 0<(φ (Sec7.targetChange a z)).im from h)
  constructor
  · filter_upwards [hWc,hτlim] with ω hcont hlim hAct
    obtain ⟨hW,hV,hWL,hWR,hVL,hVR⟩ := hcont
    have hOldLive : z∈H\fwdHull (rpath (X ω).W) (σ ω) := ⟨hz,hAct⟩
    have hsW : (σ ω:ℝ≥0∞)<swallowTime (rpath (X ω).W) z :=
      not_le.1 (fun h => hAct ⟨hz,by rwa [ENNReal.ofReal_coe_nnreal]⟩)
    have hVlive := (ambient_actual_alive_iff (W:=drvW X) (V:=drvW Y) ω hV (hs ω)
      (p ω) hφ d₀ (hclock ω) (hYp ω) hz hzK (le_refl (σ ω))).1 hsW
    have hNewLive : y∈H\fwdHull (rpath (Y ω).W) (η ω) :=
      mem_compl_hull (hy ω) (by rwa [ENNReal.ofReal_coe_nnreal])
    have hτlim' : Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)) := by
      rw [min_eq_left hsW.le] at hlim
      simpa only [Function.comp_def,ENNReal.toNNReal_coe] using (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp hlim
    have hηlim : Tendsto (fun n => s (τ n ω) ω) atTop (𝓝 (η ω)) :=
      (hsc ω).tendsto (σ ω) |>.comp hτlim'
    have hMean := ambient_active_point_limit (q:=q) (w:=w) (v:=v) (W:=drvW X) (V:=drvW Y)
      (WL:=drvL w X) (WR:=drvR w X) (VL:=drvL v Y) (VR:=drvR v Y) ω hW hWL hWR hV hVL hVR
      hOldLive hNewLive (fun n => hτle n ω) (fun n => (hs ω).monotone (hτle n ω)) hτlim' hηlim (chi q*a₀)
    have hReadNew := ambient_active_mean_read (q:=q) (w:=v) (W:=drvW Y)
      (VL:=drvL v Y) (VR:=drvR v Y) (σ:=η) ω hV hNewLive
    have hReadOld := ambient_active_mean_read (q:=q) (w:=w) (W:=drvW X)
      (VL:=drvL w X) (VR:=drvR w X) (σ:=σ) ω hW hOldLive
    rw [show d ω=couplingMean q (rpath (Y ω).W) (η ω)
        (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (η ω)) y-
      couplingMean q (rpath (X ω).W) (σ ω)
        (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (σ ω)) z-chi q*a₀ from by
        unfold d
        rw [hReadNew,hReadOld]
        rfl]
    exact hMean
  · filter_upwards [hWc,hτlim,ae_all_iff.2 hgood,hLost] with ω hcont hlim hp hL hsw
    have hsw' : swallowTime (rpath (X ω).W) z≤(σ ω:ℝ≥0∞) := by
      have h := hsw.2
      rwa [ENNReal.ofReal_coe_nnreal] at h
    have hne : swallowTime (rpath (X ω).W) z≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hsw'
    rw [min_eq_right hsw'] at hlim
    have hlim' : Tendsto (fun n => (τ n ω:ℝ)) atTop (𝓝 (swallowTime (rpath (X ω).W) z).toReal) := by
      simpa only [Function.comp_def,ENNReal.coe_toReal] using (ENNReal.tendsto_toReal hne).comp hlim
    exact ambient_lost_point_convergence ω hz (hy ω) hcont.1 (ENNReal.ofReal_toReal hne).symm
      hδ hδ' (fun n => (hp n).1) (fun n => (hp n).2) hlim' (fun _ => by simp only [Real.toNNReal_coe]) a₀ (hL hsw)

end IGBlueprint.Lib.N4_1
