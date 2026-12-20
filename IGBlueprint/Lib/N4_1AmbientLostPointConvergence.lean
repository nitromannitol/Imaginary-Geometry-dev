import IGBlueprint.Lib.N4_1AmbientStageMeanLoss
import IGBlueprint.Lib.N4_1AmbientActivePointLimit
import QuantumZipper.Proofs.Thm11.AddendumMartPath

/-! The field-free point means along the genuine common protection
sequence inherit the zero corrected limit of the actual restarted
stage means at a swallowed point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Coupling
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N15_1M
variable {Ω : Type} [MeasurableSpace Ω] {q : ℝ} {w v : Word} {X Y : Ω → Stage}
    {β B : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 600000 in
theorem ambient_lost_point_convergence (ω : Ω) {z y : ℂ} (hz : z∈H) (hy : y∈H)
    (hW : Continuous (X ω).W) {T : ℝ} (hSw : swallowTime (rpath (X ω).W) z=ENNReal.ofReal T)
    {τ η : ℕ → Ω → ℝ≥0} {δ R N δ' R' N' : ℕ → ℝ}
    (hδ : ∀ n, 0<δ n) (hδ' : ∀ n, 0<δ' n)
    (hgood : ∀ n, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) β
      (drvζ X) (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (τ n) (δ n) (R n) (N n) ω)
    (hgood' : ∀ n, IsGoodTest q v.xL v.xR v.ρL v.ρR (drvW Y) (drvL v Y) (drvR v Y) B
      (drvζ Y) (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) (η n) (δ' n) (R' n) (N' n) ω)
    (hτlim : Tendsto (fun n => (τ n ω:ℝ)) atTop (𝓝 T))
    {s : ℝ → ℝ≥0} (hη : ∀ n, η n ω=s (τ n ω)) (a₀ : ℝ)
    (hLost : Tendsto (fun t =>
      ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
        chi q*(logDerivFwd (rpath (X ω).W) t z).im-
      (((Y ω).reword v (s t)).mean q (fwdMap (rpath (Y ω).W) (s t) y)-
        chi q*((logDerivFwd (rpath (Y ω).W) (s t) y).im+a₀))) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun n =>
      couplingMean q (rpath (drvW Y · ω)) (η n ω)
        (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (η n ω)) y-
      couplingMean q (rpath (drvW X · ω)) (τ n ω)
        (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (τ n ω)) z-
      chi q*a₀) atTop (𝓝 0) := by
  have hzφ : z∈tsupport (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) := by rw [singleton_point_tsupport]; exact mem_singleton z
  have hyφ : y∈tsupport (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) := by rw [singleton_point_tsupport]; exact mem_singleton y
  have ht (n : ℕ) : (τ n ω:ℝ)<T := by
    have hsol := ((hgood n).2.2.2.2.2 z hzφ).1
    have h := Thm11Asm.ofReal_lt_swallowTime_of_sol (hW.comp continuous_real_toNNReal) hz
      (τ n ω).coe_nonneg hsol
    change ENNReal.ofReal (τ n ω:ℝ)<swallowTime (rpath (X ω).W) z at h
    rw [hSw] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (τ n ω).coe_nonneg).1 h
  refine ambient_lost_sequence_limit (τ:=fun n => τ n ω) ht hτlim hLost (fun n => ?_)
  have hp := (hgood n).1
  have hp' := (hgood' n).1
  have hσ := (hgood n).2.2.1
  have hσ' := (hgood' n).2.2.1
  have hready := ready_reword_of_path hp hσ
  have hready' := ready_reword_of_path hp' hσ'
  obtain ⟨-, -, -, -, -, -, -, hLw, hwR, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, hLw', hwR', -⟩ := hp'
  have hzf : fwdMap (rpath (drvW X · ω)) (τ n ω) z∈H :=
    (hδ n).trans_le ((hgood n).2.2.2.2.2 z hzφ).2
  have hyf : fwdMap (rpath (drvW Y · ω)) (η n ω) y∈H :=
    (hδ' n).trans_le ((hgood' n).2.2.2.2.2 y hyφ).2
  have hOld : couplingMean q (rpath (drvW X · ω)) (τ n ω)
      (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (τ n ω)) z =
      ((X ω).reword w (τ n ω)).mean q (fwdMap (rpath (X ω).W) (τ n ω) z)-
        chi q*(logDerivFwd (rpath (X ω).W) (τ n ω) z).im :=
    ambient_evolution_restart_mean ω (τ n ω) hready.1 (hLw _ hσ) (hwR _ hσ) hzf
  have hNew : couplingMean q (rpath (drvW Y · ω)) (η n ω)
      (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (η n ω)) y =
      ((Y ω).reword v (η n ω)).mean q (fwdMap (rpath (Y ω).W) (η n ω) y)-
        chi q*(logDerivFwd (rpath (Y ω).W) (η n ω) y).im :=
    ambient_evolution_restart_mean ω (η n ω) hready'.1 (hLw' _ hσ') (hwR' _ hσ') hyf
  rw [hOld,hNew,Real.toNNReal_coe,hη]
  ring

end IGBlueprint.Lib.N4_1
